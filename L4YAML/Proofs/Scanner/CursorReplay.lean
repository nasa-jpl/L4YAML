/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Proofs.Scanner.ScannerBound
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

@[expose] public section Blanket

/-! # The scanner's cursor is a replay of the input

`cursor_of_prefix`: at every state of a scan, `(s.line, s.col)` is `cursorAt` of the characters in
front of `s.offset`: the line breaks of that prefix (a `\r\n` pair counted once) and the characters
behind its last break, the stream's leading byte-order mark not counted.

`ScannerSurfCorr` already gives the line, and the column up to `ColAt`, which has two values on the
first line of a stream that opens with the mark (`advance` over the mark spends a column,
`consumeBOM` spends none).  What is added here is the column on that line.

The bare step `cursor exact at s → scanNextToken s = .ok (some s') → cursor exact at s'` is false off
the scan: a hand-built state whose `inputEnd` is past its input steps beyond the input (`P897`), and
`advance` alone, at offset 0 of an input that opens with the mark, spends a column on it.  The step
is proved on `CursorInv`, a fact of the state's `input`, `inputEnd`, `offset` and `col` alone: the
input ends at `inputEnd`, the offset splits it, not in front of a leading mark.  `advance` keeps it
over every character, so each scanner function keeps it with no premise on what it reads.

Adversarial grid: `P897` in `Tests/AdversarialInstantiation.lean`. -/

namespace L4YAML.Proofs.CursorReplay

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed corr_of_prefix scanNextToken_input)

/-! ### The statement -/

/-- A consumed prefix without the stream's byte-order mark, which spends no column. -/
def stripBOM : List Char → List Char
  | '\uFEFF' :: r => r
  | p => p

/-- The line and column behind a consumed prefix. -/
def cursorAt (pre : List Char) : Nat × Nat := (lineBreaks pre, colOf (stripBOM pre))

/-- The column on the four fields it reads: the offset splits the input, not in front of a leading
byte-order mark, and the column is the split's. -/
def Cur (input : String) (inputEnd offset col : Nat) : Prop :=
  inputEnd = input.utf8ByteSize ∧ ∃ pre rest, input.toList = pre ++ rest ∧ listByteSize pre = offset ∧
    (pre = [] → rest.head? ≠ some '\uFEFF') ∧ col = colOf (stripBOM pre)

/-- **The state-only invariant**: the column is the input's at the offset. -/
abbrev CursorInv (s : ScannerState) : Prop := Cur s.input s.inputEnd s.offset s.col

lemma stripBOM_snoc {pre : List Char} {c : Char} (h : pre = [] → c ≠ '\uFEFF') :
    stripBOM (pre ++ [c]) = stripBOM pre ++ [c] := by
  match pre with
  | [] =>
    have := h rfl
    simp only [List.nil_append]; unfold stripBOM; split
    · rename_i heq; simp at heq; exact absurd heq.1 this
    · rfl
  | x :: xs => simp only [List.cons_append]; unfold stripBOM; split <;> simp_all

/-- In front of the input's end the split's rest opens with the character `advance` reads, and
`advance`'s offset splits behind it. -/
lemma split_next {s : ScannerState} {pre rest : List Char} (he : s.inputEnd = s.input.utf8ByteSize)
    (hs : s.input.toList = pre ++ rest) (ho : listByteSize pre = s.offset) (hlt : s.offset < s.inputEnd) :
    ∃ r, rest = String.Pos.Raw.get s.input ⟨s.offset⟩ :: r ∧
      listByteSize (pre ++ [String.Pos.Raw.get s.input ⟨s.offset⟩]) =
        (String.Pos.Raw.next s.input ⟨s.offset⟩).byteIdx := by
  match rest, hs with
  | [], hs => rw [he, utf8ByteSize_eq_listByteSize, hs, List.append_nil, ho] at hlt; omega
  | c :: r, hs =>
    have hget : String.Pos.Raw.get s.input ⟨s.offset⟩ = c := by
      rw [get_eq_utf8GetAux, hs, ← ho]
      simpa using utf8GetAux_at_boundary pre c r 0
    exact ⟨r, by rw [hget], by rw [next_byteIdx, hget, listByteSize_append, ho]; simp [listByteSize]⟩

/-- `advance` keeps the invariant over every character. -/
lemma CursorInv.adv {s : ScannerState} (h : CursorInv s) : CursorInv s.advance := by
  obtain ⟨he, pre, rest, hs, ho, hb, hc⟩ := h
  unfold ScannerState.advance
  split
  · rename_i hlt
    obtain ⟨r, rfl, hn⟩ := split_next he hs ho hlt
    have key : ∀ col, col = colOf (stripBOM (pre ++ [String.Pos.Raw.get s.input ⟨s.offset⟩])) →
        Cur s.input s.inputEnd (String.Pos.Raw.next s.input ⟨s.offset⟩).byteIdx col := fun col hcol =>
      ⟨he, _, r, by simp [hs], hn, by simp, hcol⟩
    rw [stripBOM_snoc (fun hp => by simpa using hb hp), colOf_snoc] at key
    dsimp only
    split
    · rename_i h1; exact key 0 (by simp [h1])
    · split
      · rename_i h2; exact key 0 (by simp [h2])
      · rename_i h1 h2; exact key _ (by simp [h1, h2, hc])
  · exact ⟨he, pre, rest, hs, ho, hb, hc⟩

/-! ### The step: every cursor-moving function keeps the invariant -/

local macro "CI(" x:term ")" : term => `(Cur ($x).input ($x).inputEnd ($x).offset ($x).col)
syntax "cur" : tactic
syntax "cur_fwd" : tactic
macro_rules | `(tactic| cur_fwd) => `(tactic| skip)
/-- A function's branches, each closed by the lemmas so far. -/
local macro "cur_fn " f:ident : tactic =>
  `(tactic| (unfold $f:ident; (repeat' first | split | dsimp only) <;> cur_fwd <;> cur))
local macro "cur_loop " f:ident : tactic =>
  `(tactic| (simp only [$f:ident]; (repeat' first | split | dsimp only) <;> cur_fwd <;> cur))
local macro "cur_split " h:ident : tactic => `(tactic| ((repeat' first | split at $h:ident | dsimp only at $h:ident) <;> (try cases $h:ident) <;> cur_fwd <;> cur))
local macro "cur_ok " f:ident h:ident : tactic =>
  `(tactic| (unfold $f:ident at $h:ident; (try simp only [bind, Except.bind, pure, Except.pure] at $h:ident); cur_split $h))

variable {s s' : ScannerState}

lemma emit_cur (t : YamlToken) (h : CI(s)) : CI((s.emit t)) := h
lemma emitAt_cur (p : YamlPos) (t : YamlToken) (h : CI(s)) : CI((s.emitAt p t)) := h
lemma ite_cur {c : Prop} [Decidable c] {t : ScannerState} (hs : CI(s)) (ht : CI(t)) : CI(if c then s else t) := by
  split <;> assumption
lemma closeStaleAt_cur (c : Char) (h : CI(s)) : CI(s.closeStaleAt c) := h
lemma readPendingKey_cur (h : CI(s)) : CI(s.readPendingKey) := h
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur])
lemma advanceNLoop_cur (n : Nat) (h : CI(s)) : CI((s.advanceNLoop n)) := by
  induction n generalizing s <;> cur_loop ScannerState.advanceNLoop
lemma advanceN_cur (n : Nat) (h : CI(s)) : CI((s.advanceN n)) := advanceNLoop_cur n h
lemma pushSequenceIndent_cur (col : Int) (h : CI(s)) : CI((pushSequenceIndent s col)) := by
  cur_fn pushSequenceIndent
lemma pushMappingIndent_cur (col : Int) (h : CI(s)) : CI((pushMappingIndent s col)) := by
  cur_fn pushMappingIndent
lemma saveSimpleKey_cur (h : CI(s)) : CI((saveSimpleKey s)) := by cur_fn saveSimpleKey
lemma closeStaleExplicitKey_cur (h : CI(s)) : CI((closeStaleExplicitKey s)) := by
  cur_fn closeStaleExplicitKey
lemma unwindIndentsLoop_cur (col : Int) (fuel : Nat) (h : CI(s)) :
    CI((unwindIndentsLoop s col fuel)) := by
  induction fuel generalizing s <;> cur_loop unwindIndentsLoop
lemma unwindIndents_cur (col : Int) (h : CI(s)) : CI((unwindIndents s col)) :=
  unwindIndentsLoop_cur col _ h
lemma skipWhitespaceLoop_cur (fuel : Nat) (h : CI(s)) : CI((skipWhitespaceLoop s fuel)) := by
  induction fuel generalizing s <;> cur_loop skipWhitespaceLoop
lemma skipWhitespace_cur (h : CI(s)) : CI((skipWhitespace s)) := skipWhitespaceLoop_cur _ h
lemma skipSpacesLoop_cur (fuel : Nat) (h : CI(s)) : CI((skipSpacesLoop s fuel)) := by
  induction fuel generalizing s <;> cur_loop skipSpacesLoop
lemma skipSpaces_cur (h : CI(s)) : CI((skipSpaces s)) := skipSpacesLoop_cur _ h
lemma skipToEndOfLineLoop_cur (fuel : Nat) (h : CI(s)) : CI((skipToEndOfLineLoop s fuel)) := by
  induction fuel generalizing s <;> cur_loop skipToEndOfLineLoop
lemma skipToEndOfLine_cur (h : CI(s)) : CI((skipToEndOfLine s)) := skipToEndOfLineLoop_cur _ h
lemma skipDocEndWhitespace_cur (fuel : Nat) (h : CI(s)) : CI((skipDocEndWhitespace s fuel)) := by
  induction fuel generalizing s <;> cur_loop skipDocEndWhitespace
lemma skipTrailingSpaces_cur (fuel : Nat) (h : CI(s)) : CI((skipTrailingSpaces s fuel)) := by
  induction fuel generalizing s <;> cur_loop skipTrailingSpaces
lemma collectCommentTextLoop_cur (text : String) (fuel : Nat) (h : CI(s)) :
    CI((collectCommentTextLoop s text fuel).2) := by
  induction fuel generalizing s text <;> cur_loop collectCommentTextLoop

/-- The `\n` of a `\r\n` pair, skipped by offset behind the `\r`: column 0 stays. -/
lemma CursorInv.lf (h : CI(s)) (hp : s.peek? = some '\n') (hc : s.col = 0) :
    Cur s.input s.inputEnd (String.Pos.Raw.next s.input ⟨s.offset⟩).byteIdx s.col := by
  obtain ⟨he, pre, rest, hs, ho, hb, -⟩ := h
  unfold ScannerState.peek? at hp
  split at hp
  · rename_i hlt
    obtain ⟨r, rfl, hn⟩ := split_next he hs ho hlt
    refine ⟨he, _, r, by simp [hs], hn, by simp, ?_⟩
    rw [Option.some.inj hp, stripBOM_snoc (fun _ => by decide), colOf_snoc, hc]; rfl
  · cases hp

lemma consumeNewline_cur (h : CI(s)) : CI((consumeNewline s)) := by
  unfold consumeNewline
  split
  · cur
  · rename_i hcr
    have h0 : s.advance.col = 0 := by
      unfold ScannerState.peek? at hcr
      split at hcr
      · rename_i hlt
        exact advance_col_cr s hlt (by rw [Option.some.inj hcr]; decide)
      · cases hcr
    dsimp only
    split
    · rename_i hlf; exact CursorInv.lf (CursorInv.adv h) hlf h0
    · cur
  · cur

macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur])

lemma skipToContentComment_cur (h : CI(s)) : CI((skipToContentComment s)) := by
  cur_fn skipToContentComment
lemma skipToContentWs_cur (hok : skipToContentWs s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok skipToContentWs hok
local macro "cur_fwd1" : tactic => `(tactic| (skip; try have := skipToContentWs_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd1)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur])
lemma skipToContentLoop_cur (fuel : Nat) (hok : skipToContentLoop s fuel = .ok s') (h : CI(s)) :
    CI(s') := by
  induction fuel generalizing s <;> cur_ok skipToContentLoop hok
lemma skipToContent_cur (hok : skipToContent s = .ok s') (h : CI(s)) : CI(s') :=
  skipToContentLoop_cur _ hok h
local macro "cur_fwd2" : tactic => `(tactic| (cur_fwd1; try have := skipToContentLoop_cur ‹_›))
local macro "cur_fwd3" : tactic => `(tactic| (cur_fwd2; try have := skipToContent_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd3)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur])
lemma collectDirectiveNameLoop_cur (name : String) (fuel : Nat) (h : CI(s)) :
    CI((collectDirectiveNameLoop s name fuel).2) := by
  induction fuel generalizing s name <;> cur_loop collectDirectiveNameLoop
lemma collectAnchorNameLoop_cur (name : String) (fuel : Nat) (h : CI(s)) :
    CI((collectAnchorNameLoop s name fuel).2) := by
  induction fuel generalizing s name <;> cur_loop collectAnchorNameLoop
lemma collectVersionMajorLoop_cur (major : String) (fuel : Nat) (h : CI(s)) :
    CI((collectVersionMajorLoop s major fuel).2) := by
  induction fuel generalizing s major <;> cur_loop collectVersionMajorLoop
lemma collectVersionMinorLoop_cur (minor : String) (fuel : Nat) (h : CI(s)) :
    CI((collectVersionMinorLoop s minor fuel).2) := by
  induction fuel generalizing s minor <;> cur_loop collectVersionMinorLoop
lemma collectTagHandleDirectiveLoop_cur (handle : String) (fuel : Nat) (h : CI(s)) :
    CI((collectTagHandleDirectiveLoop s handle fuel).2) := by
  induction fuel generalizing s handle <;> cur_loop collectTagHandleDirectiveLoop
lemma collectTagPrefixLoop_cur (pfx : String) (fuel : Nat) (h : CI(s)) :
    CI((collectTagPrefixLoop s pfx fuel).2) := by
  induction fuel generalizing s pfx <;> cur_loop collectTagPrefixLoop
lemma collectVerbatimTagLoop_cur (uri : String) (fuel : Nat) (h : CI(s)) :
    CI((collectVerbatimTagLoop s uri fuel).2.2) := by
  induction fuel generalizing s uri <;> cur_loop collectVerbatimTagLoop
lemma collectTagSuffixLoop_cur (suffix : String) (fuel : Nat) (h : CI(s)) :
    CI((collectTagSuffixLoop s suffix fuel).2) := by
  induction fuel generalizing s suffix <;> cur_loop collectTagSuffixLoop
lemma collectTagHandleLoop_cur (chars : String) (fuel : Nat) (h : CI(s)) :
    CI((collectTagHandleLoop s chars fuel).2.2) := by
  induction fuel generalizing s chars <;> cur_loop collectTagHandleLoop
lemma collectHexDigitsLoop_cur (hex : String) (n : Nat) (h : CI(s)) :
    CI((collectHexDigitsLoop s hex n).2) := by
  induction n generalizing s hex <;> cur_loop collectHexDigitsLoop
lemma collectLineContentLoop_cur (content : String) (fuel : Nat) (h : CI(s)) :
    CI((collectLineContentLoop s content fuel).2) := by
  induction fuel generalizing s content <;> cur_loop collectLineContentLoop
lemma consumeExactSpaces_cur (count : Nat) (h : CI(s)) : CI((consumeExactSpaces s count).2) := by
  induction count generalizing s <;> cur_loop consumeExactSpaces
lemma parseBlockHeaderLoop_cur (chomp : ChompStyle) (explicitOffset : Option Nat) (fuel : Nat)
    (h : CI(s)) : CI((parseBlockHeaderLoop s chomp explicitOffset fuel).2.2) := by
  induction fuel generalizing s chomp explicitOffset <;> cur_loop parseBlockHeaderLoop
lemma skipBlankLinesLoop_cur (cnt fuel inputEnd : Nat) (h : CI(s)) :
    CI((skipBlankLinesLoop s cnt fuel inputEnd).2) := by
  induction fuel generalizing s cnt <;> cur_loop skipBlankLinesLoop
lemma scanBlockScalarSkipComment_cur (h : CI(s)) : CI((scanBlockScalarSkipComment s)) := by
  cur_fn scanBlockScalarSkipComment
lemma scanBlockScalarConsumeNewline_cur (hok : scanBlockScalarConsumeNewline s = .ok s') (h : CI(s)) :
    CI(s') := by
  cur_ok scanBlockScalarConsumeNewline hok
local macro "cur_fwd4" : tactic => `(tactic| (cur_fwd3; try have := scanBlockScalarConsumeNewline_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd4)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur])
lemma parseHexEscape_cur {n : Nat} {ch : Char} (hok : parseHexEscape s n = .ok (ch, s')) (h : CI(s)) :
    CI(s') := by
  cur_ok parseHexEscape hok

local macro "cur_fwd5" : tactic => `(tactic| (cur_fwd4; try have := parseHexEscape_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd5)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur])

lemma processEscape_cur {ch : Char} (hok : processEscape s = .ok (ch, s')) (h : CI(s)) : CI(s') := by
  cur_ok processEscape hok
lemma foldQuotedNewlinesLoop_cur (emptyCount fuel : Nat) (h : CI(s)) :
    CI((foldQuotedNewlinesLoop s emptyCount fuel).1) := by
  induction fuel generalizing s emptyCount <;> cur_loop foldQuotedNewlinesLoop
local macro "cur_fwd6" : tactic => `(tactic| (cur_fwd5; try have := processEscape_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd6)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur])
lemma foldQuotedNewlines_cur {content : String} (hok : foldQuotedNewlines s = .ok (content, s'))
    (h : CI(s)) : CI(s') := by
  cur_ok foldQuotedNewlines hok
lemma scanDocumentStart_cur (h : CI(s)) : CI((scanDocumentStart s)) := by cur_fn scanDocumentStart
lemma scanDocumentEnd_cur (hok : scanDocumentEnd s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanDocumentEnd hok
lemma scanYamlDirective_cur {s_ws : ScannerState} {startPos : YamlPos}
    (hok : scanYamlDirective s s_ws startPos = .ok s') (h : CI(s_ws)) : CI(s') := by
  cur_ok scanYamlDirective hok
lemma scanTagDirective_cur {s_ws : ScannerState} {startPos : YamlPos}
    (hok : scanTagDirective s s_ws startPos = .ok s') (h : CI(s_ws)) : CI(s') := by
  cur_ok scanTagDirective hok

local macro "cur_fwd7" : tactic => `(tactic| (cur_fwd6; try have := foldQuotedNewlines_cur ‹_›))
local macro "cur_fwd8" : tactic => `(tactic| (cur_fwd7; try have := scanDocumentEnd_cur ‹_›))
local macro "cur_fwd9" : tactic => `(tactic| (cur_fwd8; try have := scanYamlDirective_cur ‹_›))
local macro "cur_fwd10" : tactic => `(tactic| (cur_fwd9; try have := scanTagDirective_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd10)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur])
lemma scanDirective_cur (hok : scanDirective s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanDirective hok
lemma scanAnchorOrAlias_cur {isAnchor : Bool} (hok : scanAnchorOrAlias s isAnchor = .ok s') (h : CI(s)) :
    CI(s') := by
  cur_ok scanAnchorOrAlias hok
lemma scanVerbatimTag_cur {startPos : YamlPos} (hok : scanVerbatimTag s startPos = .ok s') (h : CI(s)) :
    CI(s') := by
  cur_ok scanVerbatimTag hok
lemma scanSecondaryTag_cur (startPos : YamlPos) (h : CI(s)) : CI((scanSecondaryTag s startPos)) := by
  cur_fn scanSecondaryTag
lemma scanNamedTag_cur (startPos : YamlPos) (inputEnd : Nat) (h : CI(s)) :
    CI((scanNamedTag s startPos inputEnd)) := by
  cur_fn scanNamedTag
local macro "cur_fwd11" : tactic => `(tactic| (cur_fwd10; try have := scanDirective_cur ‹_›))
local macro "cur_fwd12" : tactic => `(tactic| (cur_fwd11; try have := scanAnchorOrAlias_cur ‹_›))
local macro "cur_fwd13" : tactic => `(tactic| (cur_fwd12; try have := scanVerbatimTag_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd13)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur])
lemma scanTag_cur (hok : scanTag s = .ok s') (h : CI(s)) : CI(s') := by cur_ok scanTag hok
lemma collectBlockScalarLoop_cur (rawContent : String) (fuel contentIndent inputEnd : Nat) (h : CI(s)) :
    CI((collectBlockScalarLoop s rawContent fuel contentIndent inputEnd).2) := by
  induction fuel generalizing s rawContent <;> cur_loop collectBlockScalarLoop
local macro "cur_fwd14" : tactic => `(tactic| (cur_fwd13; try have := scanTag_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd14)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur])
lemma scanBlockScalarBody_cur {s_orig s_nl : ScannerState} {chomp : ChompStyle} {explicitOffset : Option Nat}
    {isLiteral : Bool} {startPos : YamlPos}
    (hok : scanBlockScalarBody s_orig s_nl chomp explicitOffset isLiteral startPos = .ok s')
    (h : CI(s_nl)) : CI(s') := by
  cur_ok scanBlockScalarBody hok
local macro "cur_fwd15" : tactic => `(tactic| (cur_fwd14; try have := scanBlockScalarBody_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd15)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur])
lemma scanBlockScalar_cur (hok : scanBlockScalar s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanBlockScalar hok
lemma collectDoubleQuotedLoop_cur {content r : String} {fuel : Nat} {startPos : YamlPos} {inFlow : Bool}
    {currentIndent : Int} {inputEnd pl : Nat}
    (hok : collectDoubleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd pl = .ok (r, s'))
    (h : CI(s)) : CI(s') := by
  induction fuel generalizing s content pl <;> cur_ok collectDoubleQuotedLoop hok
lemma collectSingleQuotedLoop_cur {content r : String} {fuel : Nat} {startPos : YamlPos} {inFlow : Bool}
    {currentIndent : Int} {inputEnd : Nat}
    (hok : collectSingleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd = .ok (r, s'))
    (h : CI(s)) : CI(s') := by
  induction fuel generalizing s content <;> cur_ok collectSingleQuotedLoop hok
local macro "cur_fwd16" : tactic => `(tactic| (cur_fwd15; try have := scanBlockScalar_cur ‹_›))
local macro "cur_fwd17" : tactic => `(tactic| (cur_fwd16; try have := collectDoubleQuotedLoop_cur ‹_›))
local macro "cur_fwd18" : tactic => `(tactic| (cur_fwd17; try have := collectSingleQuotedLoop_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd18)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur])
lemma scanDoubleQuoted_cur (hok : scanDoubleQuoted s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanDoubleQuoted hok
lemma scanSingleQuoted_cur (hok : scanSingleQuoted s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanSingleQuoted hok
lemma handleBlockLineBreak_cur {content c' : String} {contentIndent inputEnd : Nat}
    (hok : collectPlainScalar_handleBlockLineBreak s content contentIndent inputEnd = some (c', s'))
    (h : CI(s)) : CI(s') := by
  cur_ok collectPlainScalar_handleBlockLineBreak hok
lemma terminates_cur {c : Char} {content spaces : String} {inFlow : Bool} {r : PlainScalarResult}
    (hok : collectPlainScalar_terminates? c s content spaces inFlow = some r) (h : CI(s)) :
    CI(r.state) := by
  rw [L4YAML.Proofs.ScannerBound.terminates?_state_eq _ _ _ _ _ _ hok]; exact h
local macro "cur_fwd19" : tactic => `(tactic| (cur_fwd18; try have := scanDoubleQuoted_cur ‹_›))
local macro "cur_fwd20" : tactic => `(tactic| (cur_fwd19; try have := scanSingleQuoted_cur ‹_›))
local macro "cur_fwd21" : tactic => `(tactic| (cur_fwd20; try have := handleBlockLineBreak_cur ‹_›))
local macro "cur_fwd22" : tactic => `(tactic| (cur_fwd21; try have := terminates_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd22)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur])
lemma collectPlainScalarLoop_cur {content spaces : String} {fuel : Nat} {inFlow : Bool}
    {contentIndent inputEnd : Nat} {r : PlainScalarResult}
    (hok : collectPlainScalarLoop s content spaces fuel inFlow contentIndent inputEnd = .ok r)
    (h : CI(s)) : CI(r.state) := by
  induction fuel generalizing s content spaces r <;> cur_ok collectPlainScalarLoop hok
local macro "cur_fwd23" : tactic => `(tactic| (cur_fwd22; try have := collectPlainScalarLoop_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd23)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur])
lemma scanPlainScalar_cur (hok : scanPlainScalar s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanPlainScalar hok
lemma scanFlowSequenceStart_cur (h : CI(s)) : CI((scanFlowSequenceStart s)) := by
  cur_fn scanFlowSequenceStart
lemma scanFlowMappingStart_cur (h : CI(s)) : CI((scanFlowMappingStart s)) := by
  cur_fn scanFlowMappingStart
lemma scanFlowSequenceEnd_cur (h : CI(s)) : CI((scanFlowSequenceEnd s)) := by
  cur_fn scanFlowSequenceEnd
lemma scanFlowMappingEnd_cur (h : CI(s)) : CI((scanFlowMappingEnd s)) := by
  cur_fn scanFlowMappingEnd
lemma scanFlowEntry_cur (hok : scanFlowEntry s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanFlowEntry hok
lemma scanBlockEntry_cur (hok : scanBlockEntry s = .ok s') (h : CI(s)) : CI(s') := by
  cur_ok scanBlockEntry hok
lemma scanKey_cur (hok : scanKey s = .ok s') (h : CI(s)) : CI(s') := by cur_ok scanKey hok
lemma scanValueClearKey_cur (h : CI(s)) : CI((scanValueClearKey s)) := by cur_fn scanValueClearKey
lemma scanValuePrepare_cur (h : CI(s)) : CI((scanValuePrepare s)) := by cur_fn scanValuePrepare
local macro "cur_fwd24" : tactic => `(tactic| (cur_fwd23; try have := scanPlainScalar_cur ‹_›))
local macro "cur_fwd25" : tactic => `(tactic| (cur_fwd24; try have := scanFlowEntry_cur ‹_›))
local macro "cur_fwd26" : tactic => `(tactic| (cur_fwd25; try have := scanBlockEntry_cur ‹_›))
local macro "cur_fwd27" : tactic => `(tactic| (cur_fwd26; try have := scanKey_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd27)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur, scanFlowSequenceStart_cur, scanFlowMappingStart_cur, scanFlowSequenceEnd_cur,
  scanFlowMappingEnd_cur, scanValueClearKey_cur, scanValuePrepare_cur])
lemma scanValue_cur (hok : scanValue s = .ok s') (h : CI(s)) : CI(s') := by cur_ok scanValue hok
local macro "cur_fwd28" : tactic => `(tactic| (cur_fwd27; try have := scanValue_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd28)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur, scanFlowSequenceStart_cur, scanFlowMappingStart_cur, scanFlowSequenceEnd_cur,
  scanFlowMappingEnd_cur, scanValueClearKey_cur, scanValuePrepare_cur])
lemma dispatchFlowIndicators_cur {c : Char} (hok : scanNextToken_dispatchFlowIndicators s c = .ok (some s'))
    (h : CI(s)) : CI(s') := by
  cur_ok scanNextToken_dispatchFlowIndicators hok
lemma dispatchBlockIndicators_cur {c : Char} (hok : scanNextToken_dispatchBlockIndicators s c = .ok (some s'))
    (h : CI(s)) : CI(s') := by
  cur_ok scanNextToken_dispatchBlockIndicators hok
lemma dispatchStructural_cur {c : Char} (hok : scanNextToken_dispatchStructural s c = .ok (some s'))
    (h : CI(s)) : CI(s') := by
  cur_ok scanNextToken_dispatchStructural hok
lemma dispatchContent_cur {c : Char} (hok : scanNextToken_dispatchContent s c = .ok s')
    (h : CI(s)) : CI(s') := by
  cur_ok scanNextToken_dispatchContent hok
lemma preprocess_cur {c : Char} (hok : scanNextToken_preprocess s = .ok (some (s', c)))
    (h : CI(s)) : CI(s') := by
  cur_ok scanNextToken_preprocess hok
local macro "cur_fwd29" : tactic => `(tactic| (cur_fwd28; try have := dispatchFlowIndicators_cur ‹_›))
local macro "cur_fwd30" : tactic => `(tactic| (cur_fwd29; try have := dispatchBlockIndicators_cur ‹_›))
local macro "cur_fwd31" : tactic => `(tactic| (cur_fwd30; try have := dispatchStructural_cur ‹_›))
local macro "cur_fwd32" : tactic => `(tactic| (cur_fwd31; try have := dispatchContent_cur ‹_›))
local macro "cur_fwd33" : tactic => `(tactic| (cur_fwd32; try have := preprocess_cur ‹_›))
macro_rules | `(tactic| cur_fwd) => `(tactic| cur_fwd33)
macro_rules | `(tactic| cur) => `(tactic| solve_by_elim (maxDepth := 20) (transparency := .reducible) only [*, CursorInv.adv,
  emit_cur, emitAt_cur, ite_cur, closeStaleAt_cur, readPendingKey_cur, advanceNLoop_cur, advanceN_cur,
  pushSequenceIndent_cur, pushMappingIndent_cur, saveSimpleKey_cur, closeStaleExplicitKey_cur,
  unwindIndentsLoop_cur, unwindIndents_cur, skipWhitespaceLoop_cur, skipWhitespace_cur, skipSpacesLoop_cur,
  skipSpaces_cur, skipToEndOfLineLoop_cur, skipToEndOfLine_cur, skipDocEndWhitespace_cur, skipTrailingSpaces_cur,
  collectCommentTextLoop_cur, consumeNewline_cur, skipToContentComment_cur, collectDirectiveNameLoop_cur,
  collectAnchorNameLoop_cur, collectVersionMajorLoop_cur, collectVersionMinorLoop_cur,
  collectTagHandleDirectiveLoop_cur, collectTagPrefixLoop_cur, collectVerbatimTagLoop_cur,
  collectTagSuffixLoop_cur, collectTagHandleLoop_cur, collectHexDigitsLoop_cur, collectLineContentLoop_cur,
  consumeExactSpaces_cur, parseBlockHeaderLoop_cur, skipBlankLinesLoop_cur, scanBlockScalarSkipComment_cur,
  foldQuotedNewlinesLoop_cur, scanDocumentStart_cur, scanSecondaryTag_cur, scanNamedTag_cur,
  collectBlockScalarLoop_cur, scanFlowSequenceStart_cur, scanFlowMappingStart_cur, scanFlowSequenceEnd_cur,
  scanFlowMappingEnd_cur, scanValueClearKey_cur, scanValuePrepare_cur])
/-- **The step**: `scanNextToken` keeps the invariant. -/
lemma scanNextToken_cur (hok : scanNextToken s = .ok (some s')) (h : CI(s)) : CI(s') := by
  cur_ok scanNextToken hok

/-! ### The seed, the prefix -/

/-- The seed has the invariant, on its own input. -/
lemma scanSeed_cur (input : String) : CursorInv (scanSeed input) ∧ (scanSeed input).input = input := by
  let s := (ScannerState.mk' input).emit .streamStart
  have he : s.inputEnd = s.input.utf8ByteSize := rfl
  have hs : s.input.toList = [] ++ input.toList := rfl
  have ho : listByteSize [] = s.offset := rfl
  unfold scanSeed
  split
  · rename_i hp
    have hp : s.peek? = some '\uFEFF' := hp
    unfold ScannerState.peek? at hp
    split at hp
    · rename_i hlt
      have hg := Option.some.inj hp
      obtain ⟨r, hr, hn⟩ := split_next he hs ho hlt
      rw [hg] at hr hn
      unfold ScannerState.consumeBOM
      refine ⟨?_, advance_input s⟩
      show Cur s.advance.input s.advance.inputEnd s.advance.offset 0
      rw [advance_input, advance_inputEnd, advance_offset_eq s hlt]
      exact ⟨he, ['\uFEFF'], r, by rw [hs, hr]; rfl, hn, by simp, rfl⟩
    · cases hp
  · rename_i hp
    refine ⟨⟨rfl, [], input.toList, rfl, rfl, fun _ hh => hp ?_, rfl⟩, rfl⟩
    show s.peek? = _
    unfold ScannerState.peek?
    split
    · rename_i hlt
      obtain ⟨r, hr, -⟩ := split_next he hs ho hlt
      rw [hr] at hh; exact hh
    · rename_i hge
      have : input.toList = [] := by
        match hl : input.toList with
        | [] => rfl
        | c :: r =>
          exact absurd (show s.offset < s.inputEnd by
            show 0 < input.utf8ByteSize
            rw [utf8ByteSize_eq_listByteSize, hl]; have := Char.utf8Size_pos c; simp [listByteSize]; omega) hge
      rw [this] at hh; cases hh
/-- **The invariant holds along a scan**, on the scan's input. -/
lemma cursorInv_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    CursorInv s ∧ s.input = input := by
  induction path with
  | seed => exact scanSeed_cur input
  | step p h ih =>
    obtain ⟨sp, hc⟩ := corr_of_prefix p
    exact ⟨scanNextToken_cur h ih.1, (scanNextToken_input hc h).trans ih.2⟩

/-- Two prefixes of one list with one byte size are one prefix. -/
lemma prefix_unique {p : List Char} : ∀ {q r r' : List Char}, p ++ r = q ++ r' →
    listByteSize p = listByteSize q → p = q := by
  induction p with
  | nil =>
    intro q r r' _ h
    match q, h with
    | [], _ => rfl
    | c :: q, h => have := Char.utf8Size_pos c; simp [listByteSize] at h; omega
  | cons c p ih =>
    intro q r r' he h
    match q, he, h with
    | [], _, h => have := Char.utf8Size_pos c; simp [listByteSize] at h; omega
    | d :: q, he, h =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [ih he (by simpa [listByteSize] using h)]

/-- **The cursor along a scan**: the line and column are `cursorAt` of the characters in front of
the offset, and the offset does not split a `\r\n` pair. -/
lemma cursor_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    ∃ pre rest, input.toList = pre ++ rest ∧ listByteSize pre = s.offset ∧
      ¬ (pre.getLast? = some '\r' ∧ rest.head? = some '\n') ∧ (s.line, s.col) = cursorAt pre := by
  obtain ⟨⟨-, pre, rest, hs, ho, -, hc⟩, hi⟩ := cursorInv_of_prefix path
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, hqo⟩ := hcorr.input_prefix
  obtain rfl : pre = q := prefix_unique (hs.symm.trans hq) (ho.trans hqo.symm)
  obtain ⟨-, -, -, hl, hx, -⟩ := hcorr.line_col pre hq
  exact ⟨pre, _, hi ▸ hq, ho, hx, by rw [hl, hc]; rfl⟩

end L4YAML.Proofs.CursorReplay

end Blanket
