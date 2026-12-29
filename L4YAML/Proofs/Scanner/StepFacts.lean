/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Scanner.CursorReplay
public import L4YAML.Proofs.Scanner.IndentReplay
public import L4YAML.Proofs.Scanner.PropsAdjacent
public import L4YAML.Proofs.Scanner.ContentAllowDirectives

@[expose] public section Blanket

/-! # Three facts of a scanner step outside flow (item 906)

Statements over the scanner state alone, along `ScanPrefix`; no grammar-side term.

* (a) `Behind`: behind a last token that is an indicator, a marker or a flow opener, the cursor is the token's
  position plus its width, in bytes, on its line.  `AtIndent`: outside flow a last `-` or `?` stands at the top
  indentation level's column, a last `:` at or right of it, and a simple key is allowed.  `ColonAtIndent`: a
  last `:` right of that column closes an implicit key at that column.
* (b) `LevelsPre`: preprocessing cuts `levelsOf` to the levels no wider than the column it lands on, outside
  flow, and keeps it inside; a content token keeps it.
* (c) `KeySaved`: where a simple key is allowed, the state behind an alias holds one at the alias's column on
  its line.

Adversarial grid: `P906` in `Tests/AdversarialInstantiation.lean`. -/

namespace L4YAML.Proofs.StepFacts

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-! ### The statements -/

/-- The width in bytes of an indicator, a marker or a flow opener. -/
def indicator : YamlToken → Option Nat
  | .value | .blockEntry | .key | .flowEntry | .flowSequenceStart | .flowMappingStart => some 1
  | .documentStart | .documentEnd => some 3
  | _ => none

/-- (a) The cursor behind a last indicator: its position plus its width. -/
def Behind (s : ScannerState) : Prop :=
  ∀ v ∈ s.tokens.back?, ∀ wd ∈ indicator v.val,
    s.offset = v.pos.offset + wd ∧ s.line = v.pos.line ∧ s.col = v.pos.col + wd

/-- A block indicator. -/
def blockInd : YamlToken → Bool
  | .blockEntry | .key | .value => true
  | _ => false

/-- (a) Outside flow, a last block indicator against the top indentation level: `-` and `?` at its column, `:`
at or right of it; a simple key is allowed behind it. -/
def AtIndent (s : ScannerState) : Prop :=
  s.flowLevel = 0 → ∀ v ∈ s.tokens.back?, blockInd v.val = true →
    s.simpleKeyAllowed = true ∧ s.currentIndent ≤ (v.pos.col : Int) ∧
      (v.val ≠ .value → (v.pos.col : Int) = s.currentIndent)

/-- The last `.key` at column `w` starts the token behind it: an implicit key's. -/
def implicitKeyAt (toks : List (Positioned YamlToken)) (w : Nat) : Bool :=
  let rev := toks.reverse
  let after := rev.takeWhile fun t => !(t.val == .key && t.pos.col == w)
  ((rev.drop after.length).head?.map fun k =>
    (after.getLast?.map (·.pos.offset == k.pos.offset)).getD false).getD false

/-- (a) Outside flow, a last `:` right of the top level's column closes an implicit key at that column. -/
def ColonAtIndent (s : ScannerState) : Prop :=
  s.flowLevel = 0 → ∀ v ∈ s.tokens.back?, v.val = .value →
    (v.pos.col : Int) = s.currentIndent ∨ implicitKeyAt s.tokens.toList s.currentIndent.toNat = true

/-- The levels no wider than column `k` on top. -/
def cutLevels (k : Nat) (l : List FrameLevel) : List FrameLevel := l.dropWhile fun x => decide (k < x.width)

/-- (b) The levels behind preprocessing `s` to `p`. -/
def LevelsPre (s p : ScannerState) : Prop :=
  levelsOf p = if s.flowLevel = 0 then cutLevels p.col (levelsOf s) else levelsOf s

/-- (c) A simple key is saved at the column of `p`, on the line of `s'`. -/
def KeySaved (p s' : ScannerState) : Prop :=
  s'.simpleKey.possible = true ∧ s'.simpleKey.pos.line = s'.line ∧ s'.simpleKey.pos.col = p.col

instance (s : ScannerState) : Decidable (Behind s) := by unfold Behind; infer_instance
instance (s : ScannerState) : Decidable (AtIndent s) := by unfold AtIndent; infer_instance
instance (s : ScannerState) : Decidable (ColonAtIndent s) := by unfold ColonAtIndent; infer_instance
instance (s p : ScannerState) : Decidable (LevelsPre s p) := by unfold LevelsPre; infer_instance
instance (p s' : ScannerState) : Decidable (KeySaved p s') := by unfold KeySaved; infer_instance

/-- `advance` over a character that is no break: its bytes, one column, the same line. -/
lemma advance_at {s : ScannerState} {c : Char} (hpk : s.peek? = some c) (h1 : c ≠ '\n') (h2 : c ≠ '\r') :
    s.advance.offset = s.offset + c.utf8Size ∧ s.advance.line = s.line ∧ s.advance.col = s.col + 1 ∧
      s.advance.tokens = s.tokens := by
  unfold ScannerState.peek? at hpk
  split at hpk
  · rename_i hlt
    obtain rfl := Option.some.inj hpk
    unfold ScannerState.advance
    simp [hlt, h1, h2, String.Pos.Raw.next]
  · cases hpk

/-- The cursor and the last token `Behind` reads. -/
def core (s : ScannerState) : Option (Positioned YamlToken) × Nat × Nat × Nat := (s.tokens.back?, s.offset, s.line, s.col)

lemma Behind.congr {a b : ScannerState} (h : core b = core a) (ha : Behind a) : Behind b := by
  simp only [core, Prod.mk.injEq] at h
  unfold Behind at ha ⊢
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; exact ha

/-- A one-byte indicator emitted and stepped over. -/
lemma behind_emit {m : ScannerState} {t : YamlToken} {c : Char} (hpk : m.peek? = some c) (hc : c.utf8Size = 1)
    (h1 : c ≠ '\n') (h2 : c ≠ '\r') (ht : indicator t = some 1) : Behind (m.emit t).advance := by
  obtain ⟨ho, hl, hcol, htok⟩ := advance_at (s := m.emit t) hpk h1 h2
  intro v hv wd hwd
  rw [htok] at hv
  simp only [ScannerState.emit, Array.back?_push, Option.mem_def, Option.some.injEq] at hv
  subst hv
  simp only [ht, Option.mem_def, Option.some.injEq] at hwd
  subst hwd
  exact ⟨by rw [ho, hc]; rfl, hl, hcol⟩

lemma pushSequenceIndent_peek (s : ScannerState) (col : Int) : (pushSequenceIndent s col).peek? = s.peek? := by
  unfold pushSequenceIndent; split <;> rfl
lemma pushMappingIndent_peek (s : ScannerState) (col : Int) : (pushMappingIndent s col).peek? = s.peek? := by
  unfold pushMappingIndent; split <;> rfl
lemma scanValuePrepare_peek (s : ScannerState) : (scanValuePrepare s).peek? = s.peek? := by
  unfold scanValuePrepare; repeat' split
  all_goals first | rfl | exact pushMappingIndent_peek _ _
lemma scanValueClearKey_peek (s : ScannerState) : (scanValueClearKey s).peek? = s.peek? := by
  unfold scanValueClearKey; repeat' split
  all_goals rfl

lemma behind_flowSequenceStart {p : ScannerState} (hpk : p.peek? = some '[') : Behind (scanFlowSequenceStart p) :=
  (behind_emit (m := { p with simpleKey := { possible := false } }) (t := .flowSequenceStart) hpk rfl (by decide) (by decide) rfl).congr rfl
lemma behind_flowMappingStart {p : ScannerState} (hpk : p.peek? = some '{') : Behind (scanFlowMappingStart p) :=
  (behind_emit (m := { p with simpleKey := { possible := false } }) (t := .flowMappingStart) hpk rfl (by decide) (by decide) rfl).congr rfl
lemma behind_flowEntry {p s' : ScannerState} (hpk : p.peek? = some ',') (h : scanFlowEntry p = .ok s') : Behind s' := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals exact (behind_emit (m := p) (t := .flowEntry) hpk rfl (by decide) (by decide) rfl).congr rfl
lemma behind_blockEntry {p s' : ScannerState} (hpk : p.peek? = some '-') (h : scanBlockEntry p = .ok s') : Behind s' := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals first
    | exact (behind_emit (m := pushSequenceIndent p p.col) (t := .blockEntry) ((pushSequenceIndent_peek _ _).trans hpk) rfl (by decide) (by decide) rfl).congr rfl
    | exact (behind_emit (m := p) (t := .blockEntry) hpk rfl (by decide) (by decide) rfl).congr rfl
lemma behind_key {p s' : ScannerState} (hpk : p.peek? = some '?') (h : scanKey p = .ok s') : Behind s' := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals first
    | exact (behind_emit (m := pushMappingIndent p p.col) (t := .key) ((pushMappingIndent_peek _ _).trans hpk) rfl (by decide) (by decide) rfl).congr rfl
    | exact (behind_emit (m := p) (t := .key) hpk rfl (by decide) (by decide) rfl).congr rfl
lemma behind_value {p s' : ScannerState} (hpk : p.peek? = some ':') (h : scanValue p = .ok s') : Behind s' := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals exact (behind_emit (m := scanValuePrepare (scanValueClearKey p)) (t := .value)
    ((scanValuePrepare_peek _).trans ((scanValueClearKey_peek _).trans hpk)) rfl (by decide) (by decide) rfl).congr rfl

open L4YAML.Proofs.PreprocessIndentStable (currentIndent_of_indents_eq) in
/-- What `AtIndent` reads behind an emitted block indicator: the level under it and the key flag. -/
lemma atIndent_emit {m s' : ScannerState} {t : YamlToken}
    (hb : s'.tokens.back? = (m.emit t).tokens.back?) (hi : s'.indents = m.indents) (hk : s'.simpleKeyAllowed = true)
    (hle : m.currentIndent ≤ (m.col : Int)) (heq : t ≠ .value → (m.col : Int) = m.currentIndent) : AtIndent s' := by
  intro _ v hv _
  rw [hb] at hv
  simp only [ScannerState.emit, Array.back?_push, Option.mem_def, Option.some.injEq] at hv
  subst hv
  rw [currentIndent_of_indents_eq hi]
  exact ⟨hk, hle, heq⟩

lemma pushSequenceIndent_top {s : ScannerState} {col : Int} (h : s.currentIndent ≤ col) :
    (pushSequenceIndent s col).currentIndent = col ∧ (pushSequenceIndent s col).col = s.col := by
  unfold pushSequenceIndent
  split
  · exact ⟨by simp [ScannerState.currentIndent, ScannerState.emit, Array.back?_push], rfl⟩
  · exact ⟨by omega, rfl⟩
lemma pushMappingIndent_top {s : ScannerState} {col : Int} (h : s.currentIndent ≤ col) :
    (pushMappingIndent s col).currentIndent = col ∧ (pushMappingIndent s col).col = s.col := by
  unfold pushMappingIndent
  split
  · exact ⟨by simp [ScannerState.currentIndent, ScannerState.emit, Array.back?_push], rfl⟩
  · exact ⟨by omega, rfl⟩

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerLoopInvariant L4YAML.Proofs.ScannerContracts in
lemma atIndent_blockEntry {p s' : ScannerState} (hnf : p.inFlow = false) (hfl : p.currentIndent ≤ (p.col : Int))
    (h : scanBlockEntry p = .ok s') : AtIndent s' := by
  obtain ⟨h1, h2⟩ := pushSequenceIndent_top hfl
  unfold scanBlockEntry at h
  simp only [hnf, bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals
    refine atIndent_emit (m := pushSequenceIndent p p.col) (t := .blockEntry) ?_ ?_ rfl ?_ ?_
  all_goals first
    | (dsimp only; rw [advance_preserves_tokens]; done)
    | (dsimp only; rw [advance_indents, emit_indents]; done)
    | (rw [h1, h2]; exact Int.le_refl _)
    | (intro _; rw [h1, h2]; done)

open L4YAML.Proofs.DirectiveRuns (vals toks isDirTok)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (step_kind MarkerStep IndicatorStep ContentStep ScanBundle)

/-- The last token is no indicator. -/
def Quiet (s : ScannerState) : Prop := ∀ t ∈ (vals s).getLast?, indicator t = none

lemma back_vals (s : ScannerState) : s.tokens.back?.map (·.val) = (vals s).getLast? := by
  simp [vals, toks, List.getLast?_map, ← Array.getLast?_toList]

lemma Behind.of_quiet {s : ScannerState} (h : Quiet s) : Behind s := by
  intro v hv wd hwd
  have := h v.val (by rw [← back_vals, Option.mem_def.mp hv]; rfl)
  rw [this] at hwd; cases hwd

lemma quiet_of_push {s : ScannerState} {a : Array (Positioned YamlToken)} {q : Positioned YamlToken}
    (h : s.tokens = a.push q) (hq : indicator q.val = none) : Quiet s := by
  intro t ht
  simp only [vals, toks, h, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    List.getLast?_append, List.getLast?_singleton, Option.mem_def, Option.some_or, Option.some.injEq] at ht
  exact ht ▸ hq

lemma peekAt_succ {s : ScannerState} {n : Nat} {c : Char} (h : s.peekAt? (n + 1) = some c) :
    s.advance.peekAt? n = some c := by
  unfold ScannerState.peekAt? at h ⊢
  unfold ScannerState.peekAt?Loop at h
  split at h
  · rename_i hlt
    unfold ScannerState.advance
    simp only [hlt, ↓reduceIte]
    repeat' split
    all_goals exact h
  · cases h

/-- A three-byte marker emitted and stepped over. -/
lemma behind_marker {m : ScannerState} {t : YamlToken} {a : Char} (h0 : m.peekAt? 0 = some a) (h1 : m.peekAt? 1 = some a)
    (h2 : m.peekAt? 2 = some a) (ha : a.utf8Size = 1) (hn : a ≠ '\n') (hr : a ≠ '\r') (ht : indicator t = some 3) :
    Behind ((m.emit t).advanceN 3) := by
  have e0 : (m.emit t).peek? = some a := h0
  obtain ⟨o1, l1, c1, t1⟩ := advance_at e0 hn hr
  have e1 : (m.emit t).advance.peek? = some a := peekAt_succ (s := m.emit t) h1
  obtain ⟨o2, l2, c2, t2⟩ := advance_at e1 hn hr
  have e2 : (m.emit t).advance.advance.peek? = some a := peekAt_succ (peekAt_succ (s := m.emit t) h2)
  obtain ⟨o3, l3, c3, t3⟩ := advance_at e2 hn hr
  intro v hv wd hwd
  have hv' : (m.emit t).tokens.back? = some v := by rw [← t1, ← t2, ← t3]; exact hv
  simp only [ScannerState.emit, Array.back?_push, Option.some.injEq] at hv'
  subst hv'
  simp only [ht, Option.mem_def, Option.some.injEq] at hwd
  subst hwd
  refine ⟨?_, ?_, ?_⟩
  · show (m.emit t).advance.advance.advance.offset = _
    rw [o3, o2, o1, ha]; rfl
  · show (m.emit t).advance.advance.advance.line = _
    rw [l3, l2, l1]; rfl
  · show (m.emit t).advance.advance.advance.col = _
    rw [c3, c2, c1]; rfl

/-- What puts a placeholder in front of a reserved directive: where a directive may stand, the scan is
outside flow and behind an indicator a simple key is allowed. -/
def Dir (s : ScannerState) : Prop :=
  s.allowDirectives = true → s.flowLevel = 0 ∧ (Quiet s ∨ s.simpleKeyAllowed = true)

lemma quiet_congr {a b : ScannerState} (h : b.tokens = a.tokens) (ha : Quiet a) : Quiet b := by
  unfold Quiet vals at *; rw [h]; exact ha

open L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.PropsAdjacent L4YAML.Proofs.StreamAccum in
/-- **The placeholder in front of a reserved directive**: a directive's step leaves no indicator last. -/
lemma quiet_directive {s p s' : ScannerState} {c : Char} (hD : Dir s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hd : scanDirective p = .ok s') :
    Quiet s' ∧ s'.flowLevel = 0 := by
  have had : s.allowDirectives = true :=
    (preprocess_preserves_allowDirectives s p c hpre).symm.trans (scanDirective_allowDirectives hd)
  obtain ⟨hfl, hq⟩ := hD had
  have hpf : p.flowLevel = 0 := (L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre).trans hfl
  have hp : Quiet p := by
    obtain ⟨X, ⟨E, hX, hE, hE0⟩, hc⟩ := preprocess_tokens hpre
    rcases hc with ⟨hpt, hna⟩ | ⟨q, hpt, hq', -⟩
    · by_cases he : E = []
      · rcases hq with hq | hk
        · exact quiet_congr (hpt.trans (hE0 he)) hq
        · have := preprocess_simpleKeyAllowed_mono hk hpre
          rw [hna (by simp [ScannerState.inFlow, hpf])] at this; cases this
      · intro t ht
        have hv : vals p = vals s ++ E := by unfold vals; rw [hpt]; exact hX
        obtain ⟨x, hx⟩ : ∃ x, E.getLast? = some x := by
          cases hh : E.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hh) he
          | some x => exact ⟨x, rfl⟩
        rw [hv, List.getLast?_append, hx] at ht
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at ht
        rw [← ht, hE x (List.mem_of_getLast? hx)]; rfl
    · exact quiet_of_push hpt (by rw [hq']; rfl)
  refine ⟨?_, (L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_flowLevel p s' hd).trans hpf⟩
  rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' hd).1 with hv | ⟨d, hv, hd'⟩
  · unfold Quiet at *; rw [hv]; exact hp
  · intro t ht
    rw [hv, List.getLast?_concat] at ht
    obtain rfl := Option.some.inj ht
    cases d <;> simp_all [isDirTok, indicator]

lemma unwind_peekAt (s : ScannerState) (col : Int) (n : Nat) : (unwindIndents s col).peekAt? n = s.peekAt? n := by
  obtain ⟨h1, h2, h3, -, -⟩ := L4YAML.Proofs.ColFloor.unwindIndentsLoop_cursor s.indents.size s col
  unfold unwindIndents ScannerState.peekAt?
  rw [h1, h2, h3]

lemma behind_documentStart {p : ScannerState} (h : atDocumentStart p = true) : Behind (scanDocumentStart p) := by
  simp only [atDocumentStart, Bool.and_eq_true, beq_iff_eq] at h
  exact (behind_marker (m := { unwindIndents p (-1) with simpleKey := { possible := false } }) (t := .documentStart)
    ((unwind_peekAt p _ 0).trans h.1.1.1.2) ((unwind_peekAt p _ 1).trans h.1.1.2) ((unwind_peekAt p _ 2).trans h.1.2)
    rfl (by decide) (by decide) rfl).congr rfl

lemma behind_documentEnd {p s' : ScannerState} (h : atDocumentEnd p = true) (he : scanDocumentEnd p = .ok s') :
    Behind s' ∧ s'.simpleKeyAllowed = true := by
  simp only [atDocumentEnd, Bool.and_eq_true, beq_iff_eq] at h
  unfold scanDocumentEnd at he
  simp only [bind, Except.bind] at he
  repeat (any_goals (split at he))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at he; subst he)
  all_goals exact ⟨(behind_marker (m := { unwindIndents p (-1) with simpleKey := { possible := false } }) (t := .documentEnd)
    ((unwind_peekAt p _ 0).trans h.1.1.1.2) ((unwind_peekAt p _ 1).trans h.1.1.2) ((unwind_peekAt p _ 2).trans h.1.2)
    rfl (by decide) (by decide) rfl).congr rfl, rfl⟩

lemma adOf_fields (p : ScannerState) : (adOf p).allowDirectives = false ∧ (adOf p).peek? = p.peek? ∧
    (adOf p).tokens = p.tokens := by
  unfold adOf; split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨by rename_i h; simpa using h, rfl, rfl⟩

lemma dir_of_not {s : ScannerState} (h : s.allowDirectives = false) : Dir s := fun h' => by
  rw [h] at h'; cases h'

/-- The flow dispatch by its character. -/
lemma flow_elim {q s' : ScannerState} {c : Char} (h : scanNextToken_dispatchFlowIndicators q c = .ok (some s')) :
    (c = '[' ∧ s' = scanFlowSequenceStart q) ∨ (c = ']' ∧ s' = scanFlowSequenceEnd q) ∨
    (c = '{' ∧ s' = scanFlowMappingStart q) ∨ (c = '}' ∧ s' = scanFlowMappingEnd q) ∨
    (c = ',' ∧ scanFlowEntry q = .ok s') := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  by_cases h1 : c = '['
  · subst h1; simp at h; exact .inl ⟨rfl, h.symm⟩
  by_cases h2 : c = ']'
  · subst h2
    simp only [show (']' == '[') = false from rfl, show (']' == ']') = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first | cases h; done | (simp at h; exact .inr (.inl ⟨rfl, h.symm⟩))
  by_cases h3 : c = '{'
  · subst h3; simp at h; exact .inr (.inr (.inl ⟨rfl, h.symm⟩))
  by_cases h4 : c = '}'
  · subst h4
    simp only [show ('}' == '[') = false from rfl, show ('}' == ']') = false from rfl, show ('}' == '{') = false from rfl,
      show ('}' == '}') = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first | cases h; done | (simp at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.symm⟩))))
  by_cases h5 : c = ','
  · subst h5
    simp only [show (',' == '[') = false from rfl, show (',' == ']') = false from rfl, show (',' == '{') = false from rfl,
      show (',' == '}') = false from rfl, show (',' == ',') = true from rfl, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first | cases h; done | (simp at h; subst h; exact .inr (.inr (.inr (.inr ⟨rfl, by assumption⟩))))
  simp [h1, h2, h3, h4, h5] at h

/-- A document marker is not taken inside flow. -/
lemma marker_outside_flow {s p s' : ScannerState} {c : Char} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : atDocumentEnd p = true) : p.flowLevel = 0 := by
  by_cases hf : p.flowLevel = 0
  · exact hf
  exfalso
  have hin : p.inFlow = true := by simp [ScannerState.inFlow]; omega
  have hcol : (p.col == 0) = true := by
    simp only [atDocumentEnd, Bool.and_eq_true] at hat; exact hat.1.1.1.1
  have hs : ∀ r, scanNextToken_dispatchStructural p c ≠ .ok r := by
    intro r hr
    unfold scanNextToken_dispatchStructural at hr
    simp only [hin, hcol, hat, Bool.true_and, Bool.or_true, ↓reduceIte] at hr
    repeat' split at hr
    all_goals cases hr
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure, hpre] at h
  repeat' split at h
  all_goals first | cases h; done | exact hs _ (by assumption)

open L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.StreamAccum L4YAML.Proofs.DirectiveRuns in
/-- **One step**: the cursor is behind a last indicator, and the directive gate is kept. -/
lemma behind_step {s s' : ScannerState} (hD : Dir s) (h : scanNextToken s = .ok (some s')) :
    Behind s' ∧ Dir s' := by
  obtain ⟨p, c, hpre, hk⟩ := step_kind h
  have hpk : (adOf p).peek? = some c :=
    (adOf_fields p).2.1.trans (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hpre)
  rcases hk with ⟨-, -, -, hd⟩ | (⟨hat, rfl⟩ | ⟨hat, he⟩) | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
  · obtain ⟨hq, hfl⟩ := quiet_directive hD hpre hd
    exact ⟨.of_quiet hq, fun _ => ⟨hfl, .inl hq⟩⟩
  · exact ⟨behind_documentStart hat, dir_of_not (scanDocumentStart_fields p).2.2.1⟩
  · obtain ⟨hB, hk⟩ := behind_documentEnd hat he
    refine ⟨hB, fun _ => ⟨?_, .inr hk⟩⟩
    exact (L4YAML.Proofs.ScannerCorrectness.scanDocumentEnd_preserves_flowLevel p s' he).trans
      (marker_outside_flow h hpre hat)
  · refine ⟨?_, dir_of_not ((dispatchFlowIndicators_preserves_allowDirectives hf).trans (adOf_fields p).1)⟩
    rcases flow_elim hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
    · exact behind_flowSequenceStart hpk
    · exact .of_quiet (fun t ht => by rw [scanFlowSequenceEnd_vals, List.getLast?_concat] at ht; cases ht; rfl)
    · exact behind_flowMappingStart hpk
    · exact .of_quiet (fun t ht => by rw [scanFlowMappingEnd_vals, List.getLast?_concat] at ht; cases ht; rfl)
    · exact behind_flowEntry hpk hx
  · refine ⟨?_, dir_of_not ((dispatchBlockIndicators_preserves_allowDirectives hb).trans (adOf_fields p).1)⟩
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact behind_blockEntry hpk hx
    · exact behind_key hpk hx
    · exact behind_value hpk hx
  · refine ⟨.of_quiet ?_, dir_of_not ((dispatchContent_preserves_allowDirectives _ c s' hc).trans (adOf_fields p).1)⟩
    by_cases ha : c = '&'
    · subst ha; obtain ⟨n, hn⟩ := dispatchContent_anchor_tokens hc
      exact quiet_of_push hn rfl
    by_cases hb : c = '!'
    · subst hb; obtain ⟨a, b, hn⟩ := dispatchContent_tag_tokens hc
      exact quiet_of_push hn rfl
    obtain ⟨t, ht, hn⟩ := dispatchContent_tokens_push hc ha hb
    exact quiet_of_push hn (by cases t <;> simp_all [YamlToken.isNodeBody, indicator])

lemma seed_quiet (i : String) : Quiet (scanSeed i) ∧ (scanSeed i).flowLevel = 0 := by
  unfold scanSeed
  split
  · exact ⟨quiet_of_push (a := #[]) (q := ⟨(ScannerState.mk' i).currentPos, .streamStart, (ScannerState.mk' i).currentPos⟩)
      (by simp [ScannerState.consumeBOM, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit,
        ScannerState.mk']) rfl,
      by simp [ScannerState.consumeBOM, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit,
        ScannerState.mk']⟩
  · exact ⟨quiet_of_push (a := #[]) (q := ⟨(ScannerState.mk' i).currentPos, .streamStart, (ScannerState.mk' i).currentPos⟩)
      (by simp [ScannerState.emit, ScannerState.mk']) rfl, rfl⟩

/-- **(a) The cursor behind a last indicator, at every state of a scan.** -/
lemma behind_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : Behind s ∧ Dir s := by
  induction path with
  | seed => exact ⟨.of_quiet (seed_quiet i).1, fun _ => ⟨(seed_quiet i).2, .inl (seed_quiet i).1⟩⟩
  | step _ h ih => exact behind_step ih.2 h

/-- **(a), the offset form**: behind a last indicator, a marker or a flow opener the cursor is the
token's position plus its width: the byte offset, the line and the column. -/
lemma offset_behind_indicator {i : String} {s : ScannerState} (path : ScanPrefix i s)
    {L₀ : List (Positioned YamlToken)} {v : Positioned YamlToken} {wd : Nat}
    (hl : s.tokens.toList = L₀ ++ [v]) (hw : indicator v.val = some wd) :
    s.offset = v.pos.offset + wd ∧ s.line = v.pos.line ∧ s.col = v.pos.col + wd :=
  (behind_of_prefix path).1 v (by rw [Option.mem_def, ← Array.getLast?_toList, hl, List.getLast?_concat]) wd hw

/-! ### (a) The indicator against the top indentation level -/

lemma AtIndent.of_flow {s : ScannerState} (h : s.flowLevel ≠ 0) : AtIndent s := fun h0 => absurd h0 h

lemma AtIndent.of_last {s : ScannerState} (h : ∀ t ∈ (vals s).getLast?, blockInd t = false) : AtIndent s := by
  intro _ v hv hb
  rw [h v.val (by rw [← back_vals, Option.mem_def.mp hv]; rfl)] at hb; cases hb

lemma AtIndent.of_quiet {s : ScannerState} (h : Quiet s) : AtIndent s :=
  .of_last fun t ht => by have := h t ht; cases t <;> simp_all [indicator, blockInd]

lemma AtIndent.of_vals {s : ScannerState} {l : List YamlToken} {t : YamlToken} (h : vals s = l ++ [t])
    (hb : blockInd t = false) : AtIndent s :=
  .of_last fun u hu => by rw [h, List.getLast?_concat] at hu; cases hu; exact hb

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerLoopInvariant L4YAML.Proofs.ScannerContracts in
lemma atIndent_key {p s' : ScannerState} (hnf : p.inFlow = false) (hfl : p.currentIndent ≤ (p.col : Int))
    (h : scanKey p = .ok s') : AtIndent s' := by
  obtain ⟨h1, h2⟩ := pushMappingIndent_top hfl
  unfold scanKey at h
  simp only [hnf, bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals
    refine atIndent_emit (m := pushMappingIndent p p.col) (t := .key) ?_ ?_ rfl ?_ ?_
  all_goals first
    | (dsimp only; rw [advance_preserves_tokens]; done)
    | (dsimp only; rw [advance_indents, emit_indents]; done)
    | (rw [h1, h2]; exact Int.le_refl _)
    | (intro _; rw [h1, h2]; done)

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerLoopInvariant L4YAML.Proofs.ScannerContracts in
lemma atIndent_value {p s' : ScannerState} (hcf : L4YAML.Proofs.ColFloor.ColFloor p)
    (hfl : p.currentIndent ≤ (p.col : Int)) (h : scanValue p = .ok s') : AtIndent s' := by
  obtain ⟨hkl, hkc, -, -, hkf, hksk⟩ := L4YAML.Proofs.ColFloor.scanValueClearKey_fields p
  obtain ⟨-, hpc, -, -, -⟩ := L4YAML.Proofs.ColFloor.scanValuePrepare_fields (scanValueClearKey p)
  have hkind := (L4YAML.Proofs.PendingKeySound.scanValueClearKey_core p).1
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  obtain ⟨u, hval⟩ : ∃ u, scanValueValidate (scanValueClearKey p) = .ok u := by
    cases hx : scanValueValidate (scanValueClearKey p) with
    | error e => rw [hx] at h; simp at h
    | ok u => exact ⟨u, rfl⟩
  have hkey : (scanValueClearKey p).inFlow = false → (scanValueClearKey p).simpleKey.possible = true →
      ((scanValueClearKey p).simpleKey.pos.col : Int) ≤ (scanValueClearKey p).col := by
    intro hnf' hp
    have hline := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hval hnf' hp
    rcases hksk with heq | hcl
    · rw [heq] at hp hline ⊢
      rw [hkl] at hline
      have hb := hcf.key hp
      unfold L4YAML.Proofs.ColFloor.Behind at hb
      rw [hkc]; omega
    · rw [hcl] at hp; cases hp
  have hpfl := L4YAML.Proofs.ColFloor.scanValuePrepare_floor hkey
    (by rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq hkind, hkc]; exact hfl)
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals
    refine atIndent_emit (m := scanValuePrepare (scanValueClearKey p)) (t := .value) ?_ ?_ rfl ?_ (fun hne => absurd rfl hne)
  all_goals first
    | (dsimp only; rw [advance_preserves_tokens]; done)
    | (dsimp only; rw [advance_indents, emit_indents]; done)
    | (rw [hpc]; exact hpfl)

open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.StreamAccum in
/-- **One step**: a last block indicator outside flow stands against the top indentation level. -/
lemma atIndent_step {s s' : ScannerState} (hS : ScanBundle s) (hD : Dir s) (h : scanNextToken s = .ok (some s')) :
    AtIndent s' := by
  obtain ⟨p, c, hpre, hk⟩ := step_kind h
  have hcf := L4YAML.Proofs.ColFloor.preprocess_colfloor hpre hS.cf hS.base
  have hfloor : p.inFlow = false → p.currentIndent ≤ (p.col : Int) :=
    L4YAML.Proofs.ColFloor.preprocessFloor hS.cf hS.base p c hpre
  rcases hk with ⟨-, -, -, hd⟩ | (⟨hat, rfl⟩ | ⟨hat, he⟩) | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
  · exact .of_quiet (quiet_directive hD hpre hd).1
  · exact .of_vals (scanDocumentStart_fields p).1 rfl
  · exact .of_vals (scanDocumentEnd_fields p s' he).1 rfl
  · rcases flow_elim hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
    · exact .of_vals (scanFlowSequenceStart_vals _) rfl
    · exact .of_vals (scanFlowSequenceEnd_vals _) rfl
    · exact .of_vals (scanFlowMappingStart_vals _) rfl
    · exact .of_vals (scanFlowMappingEnd_vals _) rfl
    · exact .of_vals (L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ hx) rfl
  · obtain ⟨a, b, he⟩ : ∃ a b, adOf p = { p with allowDirectives := a, documentEverStarted := b } := by
      unfold adOf; split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    replace hb : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s') := hb
    rw [he] at hb
    by_cases hfl : p.flowLevel = 0
    · have hnf : p.inFlow = false := by simp [ScannerState.inFlow, hfl]
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
      · exact atIndent_blockEntry (p := { p with allowDirectives := a, documentEverStarted := b }) hnf (hfloor hnf) hx
      · exact atIndent_key (p := { p with allowDirectives := a, documentEverStarted := b }) hnf (hfloor hnf) hx
      · exact atIndent_value (p := { p with allowDirectives := a, documentEverStarted := b })
          ⟨hcf.floor, hcf.key, hcf.stack⟩ (hfloor hnf) hx
    · refine .of_flow fun h0 => hfl ?_
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
      · exact (L4YAML.Proofs.ScannerCorrectness.scanBlockEntry_preserves_flowLevel _ _ hx).symm.trans h0
      · exact (L4YAML.Proofs.ScannerCorrectness.scanKey_preserves_flowLevel _ _ hx).symm.trans h0
      · exact (L4YAML.Proofs.ScannerCorrectness.scanValue_preserves_flowLevel _ _ hx).symm.trans h0
  · refine .of_quiet ?_
    by_cases ha : c = '&'
    · subst ha; obtain ⟨n, hn⟩ := dispatchContent_anchor_tokens hc
      exact quiet_of_push hn rfl
    by_cases hb : c = '!'
    · subst hb; obtain ⟨a, b, hn⟩ := dispatchContent_tag_tokens hc
      exact quiet_of_push hn rfl
    obtain ⟨t, ht, hn⟩ := dispatchContent_tokens_push hc ha hb
    exact quiet_of_push hn (by cases t <;> simp_all [YamlToken.isNodeBody, indicator])

/-- **(a) A last block indicator against the top indentation level, at every state of a scan.** -/
lemma atIndent_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : AtIndent s := by
  cases path with
  | seed => exact .of_quiet (seed_quiet i).1
  | step q h => exact atIndent_step (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q) (behind_of_prefix q).2 h

/-! ### (b) The levels across a step -/

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The top entry's levels, with their width. -/
lemma levelsOf_pop_width {s t : ScannerState} (hsz : 1 < s.indents.size) (ht : t.indents = s.indents.pop)
    (hw : ∀ k, sameIndentSequenceOpen t.tokens k = sameIndentSequenceOpen s.tokens k) :
    ∃ ks₁, levelsOf s = ks₁ ++ levelsOf t ∧ ∀ l ∈ ks₁, (l.width : Int) = s.currentIndent.toNat := by
  have hsz' : 1 < s.indents.toList.length := by simpa using hsz
  have hf : frameOf t.tokens = frameOf s.tokens := by funext e; unfold frameOf; rw [hw]
  have hci : ∀ e, s.indents.toList.getLast? = some e → s.currentIndent = e.column := fun e he => by
    unfold ScannerState.currentIndent; rw [← Array.getLast?_toList, he]
  unfold levelsOf
  rw [ht, Array.toList_pop, hf]
  generalize s.indents.toList = l at hsz' hci
  match l, hsz' with
  | a :: l', hsz' =>
    have hne : l' ≠ [] := by rintro rfl; simp at hsz'
    rw [List.dropLast_cons_of_ne_nil hne]
    refine ⟨frameOf s.tokens (l'.getLast hne), ?_, fun x hx => ?_⟩
    · have h1 : (a :: l').drop 1 = l'.dropLast ++ [l'.getLast hne] := by simp [List.dropLast_concat_getLast]
      rw [h1]; simp
    · rw [hci (l'.getLast hne) (by cases l' with | nil => exact absurd rfl hne | cons b m => simp [List.getLast?_eq_some_getLast])]
      rcases frameOf_cases s.tokens (l'.getLast hne) with h | h <;> rw [h] at hx <;> simp at hx <;>
        rcases hx with rfl | rfl <;> rfl

/-- An unwind to column `k` pops the levels wider than `k`, and the scanner's walk reads the same. -/
lemma levelsOf_unwindLoop_cut (k : Nat) : ∀ (fuel : Nat) (s : ScannerState),
    (∃ ks₁, levelsOf s = ks₁ ++ levelsOf (unwindIndentsLoop s k fuel) ∧ ∀ l ∈ ks₁, k < l.width) ∧
      ∀ j, sameIndentSequenceOpen (unwindIndentsLoop s k fuel).tokens j = sameIndentSequenceOpen s.tokens j := by
  intro fuel
  induction fuel with
  | zero => intro s; exact ⟨⟨[], by simp [unwindIndentsLoop], nofun⟩, fun _ => by simp [unwindIndentsLoop]⟩
  | succ fuel ih =>
    intro s
    unfold unwindIndentsLoop
    split
    · rename_i hguard
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      have step : ∀ t : ScannerState, t.indents = s.indents.pop →
          (∀ j, sameIndentSequenceOpen t.tokens j = sameIndentSequenceOpen s.tokens j) →
          (∃ ks₁, levelsOf s = ks₁ ++ levelsOf (unwindIndentsLoop t k fuel) ∧ ∀ l ∈ ks₁, k < l.width) ∧
            ∀ j, sameIndentSequenceOpen (unwindIndentsLoop t k fuel).tokens j =
              sameIndentSequenceOpen s.tokens j := fun t ht hw => by
        obtain ⟨e, he, hwd⟩ := levelsOf_pop_width hguard.2 ht hw
        obtain ⟨⟨ks₁, h, hk⟩, hw'⟩ := ih t
        refine ⟨⟨e ++ ks₁, he.trans (by rw [List.append_assoc, ← h]), fun l hl => ?_⟩, fun j => (hw' j).trans (hw j)⟩
        rcases List.mem_append.1 hl with hl | hl
        · have := hwd l hl; omega
        · exact hk l hl
      exact step _ (by
        show (s.emit .blockEnd).indents.pop = _
        rw [L4YAML.Proofs.PreprocessIndentStable.emit_indents]) (fun j => by
        show sameIndentSequenceOpen (s.emit .blockEnd).tokens j = _
        simp only [ScannerState.emit]
        rw [walk_push]; simp)
    · exact ⟨⟨[], by simp, nofun⟩, fun _ => rfl⟩

lemma cutLevels_append {k : Nat} {a b : List FrameLevel} (ha : ∀ l ∈ a, k < l.width) (hb : ∀ l ∈ b, l.width ≤ k) :
    cutLevels k (a ++ b) = b := by
  unfold cutLevels
  induction a with
  | nil =>
    cases b with
    | nil => rfl
    | cons x b => simp [Nat.not_lt.2 (hb x (by simp))]
  | cons x a ih =>
    simp only [List.cons_append, List.dropWhile_cons, ha x (by simp), decide_true, ↓reduceIte]
    exact ih fun l hl => ha l (by simp [hl])

/-- **(b) The levels across preprocessing**, from the floor and the indentation stack's shape. -/
lemma levelsPre_step {s p : ScannerState} {c : Char} (hS : ScanBundle s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) : LevelsPre s p := by
  unfold LevelsPre
  have hwalk : ∀ k, sameIndentSequenceOpen p.tokens k = sameIndentSequenceOpen s.tokens k := fun k =>
    L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hpre
  split
  · rename_i hfl
    have hnf : p.inFlow = false := by
      simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre, hfl]
    have hle : ∀ l ∈ levelsOf p, l.width ≤ p.col := fun l hl => by
      have h1 := levelsOf_width_le (L4YAML.Proofs.IndentStackBase.preprocess_base hpre hS.base)
        (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hS.mono) hl
      have h2 := L4YAML.Proofs.ColFloor.preprocessFloor hS.cf hS.base p c hpre hnf
      omega
    obtain ⟨u, w, hsk, hsave, hcases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
    have hwi : w.indents = s.indents := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s w hsk
    have hwt : w.tokens = s.tokens := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens _ _ hsk
    have h2 : levelsOf s = levelsOf w := (levelsOf_congr hwi fun k => by rw [hwt]).symm
    have hpu : p.indents = u.indents := by
      rw [hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,
        L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents]
    have hpc : p.col = u.col := by
      rw [hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,
        L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col]
    obtain ⟨⟨ks₁, hks, hgt⟩, hwu⟩ : (∃ ks₁, levelsOf w = ks₁ ++ levelsOf u ∧ ∀ l ∈ ks₁, p.col < l.width) ∧
        ∀ k, sameIndentSequenceOpen u.tokens k = sameIndentSequenceOpen w.tokens k := by
      rcases hcases with rfl | rfl
      · exact ⟨⟨[], rfl, nofun⟩, fun _ => rfl⟩
      · have hc : p.col = w.col := hpc.trans (L4YAML.Proofs.ColFloor.unwindIndents_col w _)
        rw [hc]; exact levelsOf_unwindLoop_cut w.col _ w
    have h1 : levelsOf p = levelsOf u := levelsOf_congr hpu fun k => by rw [hwalk k, hwu k, hwt]
    rw [h2, hks, ← h1]
    exact (cutLevels_append hgt hle).symm
  · rename_i hfl
    exact levelsOf_congr (L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow
      (by simp [ScannerState.inFlow]; omega) hpre) hwalk

/-- **(b) The levels across a content step**: cut to the levels no wider than the token's column outside
flow, kept inside. -/
lemma levels_content_of_prefix {i : String} {s p s' : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : scanNextToken_dispatchContent (adOf p) c = .ok s') :
    levelsOf s' = if s.flowLevel = 0 then cutLevels p.col (levelsOf s) else levelsOf s :=
  (levelsOf_dispatchContent hc).trans
    ((levelsOf_congr (by unfold adOf; split <;> rfl) fun _ => by unfold adOf; split <;> rfl).trans
      (levelsPre_step (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path) hpre))

/-! ### (c) The key saved in front of an alias -/

open L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.StreamAccum L4YAML.Proofs.CloseStaleExplicitKey in
/-- **(c)** Outside flow, where a simple key is allowed behind preprocessing, the state behind an alias
holds a key saved at the alias's column, on its line.  A bare step: no premise on the scan. -/
lemma keySaved_alias {s p s' : ScannerState} (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hfl : p.flowLevel = 0) (ha : p.simpleKeyAllowed = true)
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : KeySaved p s' := by
  have hnf : p.inFlow = false := by simp [ScannerState.inFlow, hfl]
  obtain ⟨u, w, -, hsave, -⟩ := preprocess_save_elim hpre
  have hfu : u.inFlow = false := by
    rw [← saveSimpleKey_inFlow u, ← closeStaleExplicitKey_inFlow, ← hsave]; exact hnf
  have hau : u.simpleKeyAllowed = true := by
    cases h_s : u.simpleKeyAllowed with
    | true => rfl
    | false =>
      rw [hsave, closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_id_of_not_allowed h_s, h_s] at ha
      exact absurd ha (by simp)
  have hkey : p.simpleKey.possible = true ∧ p.simpleKey.pos = p.currentPos := by
    rw [hsave, closeStaleExplicitKey_simpleKey, closeStaleExplicitKey_currentPos]
    unfold saveSimpleKey
    rw [ite_eq_right (by simp [hfu]), ite_eq_left hau]
    exact ⟨rfl, rfl⟩
  have hpk : (adOf p).peek? = some '*' :=
    (adOf_fields p).2.1.trans (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '*' hpre)
  have hk := dispatchContent_alias_simpleKey hc
  have hl := (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_alias_line_nic hpk hc).1
  have he : (adOf p).simpleKey = p.simpleKey ∧ (adOf p).line = p.line := by unfold adOf; split <;> exact ⟨rfl, rfl⟩
  refine ⟨by rw [hk.1, he.1]; exact hkey.1, ?_, ?_⟩
  · rw [hk.1, he.1, hkey.2, hl, he.2]; rfl
  · rw [hk.1, he.1, hkey.2]; rfl
end L4YAML.Proofs.StepFacts
end Blanket
