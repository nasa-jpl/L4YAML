/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Scanner.PropsAdjacent

@[expose] public section Blanket

/-!
# The defined anchors are the replay of the tokens (item 892)

`ScannerState.definedAnchors` is written at three sites: the `&` arm of
`scanNextToken_dispatchContent` pushes the anchor's name, and `scanDocumentStart` /
`scanDocumentEnd` reset it to `#[]`.  The `*` arm only reads it.  So at every state of a scan the
field is the fold of `anchorStep` over the tokens emitted so far: an `.anchor name` appends
`name`, a `.documentStart` or a `.documentEnd` empties the list, every other token leaves it.

The bare step is false at a hand-built state: `scanValuePrepare` writes `.blockMappingStart` and
`.key` over the saved key's two token slots, and a state whose saved key points at an `.anchor`
loses that anchor from the replay while the field keeps its name.  The step is therefore stated
under `AllKeysPlaceholderInv`, which reads the scanner state's fields only (the saved keys and
the token array) and holds at every state of a scan (`bundle_of_prefix`).  No index over the
scan's history is introduced.
-/

namespace L4YAML.Proofs.AnchorReplay

open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)

/-! ### The replay -/

/-- One token's action on the anchors defined in the current document. -/
def anchorStep (st : List String) : YamlToken → List String
  | .anchor name => st ++ [name]
  | .documentStart | .documentEnd => []
  | _ => st

/-- The anchors the tokens define, in order, since the last document marker. -/
def anchorReplay (ts : Array (Positioned YamlToken)) : List String :=
  ts.foldl (fun st t => anchorStep st t.val) []

/-- The scanner's defined anchors are the replay of its tokens. -/
def AnchorReplay (s : ScannerState) : Prop :=
  s.definedAnchors.toList = anchorReplay s.tokens

instance (s : ScannerState) : Decidable (AnchorReplay s) := by
  unfold AnchorReplay; infer_instance

/-! ### The frame: every scanner function but three leaves the field alone -/

set_option linter.unusedSimpArgs false

@[local grind =] lemma advance_da (s : ScannerState) :
    s.advance.definedAnchors = s.definedAnchors :=
  by unfold ScannerState.advance; grind
@[local grind =] lemma emit_da (s : ScannerState) (tok : YamlToken) :
    (s.emit tok).definedAnchors = s.definedAnchors :=
  rfl
@[local grind =] lemma skipSpacesLoop_da (s : ScannerState) (fuel : Nat) :
    (skipSpacesLoop s fuel).definedAnchors = s.definedAnchors :=
  by fun_induction skipSpacesLoop <;> grind
@[local grind =] lemma skipWhitespaceLoop_da (s : ScannerState) (fuel : Nat) :
    (skipWhitespaceLoop s fuel).definedAnchors = s.definedAnchors :=
  by fun_induction skipWhitespaceLoop <;> grind
@[local grind =] lemma skipToEndOfLineLoop_da (s : ScannerState) (fuel : Nat) :
    (skipToEndOfLineLoop s fuel).definedAnchors = s.definedAnchors :=
  by fun_induction skipToEndOfLineLoop <;> grind
@[local grind =] lemma skipSpaces_da (s : ScannerState) :
    (skipSpaces s).definedAnchors = s.definedAnchors :=
  by unfold skipSpaces; grind
@[local grind =] lemma skipWhitespace_da (s : ScannerState) :
    (skipWhitespace s).definedAnchors = s.definedAnchors :=
  by unfold skipWhitespace; grind
@[local grind =] lemma skipToEndOfLine_da (s : ScannerState) :
    (skipToEndOfLine s).definedAnchors = s.definedAnchors :=
  by unfold skipToEndOfLine; grind
@[local grind =] lemma collectCommentTextLoop_da (s : ScannerState) (text : String) (fuel : Nat) :
    (collectCommentTextLoop s text fuel).2.definedAnchors = s.definedAnchors :=
  by fun_induction collectCommentTextLoop <;> grind
@[local grind →] lemma skipToContentWs_da (s : ScannerState) (s' : ScannerState) (h : skipToContentWs s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold skipToContentWs at h; grind
@[local grind =] lemma skipToContentComment_da (s : ScannerState) :
    (skipToContentComment s).definedAnchors = s.definedAnchors :=
  by unfold skipToContentComment; grind
@[local grind =] lemma consumeNewline_da (s : ScannerState) :
    (consumeNewline s).definedAnchors = s.definedAnchors :=
  by unfold consumeNewline; grind
@[local grind →] lemma skipToContentLoop_da (s s' : ScannerState) (fuel : Nat) (h : skipToContentLoop s fuel = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by fun_induction skipToContentLoop <;> grind
@[local grind →] lemma skipToContent_da (s s' : ScannerState) (h : skipToContent s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold skipToContent at h; grind
@[local grind =] lemma unwindIndentsLoop_da (s : ScannerState) (col : Int) (fuel : Nat) :
    (unwindIndentsLoop s col fuel).definedAnchors = s.definedAnchors :=
  by fun_induction unwindIndentsLoop <;> grind
@[local grind =] lemma unwindIndents_da (s : ScannerState) (col : Int) :
    (unwindIndents s col).definedAnchors = s.definedAnchors :=
  by unfold unwindIndents; grind
@[local grind =] lemma saveSimpleKey_da (st : ScannerState) :
    (saveSimpleKey st).definedAnchors = st.definedAnchors :=
  by unfold saveSimpleKey; grind
@[local grind =] lemma collectHexDigitsLoop_da (s : ScannerState) (hex : String) (n : Nat) :
    (collectHexDigitsLoop s hex n).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectHexDigitsLoop <;> grind
@[local grind →] lemma parseHexEscape_da (s : ScannerState) (n : Nat) (ch : Char) (s' : ScannerState) (h : parseHexEscape s n = .ok (ch, s')) :
    s'.definedAnchors = s.definedAnchors :=
  by unfold parseHexEscape at h; grind
@[local grind →] lemma processEscape_da (s : ScannerState) (ch : Char) (s' : ScannerState) (h : processEscape s = .ok (ch, s')) :
    s'.definedAnchors = s.definedAnchors :=
  by unfold processEscape at h; grind
@[local grind =] lemma skipBlankLinesLoop_da (s : ScannerState) (cnt fuel inputEnd : Nat) :
    (skipBlankLinesLoop s cnt fuel inputEnd).snd.definedAnchors = s.definedAnchors :=
  by fun_induction skipBlankLinesLoop <;> grind
@[local grind =] lemma foldQuotedNewlinesLoop_da (s : ScannerState) (emptyCount fuel : Nat) :
    (foldQuotedNewlinesLoop s emptyCount fuel).fst.definedAnchors = s.definedAnchors :=
  by fun_induction foldQuotedNewlinesLoop <;> grind
@[local grind →] lemma foldQuotedNewlines_da (s : ScannerState) (r : String × ScannerState) (h : foldQuotedNewlines s = .ok r) :
    r.2.definedAnchors = s.definedAnchors :=
  by unfold foldQuotedNewlines at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma handleBlockLineBreak_da (s : ScannerState) (c : String) (n e : Nat) (r : String × ScannerState) (h : collectPlainScalar_handleBlockLineBreak s c n e = some r) :
    r.2.definedAnchors = s.definedAnchors :=
  by unfold collectPlainScalar_handleBlockLineBreak at h; (repeat' (split at h)) <;> grind
@[local grind →] lemma collectPlainScalarLoop_da (s : ScannerState) (content lastLine : String) (fuel : Nat) (inFlow : Bool) (contentIndent inputEnd : Nat) :
    ∀ result, collectPlainScalarLoop s content lastLine fuel inFlow contentIndent inputEnd = .ok result → result.state.definedAnchors = s.definedAnchors :=
  by fun_induction collectPlainScalarLoop <;> intro r h <;> (try simp only [bind, Except.bind, pure, Except.pure] at h) <;> (repeat' (split at h)) <;> grind [→ L4YAML.Proofs.ScannerCorrectness.ScanHelpers.collectPlainScalar_terminates?_state]
@[local grind →] lemma collectDoubleQuotedLoop_da (s : ScannerState) (content : String) (fuel : Nat) (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd p : Nat) :
    ∀ result, collectDoubleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd p = .ok result → result.snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectDoubleQuotedLoop <;> intro r h <;> (try simp only [bind, Except.bind, pure, Except.pure] at h) <;> (repeat' (split at h)) <;> (first | grind | (simp_all [throw, throwThe, MonadExceptOf.throw]; done) | (simp [throw, throwThe, MonadExceptOf.throw] at *; grind) | (rename_i ih _ v _ _ _ _; have := ih v.1 v.2 r; simp_all; grind))
@[local grind →] lemma collectSingleQuotedLoop_da (s : ScannerState) (content : String) (fuel : Nat) (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat) :
    ∀ result, collectSingleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd = .ok result → result.snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectSingleQuotedLoop <;> intro r h <;> (try simp only [bind, Except.bind, pure, Except.pure] at h) <;> (repeat' (split at h)) <;> grind
@[local grind =] lemma collectAnchorNameLoop_da (s : ScannerState) (acc : String) (fuel : Nat) :
    (collectAnchorNameLoop s acc fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectAnchorNameLoop <;> grind
@[local grind =] lemma collectDirectiveNameLoop_da (s : ScannerState) (name : String) (fuel : Nat) :
    (collectDirectiveNameLoop s name fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectDirectiveNameLoop <;> grind
@[local grind =] lemma collectVersionMajorLoop_da (s : ScannerState) (major : String) (fuel : Nat) :
    (collectVersionMajorLoop s major fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectVersionMajorLoop <;> grind
@[local grind =] lemma collectVersionMinorLoop_da (s : ScannerState) (minor : String) (fuel : Nat) :
    (collectVersionMinorLoop s minor fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectVersionMinorLoop <;> grind
@[local grind =] lemma collectTagHandleDirectiveLoop_da (s : ScannerState) (handle : String) (fuel : Nat) :
    (collectTagHandleDirectiveLoop s handle fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectTagHandleDirectiveLoop <;> grind
@[local grind =] lemma collectTagPrefixLoop_da (s : ScannerState) (pfx : String) (fuel : Nat) :
    (collectTagPrefixLoop s pfx fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectTagPrefixLoop <;> grind
@[local grind =] lemma collectVerbatimTagLoop_da (s : ScannerState) (uri : String) (fuel : Nat) :
    (collectVerbatimTagLoop s uri fuel).snd.snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectVerbatimTagLoop <;> grind
@[local grind =] lemma collectTagSuffixLoop_da (s : ScannerState) (suffix : String) (fuel : Nat) :
    (collectTagSuffixLoop s suffix fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectTagSuffixLoop <;> grind
@[local grind =] lemma collectTagHandleLoop_da (s : ScannerState) (chars : String) (fuel : Nat) :
    (collectTagHandleLoop s chars fuel).snd.snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectTagHandleLoop <;> grind
@[local grind =] lemma parseBlockHeaderLoop_da (s : ScannerState) (chomp : ChompStyle) (offset : Option Nat) (fuel : Nat) :
    (parseBlockHeaderLoop s chomp offset fuel).snd.snd.definedAnchors = s.definedAnchors :=
  by fun_induction parseBlockHeaderLoop <;> grind
@[local grind =] lemma consumeExactSpaces_da (s : ScannerState) (count : Nat) :
    (consumeExactSpaces s count).snd.definedAnchors = s.definedAnchors :=
  by fun_induction consumeExactSpaces <;> grind
@[local grind =] lemma collectLineContentLoop_da (s : ScannerState) (content : String) (fuel : Nat) :
    (collectLineContentLoop s content fuel).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectLineContentLoop <;> grind
@[local grind =] lemma collectBlockScalarLoop_da (s : ScannerState) (rawContent : String) (fuel : Nat) (contentIndent : Nat) (inputEnd : Nat) :
    (collectBlockScalarLoop s rawContent fuel contentIndent inputEnd).snd.definedAnchors = s.definedAnchors :=
  by fun_induction collectBlockScalarLoop <;> grind
attribute [local grind =] closeStaleExplicitKey_definedAnchors
@[local grind →] lemma preprocess_da (s : ScannerState) (s1 : ScannerState) (c : Char) (h : scanNextToken_preprocess s = .ok (some (s1, c))) :
    s1.definedAnchors = s.definedAnchors :=
  by unfold scanNextToken_preprocess at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind =] lemma emitAt_da (s : ScannerState) (pos : YamlPos) (tok : YamlToken) :
    (s.emitAt pos tok).definedAnchors = s.definedAnchors :=
  rfl
@[local grind =] lemma pushSequenceIndent_da (s : ScannerState) (col : Int) :
    (pushSequenceIndent s col).definedAnchors = s.definedAnchors :=
  by unfold pushSequenceIndent; grind
@[local grind =] lemma pushMappingIndent_da (s : ScannerState) (col : Int) :
    (pushMappingIndent s col).definedAnchors = s.definedAnchors :=
  by unfold pushMappingIndent; grind
@[local grind →] lemma scanKey_da (s : ScannerState) (s' : ScannerState) (h : scanKey s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanKey at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind =] lemma scanValuePrepare_da (s : ScannerState) :
    (scanValuePrepare s).definedAnchors = s.definedAnchors :=
  by unfold scanValuePrepare; grind
@[local grind =] lemma scanValueClearKey_da (s : ScannerState) :
    (scanValueClearKey s).definedAnchors = s.definedAnchors :=
  by unfold scanValueClearKey; grind
@[local grind →] lemma scanValue_da (s : ScannerState) (s' : ScannerState) (h : scanValue s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanValue at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind =] lemma scanBlockScalarSkipComment_da (s : ScannerState) :
    (scanBlockScalarSkipComment s).definedAnchors = s.definedAnchors :=
  by unfold scanBlockScalarSkipComment; grind
@[local grind →] lemma scanBlockScalarConsumeNewline_da (s s' : ScannerState) (h : scanBlockScalarConsumeNewline s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanBlockScalarConsumeNewline at h; grind
@[local grind →] lemma scanBlockScalarBody_da (s_orig s_nl : ScannerState) (chomp : ChompStyle) (expl : Option Nat) (isLit : Bool) (startPos : YamlPos) (s' : ScannerState) (h_sk : s_nl.definedAnchors = s_orig.definedAnchors) (h : scanBlockScalarBody s_orig s_nl chomp expl isLit startPos = .ok s') :
    s'.definedAnchors = s_orig.definedAnchors :=
  by unfold scanBlockScalarBody at h; grind
@[local grind →] lemma scanBlockScalar_da (s : ScannerState) (s' : ScannerState) (h : scanBlockScalar s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanBlockScalar at h; grind
@[local grind →] lemma scanYamlDirective_da (s a s' : ScannerState) (p : YamlPos) (h : scanYamlDirective s a p = .ok s') :
    s'.definedAnchors = a.definedAnchors :=
  by unfold scanYamlDirective at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanTagDirective_da (s a s' : ScannerState) (p : YamlPos) (h : scanTagDirective s a p = .ok s') :
    s'.definedAnchors = a.definedAnchors :=
  by unfold scanTagDirective at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanDirective_da (s : ScannerState) (s' : ScannerState) (h : scanDirective s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanDirective at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanFlowEntry_da (s : ScannerState) (s' : ScannerState) (h : scanFlowEntry s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanFlowEntry at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanBlockEntry_da (s : ScannerState) (s' : ScannerState) (h : scanBlockEntry s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanBlockEntry at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanAnchorOrAlias_da (s : ScannerState) (isAnchor : Bool) (s' : ScannerState) (hok : scanAnchorOrAlias s isAnchor = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanAnchorOrAlias at hok; grind
@[local grind →] lemma scanVerbatimTag_da (s : ScannerState) (startPos : YamlPos) (s' : ScannerState) (hok : scanVerbatimTag s startPos = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanVerbatimTag at hok; grind
@[local grind =] lemma scanSecondaryTag_da (s : ScannerState) (startPos : YamlPos) :
    (scanSecondaryTag s startPos).definedAnchors = s.definedAnchors :=
  by unfold scanSecondaryTag; grind
@[local grind =] lemma scanNamedTag_da (s : ScannerState) (startPos : YamlPos) (inputEnd : Nat) :
    (scanNamedTag s startPos inputEnd).definedAnchors = s.definedAnchors :=
  by unfold scanNamedTag; grind
@[local grind →] lemma scanTag_da (s : ScannerState) (s' : ScannerState) (hok : scanTag s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanTag at hok; (try simp only [bind, Except.bind, pure, Except.pure] at hok); (repeat' (split at hok)) <;> grind
@[local grind →] lemma scanPlainScalar_da (s : ScannerState) (s' : ScannerState) (h : scanPlainScalar s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanPlainScalar at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanDoubleQuoted_da (s : ScannerState) (s' : ScannerState) (h : scanDoubleQuoted s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanDoubleQuoted at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma scanSingleQuoted_da (s : ScannerState) (s' : ScannerState) (h : scanSingleQuoted s = .ok s') :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanSingleQuoted at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind
@[local grind →] lemma dispatchBlockIndicators_da (s : ScannerState) (c : Char) (s' : ScannerState) (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) :
    s'.definedAnchors = s.definedAnchors :=
  by unfold scanNextToken_dispatchBlockIndicators at h; (try simp only [bind, Except.bind, pure, Except.pure] at h); (repeat' (split at h)) <;> grind

lemma consumeBOM_da (s : ScannerState) : s.consumeBOM.definedAnchors = s.definedAnchors := by
  unfold ScannerState.consumeBOM; grind

/-! ### The replay's algebra -/

/-- A token the replay does not read. -/
def quiet : YamlToken → Bool
  | .anchor _ | .documentStart | .documentEnd => false
  | _ => true

/-- The replay over token values, from a given list. -/
def rp (L : List YamlToken) (st : List String) : List String := L.foldl anchorStep st

lemma anchorReplay_eq (ts : Array (Positioned YamlToken)) : anchorReplay ts = rp (toks ts) [] := by
  simp [anchorReplay, rp, toks, List.foldl_map, ← Array.foldl_toList]

lemma anchorStep_quiet {t : YamlToken} (h : quiet t = true) (st : List String) :
    anchorStep st t = st := by
  cases t <;> simp_all [quiet, anchorStep]

lemma rp_quiet {M : List YamlToken} (h : ∀ t ∈ M, quiet t = true) (st : List String) :
    rp M st = st := by
  induction M with
  | nil => rfl
  | cons a M ih =>
    simp only [rp, List.foldl_cons]
    rw [anchorStep_quiet (h a (by simp))]
    exact ih (fun t ht => h t (by simp [ht]))

/-- A quiet token written over a quiet slot leaves the replay alone. -/
lemma rp_set (L : List YamlToken) (i : Nat) (y : YamlToken) (hy : quiet y = true)
    (hx : ∀ x, L[i]? = some x → quiet x = true) (st : List String) :
    rp (L.set i y) st = rp L st := by
  induction L generalizing i st with
  | nil => rfl
  | cons a L ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, rp, List.foldl_cons]
      rw [anchorStep_quiet hy, anchorStep_quiet (hx a rfl)]
    | succ n =>
      simp only [List.set_cons_succ, rp, List.foldl_cons]
      exact ih n (fun x h => hx x (by simpa using h)) _

/-- The step's three shapes on the invariant: quiet tokens behind a replay-equal array. -/
lemma AnchorReplay.ext {a b : ScannerState} (h : AnchorReplay a) (L M : List YamlToken)
    (hv : vals b = L ++ M) (hL : rp L [] = rp (vals a) []) (hM : ∀ t ∈ M, quiet t = true)
    (hd : b.definedAnchors = a.definedAnchors) : AnchorReplay b := by
  unfold AnchorReplay at h ⊢
  rw [anchorReplay_eq] at h ⊢
  show _ = rp (vals b) []
  rw [hd, h, hv]
  unfold rp
  rw [List.foldl_append]
  exact ((rp_quiet hM _).trans hL).symm

/-- A document marker: the field and the replay are both empty, whatever came before. -/
lemma AnchorReplay.reset {b : ScannerState} (L : List YamlToken) (t : YamlToken)
    (hv : vals b = L ++ [t]) (ht : t = .documentStart ∨ t = .documentEnd)
    (hd : b.definedAnchors = #[]) : AnchorReplay b := by
  unfold AnchorReplay
  rw [anchorReplay_eq]
  show _ = rp (vals b) []
  rw [hd, hv]
  unfold rp
  rw [List.foldl_append]
  rcases ht with rfl | rfl <;> rfl

/-- One token pushed, the field moved by that token's step. -/
lemma AnchorReplay.push {a b : ScannerState} (h : AnchorReplay a) (t : YamlToken)
    (hv : vals b = vals a ++ [t])
    (hd : b.definedAnchors.toList = anchorStep a.definedAnchors.toList t) : AnchorReplay b := by
  unfold AnchorReplay at h ⊢
  rw [anchorReplay_eq] at h ⊢
  show _ = rp (vals b) []
  rw [hd, h, hv]
  unfold rp
  rw [List.foldl_append]
  rfl

/-! ### The scanner's arms -/

lemma scanDocumentEnd_da (s s' : ScannerState) (h : scanDocumentEnd s = .ok s') :
    s'.definedAnchors = #[] := by
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (split at h)
  all_goals grind

lemma pushSequenceIndent_quiet (s : ScannerState) (col : Int) :
    ∃ M, vals (pushSequenceIndent s col) = vals s ++ M ∧ ∀ t ∈ M, quiet t = true := by
  unfold pushSequenceIndent
  split
  · exact ⟨[.blockSequenceStart], by simp [vals, toks, ScannerState.emit], by simp [quiet]⟩
  · exact ⟨[], by simp, by simp⟩

lemma pushMappingIndent_quiet (s : ScannerState) (col : Int) :
    ∃ M, vals (pushMappingIndent s col) = vals s ++ M ∧ ∀ t ∈ M, quiet t = true := by
  unfold pushMappingIndent
  split
  · exact ⟨[.blockMappingStart], by simp [vals, toks, ScannerState.emit], by simp [quiet]⟩
  · exact ⟨[], by simp, by simp⟩

open L4YAML.Proofs.ScannerPlainScalarValid in
/-- **The one place that writes over tokens**: the saved key's two slots, which hold
placeholders.  False without `SimpleKeyPlaceholderInv`: a saved key pointing at an anchor. -/
lemma scanValuePrepare_rp (s : ScannerState) (hI : SimpleKeyPlaceholderInv s) :
    ∃ L M, vals (scanValuePrepare s) = L ++ M ∧ rp L [] = rp (vals s) [] ∧
      ∀ t ∈ M, quiet t = true := by
  have slot : ∀ k, (∀ h : k < s.tokens.size, (s.tokens[k]'h).val = .placeholder) →
      ∀ x, (vals s)[k]? = some x → quiet x = true := by
    intro k hk x hx
    simp only [vals, toks, List.getElem?_map, Array.getElem?_toList] at hx
    rcases hs : s.tokens[k]? with _ | q
    · simp [hs] at hx
    · obtain ⟨hlt, hq⟩ := Array.getElem?_eq_some_iff.mp hs
      rw [hs] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      rw [← hx, ← hq, hk hlt]; rfl
  have h1 : s.simpleKey.possible = true →
      rp ((vals s).set (s.simpleKey.tokenIndex + 1) .key) [] = rp (vals s) [] := fun hp =>
    rp_set _ _ _ rfl (slot _ (hI hp).2.2.2) _
  have h2 : s.simpleKey.possible = true →
      rp (((vals s).set s.simpleKey.tokenIndex .blockMappingStart).set
        (s.simpleKey.tokenIndex + 1) .key) [] = rp (vals s) [] := fun hp => by
    refine (rp_set _ _ _ rfl (fun x hx => ?_) _).trans (rp_set _ _ _ rfl (slot _ (hI hp).2.2.1) _)
    rw [List.getElem?_set_ne (by omega)] at hx
    exact slot _ (hI hp).2.2.2 x hx
  unfold scanValuePrepare
  split
  · rename_i hp
    split
    · split
      · exact ⟨_, [], by
          show toks ((s.tokens.setIfInBounds _ _).setIfInBounds _ _) = _ ++ []
          rw [toks_setIfInBounds, toks_setIfInBounds, List.append_nil]; rfl, h2 hp, by simp⟩
      · exact ⟨_, [], by
          show toks (s.tokens.setIfInBounds _ _) = _ ++ []
          rw [toks_setIfInBounds, List.append_nil]; rfl, h1 hp, by simp⟩
    · exact ⟨_, [], by
        show toks (s.tokens.setIfInBounds _ _) = _ ++ []
        rw [toks_setIfInBounds, List.append_nil]; rfl, h1 hp, by simp⟩
  · split
    · exact ⟨vals s, [], by simp [vals], rfl, by simp⟩
    · split
      · obtain ⟨M, hv, hM⟩ := pushMappingIndent_quiet s s.col
        exact ⟨vals s, M, hv, rfl, hM⟩
      · exact ⟨vals s, [], by simp, rfl, by simp⟩

open L4YAML.Proofs.ScannerPlainScalarValid in
/-- The three block indicators. -/
lemma dispatchBlock_ar (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s'))
    (hI : SimpleKeyPlaceholderInv s) (hR : AnchorReplay s) : AnchorReplay s' := by
  have hd := dispatchBlockIndicators_da s c s' h
  rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · have ht := scanBlockEntry_tokens s s' h
    obtain ⟨M, hv, hM⟩ : ∃ M, vals (if !s.inFlow then pushSequenceIndent s s.col else s) =
        vals s ++ M ∧ ∀ t ∈ M, quiet t = true := by
      split
      · exact pushSequenceIndent_quiet s _
      · exact ⟨[], by simp, by simp⟩
    refine hR.ext (vals s) (M ++ [.blockEntry]) ?_ rfl ?_ hd
    · rw [← List.append_assoc, ← hv, ← vals_emit]; simp [vals, ht]
    · intro t ht; rcases List.mem_append.mp ht with h | h
      · exact hM t h
      · simp at h; subst h; rfl
  · have ht := scanKey_tokens s s' h
    obtain ⟨M, hv, hM⟩ : ∃ M, vals (if !s.inFlow then pushMappingIndent s s.col else s) =
        vals s ++ M ∧ ∀ t ∈ M, quiet t = true := by
      split
      · exact pushMappingIndent_quiet s _
      · exact ⟨[], by simp, by simp⟩
    refine hR.ext (vals s) (M ++ [.key]) ?_ rfl ?_ hd
    · rw [← List.append_assoc, ← hv, ← vals_emit]; simp [vals, ht]
    · intro t ht; rcases List.mem_append.mp ht with h | h
      · exact hM t h
      · simp at h; subst h; rfl
  · have hc : vals (scanValueClearKey s) = vals s ∧ SimpleKeyPlaceholderInv (scanValueClearKey s) := by
      rcases L4YAML.Proofs.ScannerCorrectness.scanValueClearKey_identity_or_clear s with e | ⟨hk, ht⟩
      · rw [e]; exact ⟨rfl, hI⟩
      · exact ⟨by simp [vals, ht], fun hp => by simp [hk] at hp⟩
    obtain ⟨L, M, hv, hL, hM⟩ := scanValuePrepare_rp _ hc.2
    refine hR.ext L (M ++ [.value]) ?_ (by rw [hL, hc.1]) ?_ hd
    · rw [scanValue_vals s s' h, hv, List.append_assoc]
    · intro t ht; rcases List.mem_append.mp ht with h | h
      · exact hM t h
      · simp at h; subst h; rfl

lemma dispatchFlow_da (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) :
    s'.definedAnchors = s.definedAnchors := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       first
         | (unfold scanFlowSequenceStart; grind) | (unfold scanFlowSequenceEnd; grind)
         | (unfold scanFlowMappingStart; grind) | (unfold scanFlowMappingEnd; grind)
         | exact scanFlowEntry_da s _ ‹_›)

/-- The five flow indicators. -/
lemma dispatchFlow_ar (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (hR : AnchorReplay s) :
    AnchorReplay s' := by
  have hd := dispatchFlow_da s c s' h
  have key : ∀ t : YamlToken, vals s' = vals s ++ [t] → quiet t = true → AnchorReplay s' :=
    fun t hv hq => hR.ext (vals s) [t] hv rfl (by simpa using hq) hd
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       first
         | exact key _ (scanFlowSequenceStart_vals s) rfl
         | exact key _ (scanFlowSequenceEnd_vals s) rfl
         | exact key _ (scanFlowMappingStart_vals s) rfl
         | exact key _ (scanFlowMappingEnd_vals s) rfl
         | exact key _ (L4YAML.Proofs.BlockBalance.scanFlowEntry_vals s _ ‹_›) rfl)

/-- The `&` arm: the name the token carries is the name the field gains. -/
lemma dispatchContent_amp (s s' : ScannerState)
    (h : scanNextToken_dispatchContent s '&' = .ok s') :
    ∃ name, vals s' = vals s ++ [.anchor name] ∧
      s'.definedAnchors = s.definedAnchors.push name := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · simp at h
    generalize ha : scanAnchorOrAlias s true = r at h
    cases r with
    | error => simp at h
    | ok s₁ =>
      change Except.ok _ = Except.ok s' at h
      have e := Except.ok.inj h; subst e
      refine ⟨_, ?_, by rw [scanAnchorOrAlias_da s true s₁ ha]⟩
      unfold scanAnchorOrAlias at ha
      simp only at ha
      split at ha
      · exact absurd ha (by simp)
      · injection ha with he
        subst he
        show toks ((collectAnchorNameLoop s.advance "" _).2.emitAt s.currentPos _).tokens = _
        unfold ScannerState.emitAt
        simp [vals, toks, ScannerCorrectness.ScanHelpers.collectAnchorNameLoop_preserves_tokens,
          ScannerCorrectness.advance_preserves_tokens]
  · rename_i hne; exact absurd rfl hne

lemma dispatchContent_da (s : ScannerState) (c : Char) (s' : ScannerState) (hc : c ≠ '&')
    (h : scanNextToken_dispatchContent s c = .ok s') : s'.definedAnchors = s.definedAnchors := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals grind

/-- The content dispatch: one token, and the field moves by that token's step. -/
lemma dispatchContent_ar (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') (hR : AnchorReplay s) : AnchorReplay s' := by
  by_cases ha : c = '&'
  · subst ha
    obtain ⟨name, hv, hd⟩ := dispatchContent_amp s s' h
    exact hR.push _ hv (by rw [hd]; simp [anchorStep])
  have hd := dispatchContent_da s c s' ha h
  by_cases hb : c = '!'
  · subst hb
    obtain ⟨hdl, sfx, ht⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens h
    exact hR.push (.tag hdl sfx) (by simp [vals, toks, ht]) (by rw [hd]; rfl)
  · obtain ⟨t, hb, ht⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push h ha hb
    exact hR.push t (by simp [vals, toks, ht])
      (by rw [hd]; cases t <;> simp_all [YamlToken.isNodeBody, anchorStep])

/-! ### One scanner step, the seed, the scan prefix -/

open L4YAML.Proofs.ScannerPlainScalarValid L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- **One scanner step keeps the replay**, at a state whose saved keys point at placeholders.
The premise reads `simpleKey`, `simpleKeyStack` and `tokens` only. -/
lemma anchorReplay_step {s s' : ScannerState} (hK : AllKeysPlaceholderInv s)
    (hR : AnchorReplay s) (h : scanNextToken s = .ok (some s')) : AnchorReplay s' := by
  obtain ⟨p, c, hpre, hk⟩ := step_kind h
  have hKp := (preprocess_preserves_AllKeysPlaceholderInv s p c hpre hK).1
  have hRp : AnchorReplay p := by
    obtain ⟨E, P, hv, hE, hP⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt hpre
    refine hR.ext (vals s) (E ++ P) (by rw [hv, List.append_assoc]) rfl (fun t ht => ?_)
      (preprocess_da s p c hpre)
    rcases List.mem_append.mp ht with h | h
    · rw [hE t h]; rfl
    · rcases hP with rfl | rfl <;> simp at h
      rcases h with rfl | rfl <;> rfl
  have hRa : AnchorReplay (adOf p) := by unfold adOf; split <;> exact hRp
  have hKa : SimpleKeyPlaceholderInv (adOf p) := by unfold adOf; split <;> exact hKp
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
  · rcases (scanDirective_fields p s' hd).1 with hv | ⟨d, hv, hdir⟩
    · exact hRp.ext (vals p) [] (by simpa using hv) rfl (by simp) (scanDirective_da p s' hd)
    · exact hRp.ext (vals p) [d] hv rfl (by cases d <;> simp_all [isDirTok, quiet])
        (scanDirective_da p s' hd)
  · obtain ⟨M, hu, -⟩ := unwindIndents_vals p (-1)
    rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · exact .reset _ _ (scanDocumentStart_fields p).1 (.inl rfl) rfl
    · exact .reset _ _ (scanDocumentEnd_fields p s' hm).1 (.inr rfl) (scanDocumentEnd_da p s' hm)
  · exact dispatchFlow_ar _ c s' hf hRa
  · exact dispatchBlock_ar _ c s' hb hKa hRa
  · exact dispatchContent_ar _ c s' hc hRa

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- The seed: one `.streamStart`, no anchor. -/
lemma anchorReplay_scanSeed (input : String) : AnchorReplay (scanSeed input) := by
  have h0 : AnchorReplay ((ScannerState.mk' input).emit .streamStart) := by
    simp [AnchorReplay, anchorReplay, anchorStep, ScannerState.emit, ScannerState.mk']
  unfold scanSeed
  split
  · exact h0.ext _ [] (by simp [vals, L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]) rfl (by simp)
      (consumeBOM_da _)
  · exact h0

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- **At every state of a scan the defined anchors are the replay of the tokens emitted so far**:
the names of the `.anchor` tokens since the last `.documentStart` or `.documentEnd`, in order. -/
lemma anchorReplay_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    AnchorReplay s := by
  induction path with
  | seed => exact anchorReplay_scanSeed input
  | step hp h ih => exact anchorReplay_step (bundle_of_prefix hp).akpi ih h

/-! ### The link to the trace

`tokenEvents` maps an `.anchor name` to `.defineAnchor name`, a `.documentStart` to
`.beginDocument` (followed by the pending `%TAG` declarations) and a `.documentEnd` to
`.endDocument`; no other token yields one of those three events.  So the replay of the tokens is
the replay of the trace, and the scanner's field is the set of anchors the trace has defined in
its current document: the names `WellFormedFrom` holds in `Env.anchors` when it reaches an alias
there. -/

open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TokenEvents

/-- One event's action on the anchors defined in the current document. -/
def eventStep (st : List String) : Event → List String
  | .defineAnchor name => st ++ [name]
  | .beginDocument | .endDocument => []
  | _ => st

/-- The anchors a trace has defined in its current document, in order. -/
def eventAnchors (ev : List Event) : List String := ev.foldl eventStep []

lemma foldl_eventStep_declare (H : List String) (st : List String) :
    (H.map Event.declareTag).foldl eventStep st = st := by
  induction H with
  | nil => rfl
  | cons a H ih => simpa [eventStep] using ih

/-- The events of a token list replay to what its tokens replay to, whatever is pending. -/
lemma foldl_eventStep_goOut (L : List (Positioned YamlToken)) (p st : List String) :
    (goOut L p).1.foldl eventStep st = L.foldl (fun st t => anchorStep st t.val) st := by
  induction L generalizing p st with
  | nil => rfl
  | cons t L ih =>
    obtain ⟨q, v, e⟩ := t
    simp only [List.foldl_cons]
    cases v <;> simp only [goOut, tokenEvent, List.foldl_cons, List.foldl_append] <;>
      first
        | exact ih _ _
        | (rw [foldl_eventStep_declare]; exact ih _ _)
        | (rename_i hdl _
           by_cases hh : hdl.isEmpty = true <;> simp only [hh, ↓reduceIte, List.foldl_cons] <;>
             exact ih _ _)

/-- **The replay of the tokens is the replay of their trace.** -/
lemma anchorReplay_eq_eventAnchors (ts : Array (Positioned YamlToken)) :
    anchorReplay ts = eventAnchors (tokenEvents ts) := by
  rw [tokenEvents_eq_goOut, eventAnchors, List.foldl_append, foldl_eventStep_declare,
    foldl_eventStep_goOut, anchorReplay, ← Array.foldl_toList]

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- **At every state of a scan the defined anchors are the anchors the trace of the tokens so far
has defined in its current document.** -/
lemma definedAnchors_eq_eventAnchors {input : String} {s : ScannerState}
    (path : ScanPrefix input s) :
    s.definedAnchors.toList = eventAnchors (tokenEvents s.tokens) :=
  (anchorReplay_of_prefix path).trans (anchorReplay_eq_eventAnchors s.tokens)

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- **The alias guard, read off the trace**: at a state of a scan, the `*` arm's test
`s.definedAnchors.any (· == name)` passes exactly when the trace of the tokens so far has
defined `name` in its current document. -/
lemma alias_guard_iff_trace {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (name : String) :
    s.definedAnchors.any (· == name) = true ↔ name ∈ eventAnchors (tokenEvents s.tokens) := by
  rw [← definedAnchors_eq_eventAnchors path]
  simp [Array.any_eq_true, Array.mem_iff_getElem]

end L4YAML.Proofs.AnchorReplay

end Blanket
