/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Scanner.FlowReplay
public import L4YAML.Proofs.Scanner.PropsAdjacent
public import L4YAML.Proofs.Scanner.ScanStrictCoupling

@[expose] public section Blanket

/-!
# The three directive flags are replays of the token array (capstone 7.7, legs `scans` and `shape`)

At every state of a scan, `seenYamlDirective`, `allowDirectives` and `directivesPresent` are folds of
`tokens`: `seenReplay_of_prefix`, `allowReplay_of_prefix`, `dpReplay_of_prefix`.  Stated on the scanner
state and its tokens only.  A reserved directive emits no token: `directivesPresent` reads it off the
key slots the preprocess pushed in front of it, which no later token has covered yet.  The fold carries
one fact more, on scanner-state fields only (`Inv.arm`): while a directive may stand, the scan is out
of every flow collection and, with no directive pending, a key may start, so the slots are pushed.
-/

set_option autoImplicit false

namespace L4YAML.Proofs.DirectiveReplay

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.FlowReplay L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerDirectivesPresent L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.ScanStrictCoupling L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed dirInv_of_prefix)

/-! ## The statement -/

/-- What one token does to "a `%YAML` stands in this document's prolog": the directive raises it,
`---` lowers it, nothing else moves it (`...` included). -/
def seenStep (b : Bool) : YamlToken → Bool
  | .versionDirective .. => true
  | .documentStart => false
  | _ => b

/-- What one token does to "a directive may stand here": the stream's start and `...` raise it, a
directive, a key's slot and a block's end leave it, every other token lowers it. -/
def allowStep (b : Bool) : YamlToken → Bool
  | .streamStart | .documentEnd => true
  | .versionDirective .. | .tagDirective .. | .placeholder | .blockEnd => b
  | _ => false

/-- What one token does to "a directive awaits its `---`": a directive raises it, and so does a key's
slot still last (the one pushed in front of a reserved directive); a block's end leaves it, every
other token lowers it. -/
def dpStep (b : Bool) : YamlToken → Bool
  | .versionDirective .. | .tagDirective .. | .placeholder => true
  | .blockEnd => b
  | _ => false

/-- The replays, from a starting value. -/
def seenRun (b : Bool) (L : List YamlToken) : Bool := L.foldl seenStep b
def allowRun (b : Bool) (L : List YamlToken) : Bool := L.foldl allowStep b
def dpRun (b : Bool) (L : List YamlToken) : Bool := L.foldl dpStep b

/-- `seenYamlDirective` is the replay of the token array. -/
def SeenReplay (s : ScannerState) : Prop := s.seenYamlDirective = seenRun false (vals s)

/-- `allowDirectives` is the replay of the token array. -/
def AllowReplay (s : ScannerState) : Prop := s.allowDirectives = allowRun false (vals s)

/-- `directivesPresent` is the replay of the token array. -/
def DpReplay (s : ScannerState) : Prop := s.directivesPresent = dpRun false (vals s)

instance (s : ScannerState) : Decidable (SeenReplay s) := by unfold SeenReplay; infer_instance
instance (s : ScannerState) : Decidable (AllowReplay s) := by unfold AllowReplay; infer_instance
instance (s : ScannerState) : Decidable (DpReplay s) := by unfold DpReplay; infer_instance

/-! ## `seenYamlDirective` across the three dispatches

The walks of `ScannerAllowDirectives.lean` and `ContentAllowDirectives.lean` with the field renamed. -/

lemma pushSequenceIndent_sy (s : ScannerState) (col : Int) :
    (pushSequenceIndent s col).seenYamlDirective = s.seenYamlDirective := by
  unfold pushSequenceIndent; split <;> rfl

lemma pushMappingIndent_sy (s : ScannerState) (col : Int) :
    (pushMappingIndent s col).seenYamlDirective = s.seenYamlDirective := by
  unfold pushMappingIndent; split <;> rfl

lemma scanBlockEntry_sy {s s' : ScannerState} (h : scanBlockEntry s = .ok s') : s'.seenYamlDirective
    = s.seenYamlDirective := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
      | (subst h
         simp only [advance_sy, emit_sy, pushSequenceIndent_sy])
      | (injection h with h
         subst h
         simp only [advance_sy, emit_sy, pushSequenceIndent_sy])
      | (exfalso; simp_all; done)

lemma scanKey_sy {s s' : ScannerState} (h : scanKey s = .ok s') : s'.seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
      | (subst h
         simp only [advance_sy, emit_sy, pushMappingIndent_sy])
      | (injection h with h
         subst h
         simp only [advance_sy, emit_sy, pushMappingIndent_sy])
      | (exfalso; simp_all; done)

lemma scanValueClearKey_sy (s : ScannerState) : (scanValueClearKey s).seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanValueClearKey
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

lemma scanValuePrepare_sy (s : ScannerState) : (scanValuePrepare s).seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanValuePrepare
  split
  · split
    · split <;> rfl
    · rfl
  · split
    · rfl
    · split
      · exact pushMappingIndent_sy _ _
      · rfl

lemma scanValue_sy {s s' : ScannerState} (h : scanValue s = .ok s') : s'.seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
      | (subst h
         simp only [advance_sy, emit_sy, scanValuePrepare_sy, scanValueClearKey_sy])
      | (injection h with h
         subst h
         simp only [advance_sy, emit_sy, scanValuePrepare_sy, scanValueClearKey_sy])
      | (exfalso; simp_all; done)

/-- The block-indicator dispatcher never writes `seenYamlDirective`. -/
lemma dispatchBlockIndicators_sy {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact scanBlockEntry_sy (by assumption)
    | exact scanKey_sy (by assumption)
    | exact scanValue_sy (by assumption)

lemma scanFlowSequenceStart_sy (s : ScannerState) : (scanFlowSequenceStart s).seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanFlowSequenceStart
  simp only [advance_sy, emit_sy]

lemma scanFlowSequenceEnd_sy (s : ScannerState) : (scanFlowSequenceEnd s).seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanFlowSequenceEnd
  simp only [advance_sy, emit_sy]

lemma scanFlowMappingStart_sy (s : ScannerState) : (scanFlowMappingStart s).seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanFlowMappingStart
  simp only [advance_sy, emit_sy]

lemma scanFlowMappingEnd_sy (s : ScannerState) : (scanFlowMappingEnd s).seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanFlowMappingEnd
  simp only [advance_sy, emit_sy]

lemma scanFlowEntry_sy {s s' : ScannerState} (h : scanFlowEntry s = .ok s') : s'.seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  split at h <;> (try split at h) <;>
    first
      | (subst h
         simp only [advance_sy, emit_sy])
      | (injection h with h
         subst h
         simp only [advance_sy, emit_sy])
      | (exfalso; simp_all; done)

/-- The flow-indicator dispatcher never writes `seenYamlDirective` either. -/
lemma dispatchFlowIndicators_sy {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) : s'.seenYamlDirective =
    s.seenYamlDirective := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
      | (exfalso; simp_all; done)
      | (injection h with h
         injection h with h
         subst h
         simp only [scanFlowSequenceStart_sy,
           scanFlowSequenceEnd_sy,
           scanFlowMappingStart_sy,
           scanFlowMappingEnd_sy])
      | (rename_i h_fe
         injection h with h
         injection h with h
         subst h
         exact scanFlowEntry_sy h_fe)

lemma emitAt_sy (s : ScannerState) (pos : YamlPos) (tok : YamlToken) :
    (s.emitAt pos tok).seenYamlDirective = s.seenYamlDirective := by
  unfold ScannerState.emitAt; rfl

lemma collectAnchorNameLoop_sy (s : ScannerState) (acc : String) (fuel : Nat) :
    (collectAnchorNameLoop s acc fuel).snd.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s acc with
  | zero =>
    unfold collectAnchorNameLoop
    rfl
  | succ fuel' ih =>
    unfold collectAnchorNameLoop
    split
    · split
      · rw [ih]
        exact advance_sy s
      · rfl
    · rfl

lemma scanAnchorOrAlias_sy (s : ScannerState) (isAnchor : Bool) (s' : ScannerState)
    (hok : scanAnchorOrAlias s isAnchor = .ok s') : s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanAnchorOrAlias at hok; dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · have h := Except.ok.inj hok; subst h; dsimp only []
    simp [emitAt_sy, collectAnchorNameLoop_sy, advance_sy]

lemma collectVerbatimTagLoop_sy (s : ScannerState) (uri : String) (fuel : Nat) :
    (collectVerbatimTagLoop s uri fuel).snd.snd.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s uri with
  | zero => unfold collectVerbatimTagLoop; rfl
  | succ fuel' ih =>
    unfold collectVerbatimTagLoop
    split
    · simp only []; exact advance_sy s
    · split
      · rw [ih]; exact advance_sy s
      · rfl
    · simp only []

lemma collectTagSuffixLoop_sy (s : ScannerState) (suffix : String) (fuel : Nat) :
    (collectTagSuffixLoop s suffix fuel).snd.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s suffix with
  | zero => unfold collectTagSuffixLoop; rfl
  | succ fuel' ih =>
    unfold collectTagSuffixLoop
    split
    · split
      · rw [ih]; exact advance_sy s
      · simp only []
    · simp only []

lemma collectTagHandleLoop_sy (s : ScannerState) (chars : String) (fuel : Nat) :
    (collectTagHandleLoop s chars fuel).snd.snd.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s chars with
  | zero => unfold collectTagHandleLoop; rfl
  | succ fuel' ih =>
    unfold collectTagHandleLoop
    split
    · simp only []; exact advance_sy s
    · split
      · rw [ih]; exact advance_sy s
      · simp only []
    · simp only []

lemma scanVerbatimTag_sy (s : ScannerState) (startPos : YamlPos) (s' : ScannerState)
    (hok : scanVerbatimTag s startPos = .ok s') : s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanVerbatimTag at hok; dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · split at hok
    · exact absurd hok (by simp)
    · have h := Except.ok.inj hok; subst h
      simp [emitAt_sy, collectVerbatimTagLoop_sy, advance_sy]

lemma scanSecondaryTag_sy (s : ScannerState) (startPos : YamlPos) :
    (scanSecondaryTag s startPos).seenYamlDirective = s.seenYamlDirective := by
  unfold scanSecondaryTag
  simp [emitAt_sy, collectTagSuffixLoop_sy, advance_sy]

lemma scanNamedTag_sy (s : ScannerState) (startPos : YamlPos) (inputEnd : Nat) :
    (scanNamedTag s startPos inputEnd).seenYamlDirective = s.seenYamlDirective := by
  unfold scanNamedTag
  simp only []
  split
  · simp [emitAt_sy, collectTagSuffixLoop_sy, collectTagHandleLoop_sy]
  · simp [emitAt_sy, collectTagSuffixLoop_sy, collectTagHandleLoop_sy]

lemma scanTag_sy (s : ScannerState) (s' : ScannerState) (hok : scanTag s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanTag at hok; dsimp only [] at hok
  split at hok
  · simp only [bind, Except.bind] at hok
    generalize hv : scanVerbatimTag s.advance s.currentPos = result at hok
    cases result with
    | error e => simp at hok
    | ok s_verb =>
      dsimp only [] at hok; have h := Except.ok.inj hok; subst h; dsimp only []
      simp [scanVerbatimTag_sy s.advance s.currentPos s_verb hv, advance_sy]
  · have h := Except.ok.inj hok; subst h; dsimp only []
    simp [scanSecondaryTag_sy, advance_sy]
  · have h := Except.ok.inj hok; subst h; dsimp only []
    simp [scanNamedTag_sy, advance_sy]

lemma skipBlankLinesLoop_sy (s : ScannerState) (cnt fuel inputEnd : Nat) :
    (skipBlankLinesLoop s cnt fuel inputEnd).snd.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s cnt with
  | zero => unfold skipBlankLinesLoop; rfl
  | succ fuel' ih =>
    unfold skipBlankLinesLoop
    cases h_peek : (skipWhitespace s).peek? with
    | none => simp [h_peek]
    | some c =>
      simp [h_peek]
      cases h_lb : isLineBreakBool c with
      | false => simp []
      | true =>
        simp []
        have h_sp := skipWhitespace_sy s
        have h_cn := consumeNewline_sy (skipWhitespace s)
        split
        · rfl
        · rw [ih, h_cn, h_sp]

lemma foldQuotedNewlinesLoop_sy (s : ScannerState) (emptyCount fuel : Nat) :
    (foldQuotedNewlinesLoop s emptyCount fuel).fst.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s emptyCount with
  | zero => unfold foldQuotedNewlinesLoop; rfl
  | succ fuel' ih =>
    unfold foldQuotedNewlinesLoop
    cases h_peek : (skipWhitespace s).peek? with
    | none => simp [h_peek]
    | some c =>
      simp [h_peek]
      cases h_lb : isLineBreakBool c with
      | false => simp []
      | true =>
        simp []
        have h_sp := skipWhitespace_sy s
        have h_cn := consumeNewline_sy (skipWhitespace s)
        split
        · rfl
        · rw [ih, h_cn, h_sp]

lemma foldQuotedNewlines_sy (s : ScannerState) (s' : ScannerState) (content : String)
    (h : foldQuotedNewlines s = .ok (content, s')) : s'.seenYamlDirective = s.seenYamlDirective :=
    by
  unfold foldQuotedNewlines at h
  simp only [bind, Except.bind, pure] at h
  have h_cn := consumeNewline_sy s
  let fuel := s.inputEnd - (consumeNewline s).offset + 1
  have h_fold := foldQuotedNewlinesLoop_sy (consumeNewline s) 0 fuel
  have h_sp := skipSpaces_sy (foldQuotedNewlinesLoop (consumeNewline s) 0 fuel).fst
  have h_sw := skipWhitespace_sy (skipSpaces (foldQuotedNewlinesLoop (consumeNewline s) 0 fuel).fst)
  repeat' split at h
  all_goals first
    | contradiction
    | (injection h with heq; cases heq; rw [h_sw, h_sp, h_fold, h_cn])

lemma collectHexDigitsLoop_sy (s : ScannerState) (hex : String) (n : Nat) :
    (collectHexDigitsLoop s hex n).snd.seenYamlDirective = s.seenYamlDirective := by
  induction n generalizing s hex with
  | zero => unfold collectHexDigitsLoop; rfl
  | succ n' ih =>
    unfold collectHexDigitsLoop
    cases h_peek : s.peek? with
    | none => simp []
    | some c =>
      simp []
      split
      · have h_adv := advance_sy s
        rw [ih, h_adv]
      · rfl

lemma parseHexEscape_sy (s : ScannerState) (n : Nat) (ch : Char) (s' : ScannerState)
    (h : parseHexEscape s n = .ok (ch, s')) : s'.seenYamlDirective = s.seenYamlDirective := by
  unfold parseHexEscape at h
  simp only [] at h
  have h_collect := collectHexDigitsLoop_sy s "" n
  split at h <;> try contradiction
  split at h <;> try contradiction
  injection h with h_eq; cases h_eq
  rw [h_collect]

lemma processEscape_sy (s : ScannerState) (ch : Char) (s' : ScannerState)
    (h : processEscape s = .ok (ch, s')) : s'.seenYamlDirective = s.seenYamlDirective := by
  unfold processEscape at h
  simp only [] at h
  split at h <;> try contradiction
  repeat (split at h)
  all_goals (
    first
    | (injection h with h_eq; cases h_eq; exact advance_sy s)
    | (have h_adv := advance_sy s
       have h_hex := parseHexEscape_sy s.advance _ ch s' h
       rw [h_hex, h_adv])
    | contradiction
  )

lemma collectPlainScalarLoop_sy (s : ScannerState) (content lastLine : String) (fuel : Nat)
    (inFlow : Bool) (contentIndent inputEnd : Nat) : ∀ result, collectPlainScalarLoop s content
    lastLine fuel inFlow contentIndent inputEnd = .ok result → result.state.seenYamlDirective =
    s.seenYamlDirective := by
  intro result h
  induction fuel generalizing s content lastLine with
  | zero =>
    unfold collectPlainScalarLoop at h
    injection h with h_eq; cases h_eq; rfl
  | succ fuel' ih =>
    unfold collectPlainScalarLoop at h
    split at h
    · injection h with h_eq; cases h_eq; rfl
    · rename_i c
      split at h
      · rename_i hterm
        injection h with h_eq; cases h_eq
        rw [ScanHelpers.collectPlainScalar_terminates?_state _ _ _ _ _ _ hterm]
      · split at h
        · split at h
          · simp only [bind, Except.bind] at h
            split at h <;> try contradiction
            rename_i fold_result heq
            cases fold_result with
            | mk content_fold s_fold =>
              have h_fold := foldQuotedNewlines_sy s s_fold content_fold heq
              split at h
              · injection h with h_eq; cases h_eq; rfl  -- '#' → state = s
              · split at h
                · contradiction
                dsimp only [] at h
                generalize h_loop : collectPlainScalarLoop s_fold (content ++ content_fold) "" fuel' inFlow contentIndent inputEnd = cont_result at h
                cases cont_result with
                | ok inner_result =>
                  dsimp only [] at h
                  split at h
                  · injection h with h_eq; cases h_eq; rfl
                  · have h_eq := Except.ok.inj h; subst h_eq
                    rw [ih s_fold (content ++ content_fold) "" h_loop, h_fold]
                | error e => simp at h
          · split at h
            · injection h with h_eq; cases h_eq; rfl
            · rename_i content' s' hblk
              have hprop : s'.seenYamlDirective = s.seenYamlDirective := by
                unfold collectPlainScalar_handleBlockLineBreak at hblk
                simp only [] at hblk
                split at hblk <;> try contradiction
                split at hblk <;> try contradiction
                have := Prod.mk.inj (Option.some.inj hblk)
                rw [← this.2, skipWhitespace_sy, skipSpaces_sy,
                    skipBlankLinesLoop_sy, consumeNewline_sy]
              split at h
              · injection h with h_eq; cases h_eq; rfl  -- '#' → state = s
              · dsimp only [] at h
                generalize h_loop : collectPlainScalarLoop s' content' "" fuel' inFlow contentIndent inputEnd = cont_result at h
                cases cont_result with
                | ok inner_result =>
                  dsimp only [] at h
                  split at h
                  · injection h with h_eq; cases h_eq; rfl
                  · have h_eq := Except.ok.inj h; subst h_eq
                    rw [ih _ _ _ h_loop, hprop]
                | error e => simp at h
        · split at h
          · have h_adv := advance_sy s
            rw [ih s.advance content (lastLine.push _) h, h_adv]
          · split at h
            · injection h with h_eq; cases h_eq; rfl
            · simp only [] at h
              have h_adv := advance_sy s
              rw [ih s.advance _ "" h, h_adv]

lemma collectDoubleQuotedLoop_sy (s : ScannerState) (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat) : ∀ result,
    collectDoubleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd = .ok result →
    result.snd.seenYamlDirective = s.seenYamlDirective := by
  suffices H : ∀ (p : Nat) (s : ScannerState) (content : String) (result : String × ScannerState),
      collectDoubleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd p = .ok result →
      result.snd.seenYamlDirective = s.seenYamlDirective by
    intro result h; exact H 0 s content result h
  intro p s content result h
  induction fuel generalizing s content p with
  | zero =>
    unfold collectDoubleQuotedLoop at h
    contradiction
  | succ fuel' ih =>
    unfold collectDoubleQuotedLoop at h
    split at h
    · contradiction
    · injection h with h_eq; cases h_eq
      exact advance_sy s
    · simp only [] at h
      split at h <;> try contradiction
      split at h
      · have h_adv := advance_sy s
        simp only [bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i fold_result heq
        cases fold_result with
        | mk folded s_fold =>
          have h_fold := foldQuotedNewlines_sy s.advance s_fold folded heq
          repeat' split at h
          all_goals (first | contradiction | rw [ih _ _ _ h, h_fold, h_adv])
      · simp only [bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i escape_result heq
        cases escape_result with
        | mk ch s_after_escape =>
          have h_proc := processEscape_sy s.advance ch s_after_escape heq
          have h_adv := advance_sy s
          rw [ih _ _ _ h, h_proc, h_adv]
    · split at h
      · simp only [bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i fold_result heq
        cases fold_result with
        | mk folded s_fold =>
          have h_fold := foldQuotedNewlines_sy s s_fold folded heq
          repeat' split at h
          all_goals (first | contradiction | rw [ih _ _ _ h, h_fold])
      · split at h <;> try contradiction  -- isNbJsonBool check
        have h_adv := advance_sy s
        rw [ih _ _ _ h, h_adv]

lemma collectSingleQuotedLoop_sy (s : ScannerState) (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat) : ∀ result,
    collectSingleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd = .ok result →
    result.snd.seenYamlDirective = s.seenYamlDirective := by
  intro result h
  induction fuel generalizing s content with
  | zero =>
    unfold collectSingleQuotedLoop at h
    contradiction
  | succ fuel' ih =>
    unfold collectSingleQuotedLoop at h
    split at h
    · contradiction
    · simp only [] at h
      split at h
      · have h_adv1 := advance_sy s
        have h_adv2 := advance_sy s.advance
        rw [ih _ _ h, h_adv2, h_adv1]
      · injection h with h_eq; cases h_eq
        exact advance_sy s
    · split at h
      · simp only [bind, Except.bind] at h
        split at h <;> try contradiction
        rename_i fold_result heq
        cases fold_result with
        | mk folded s_fold =>
          have h_fold := foldQuotedNewlines_sy s s_fold folded heq
          repeat' split at h
          all_goals (first | contradiction | rw [ih s_fold _ h, h_fold])
      · split at h <;> try contradiction  -- isNbJsonBool check
        have h_adv := advance_sy s
        rw [ih s.advance _ h, h_adv]

lemma consumeExactSpaces_sy (s : ScannerState) (count : Nat) :
    (consumeExactSpaces s count).snd.seenYamlDirective = s.seenYamlDirective := by
  induction count generalizing s with
  | zero => unfold consumeExactSpaces; rfl
  | succ count' ih =>
    unfold consumeExactSpaces; split
    · simp only []; rw [ih]; exact advance_sy s
    · rfl

lemma parseBlockHeaderLoop_sy (s : ScannerState) (chomp : ChompStyle) (offset : Option Nat)
    (fuel : Nat) : (parseBlockHeaderLoop s chomp offset fuel).snd.snd.seenYamlDirective =
    s.seenYamlDirective := by
  induction fuel generalizing s chomp offset with
  | zero => unfold parseBlockHeaderLoop; rfl
  | succ fuel' ih =>
    unfold parseBlockHeaderLoop; split
    · rw [ih]; exact advance_sy s
    · rw [ih]; exact advance_sy s
    · split
      · rw [ih]; exact advance_sy s
      · rfl
    · rfl

lemma collectLineContentLoop_sy (s : ScannerState) (content : String) (fuel : Nat) :
    (collectLineContentLoop s content fuel).snd.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s content with
  | zero => unfold collectLineContentLoop; rfl
  | succ fuel' ih =>
    unfold collectLineContentLoop
    split
    · split
      · rfl
      · rw [ih]; exact advance_sy s
    · rfl

lemma collectBlockScalarLoop_sy (s : ScannerState) (rawContent : String)
    (fuel : Nat) (contentIndent : Nat) (inputEnd : Nat) :
    (collectBlockScalarLoop s rawContent fuel contentIndent inputEnd).snd.seenYamlDirective =
      s.seenYamlDirective := by
  induction fuel generalizing s rawContent with
  | zero => unfold collectBlockScalarLoop; rfl
  | succ fuel' ih =>
    unfold collectBlockScalarLoop
    split
    · rfl
    · simp only []
      split
      · exact consumeExactSpaces_sy s contentIndent
      · split
        · rw [ih, consumeNewline_sy, consumeExactSpaces_sy]
        · split
          · rfl
          · split
            · split
              · rw [ih, consumeNewline_sy, collectLineContentLoop_sy, consumeExactSpaces_sy]
              · split
                · rfl
                · rw [collectLineContentLoop_sy, consumeExactSpaces_sy]
            · rw [collectLineContentLoop_sy, consumeExactSpaces_sy]

lemma scanBlockScalarSkipComment_sy (s : ScannerState) :
    (scanBlockScalarSkipComment s).seenYamlDirective = s.seenYamlDirective := by
  unfold scanBlockScalarSkipComment
  split
  · split
    · dsimp only []
      split
      · simp only []
        rw [collectCommentTextLoop_sy, advance_sy]
      · rfl
    · rfl
  · rfl

lemma scanBlockScalarConsumeNewline_sy (s s' : ScannerState)
    (h : scanBlockScalarConsumeNewline s = .ok s') : s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanBlockScalarConsumeNewline at h
  split at h
  · split at h
    · injection h with h_eq; subst h_eq; exact consumeNewline_sy s
    · split at h
      · injection h with h_eq; subst h_eq; rfl
      · contradiction
  · injection h with h_eq; subst h_eq; rfl

lemma scanBlockScalarBody_sy (s_orig s_nl : ScannerState) (chomp : ChompStyle) (expl : Option Nat)
    (isLit : Bool) (startPos : YamlPos) (s' : ScannerState)
    (h_fl : s_nl.seenYamlDirective = s_orig.seenYamlDirective)
    (h : scanBlockScalarBody s_orig s_nl chomp expl isLit startPos = .ok s') : s'.seenYamlDirective
    = s_orig.seenYamlDirective := by
  unfold scanBlockScalarBody at h
  simp only [] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h; dsimp only [])
  all_goals rw [emitAt_sy, collectBlockScalarLoop_sy, h_fl]

lemma scanPlainScalar_sy (s : ScannerState) (s' : ScannerState) (h : scanPlainScalar s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanPlainScalar at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i result heq
  simp only [Except.ok.injEq] at h; subst h
  simp [emitAt_sy]
  exact collectPlainScalarLoop_sy s "" "" _ _ _ _ result heq

lemma scanDoubleQuoted_sy (s : ScannerState) (s' : ScannerState) (h : scanDoubleQuoted s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanDoubleQuoted at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i result heq
  split at h
  · split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; subst h
    simp [emitAt_sy]
    have := collectDoubleQuotedLoop_sy s.advance "" _ _ _ _ _ result heq
    rw [this, advance_sy]
  · simp only [Except.ok.injEq] at h; subst h
    simp [emitAt_sy]
    have := collectDoubleQuotedLoop_sy s.advance "" _ _ _ _ _ result heq
    rw [this, advance_sy]

lemma scanSingleQuoted_sy (s : ScannerState) (s' : ScannerState) (h : scanSingleQuoted s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanSingleQuoted at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i result heq
  split at h
  · split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; subst h
    simp [emitAt_sy]
    have := collectSingleQuotedLoop_sy s.advance "" _ _ _ _ _ result heq
    rw [this, advance_sy]
  · simp only [Except.ok.injEq] at h; subst h
    simp [emitAt_sy]
    have := collectSingleQuotedLoop_sy s.advance "" _ _ _ _ _ result heq
    rw [this, advance_sy]

lemma scanBlockScalar_sy (s : ScannerState) (s' : ScannerState) (h : scanBlockScalar s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanBlockScalar at h
  simp only [] at h
  split at h
  · contradiction
  · exact scanBlockScalarBody_sy s _ _ _ _ _ s'
      (by rw [scanBlockScalarConsumeNewline_sy _ _ (by assumption),
              scanBlockScalarSkipComment_sy,
              skipWhitespace_sy,
              parseBlockHeaderLoop_sy,
              advance_sy]) h

lemma dispatchContent_sy (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') : s'.seenYamlDirective = s.seenYamlDirective :=
    by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · split at h   -- item 9e: the property-run guard
    · simp at h
    generalize h_fn : scanAnchorOrAlias s true = result at h
    cases result with
    | error e => simp at h
    | ok s_a =>
      simp only [Except.ok.injEq] at h; subst h; dsimp only []
      exact scanAnchorOrAlias_sy s true s_a h_fn
  · split at h
    · split at h   -- item 9e: the property-run guard
      · simp at h
      split at h
      · simp at h
      · exact scanAnchorOrAlias_sy s false _ (aliasArm_scan_ok h)
    · split at h
      · split at h   -- item 9e: the property-run guard
        · simp at h
        generalize h_fn : scanTag s = result at h
        cases result with
        | error e => simp at h
        | ok s_t =>
          simp only [Except.ok.injEq] at h; subst h
          exact scanTag_sy s s_t h_fn
      · repeat (any_goals (split at h))
        any_goals contradiction
        all_goals (try simp only [Except.ok.injEq] at *)
        all_goals (try contradiction)
        all_goals (try subst_vars)
        all_goals (try dsimp only [])
        all_goals first
          | exact scanBlockScalar_sy _ _ (by assumption)
          | exact scanDoubleQuoted_sy _ _ (by assumption)
          | exact scanSingleQuoted_sy _ _ (by assumption)
          | exact scanPlainScalar_sy _ _ (by assumption)
          | (simp_all; done)


/-! ## The replays on token lists -/

lemma seenRun_snoc (b : Bool) (L : List YamlToken) (t : YamlToken) :
    seenRun b (L ++ [t]) = seenStep (seenRun b L) t := by simp [seenRun, List.foldl_append]

lemma allowRun_snoc (b : Bool) (L : List YamlToken) (t : YamlToken) :
    allowRun b (L ++ [t]) = allowStep (allowRun b L) t := by simp [allowRun, List.foldl_append]

lemma dpRun_snoc (b : Bool) (L : List YamlToken) (t : YamlToken) :
    dpRun b (L ++ [t]) = dpStep (dpRun b L) t := by simp [dpRun, List.foldl_append]

/-- Block ends move no replay. -/
lemma foldl_blockEnd : ∀ (E : List YamlToken), (∀ t ∈ E, t = .blockEnd) → ∀ b : Bool,
    E.foldl seenStep b = b ∧ E.foldl allowStep b = b ∧ E.foldl dpStep b = b
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | t :: E, h, b => by
    obtain rfl := h t (by simp)
    exact foldl_blockEnd E (fun t ht => h t (by simp [ht])) b

lemma runs_blockEnd (L E : List YamlToken) (hE : ∀ t ∈ E, t = .blockEnd) (b : Bool) :
    seenRun b (L ++ E) = seenRun b L ∧ allowRun b (L ++ E) = allowRun b L ∧
      dpRun b (L ++ E) = dpRun b L := by
  simp [seenRun, allowRun, dpRun, List.foldl_append, foldl_blockEnd E hE]

/-- A closed directive run has no `%YAML` standing: each one met its `---`. -/
lemma seen_of_run : ∀ (L : List YamlToken) (acc : Option Bool) (b : Bool), (acc = some false → b = false) →
    L.foldl dirStep acc = some false → L.foldl seenStep b = false
  | [], _, _, h, hc => h hc
  | t :: L, acc, b, h, hc => seen_of_run L (dirStep acc t) (seenStep b t) (by
      cases acc with
      | none => simp [dirStep]
      | some o => cases o <;> cases t <;> simp_all [dirStep, seenStep]) hc

lemma seen_of_closed (L : List YamlToken) (h : dirRun false L = some false) : seenRun false L = false :=
  seen_of_run L (some false) false (fun _ => rfl) h

/-- A token that ends a step with all three flags down but `...`'s. -/
def lowTok : YamlToken → Bool
  | .streamStart | .documentEnd | .versionDirective .. | .tagDirective .. | .placeholder | .blockEnd => false
  | _ => true

/-! ## The invariant -/

/-- The three replays, and what puts the key slots in front of a directive. -/
structure Inv (s : ScannerState) : Prop where
  seen : s.seenYamlDirective = seenRun false (vals s)
  allow : s.allowDirectives = allowRun false (vals s)
  dp : s.directivesPresent = dpRun false (vals s)
  arm : s.allowDirectives = true →
    s.inFlow = false ∧ (s.directivesPresent = false → s.simpleKeyAllowed = true)

/-- A step that ends on a content, indicator or marker token with no directive pending. -/
lemma Inv.ofEnd {s' : ScannerState} {L : List YamlToken} {t : YamlToken} (hD : DirInv s')
    (hv : vals s' = L ++ [t]) (hdp : s'.directivesPresent = false)
    (hsy : s'.seenYamlDirective = false)
    (ht : (lowTok t = true ∧ s'.allowDirectives = false) ∨
      (t = .documentEnd ∧ s'.allowDirectives = true ∧ s'.inFlow = false ∧
        s'.simpleKeyAllowed = true)) : Inv s' := by
  refine ⟨by rw [hsy, seen_of_closed _ (PostInv.ofDirInv s' hD hdp).closed], ?_, ?_, ?_⟩
  · rw [hv, allowRun_snoc]
    rcases ht with ⟨ht, ha⟩ | ⟨rfl, ha, -, -⟩
    · rw [ha]; cases t <;> simp_all [lowTok, allowStep]
    · rw [ha]; rfl
  · rw [hv, dpRun_snoc, hdp]
    rcases ht with ⟨ht, -⟩ | ⟨rfl, -⟩
    · cases t <;> simp_all [lowTok, dpStep]
    · rfl
  · intro ha
    rcases ht with ⟨-, hf⟩ | ⟨-, -, hfl, hk⟩
    · rw [hf] at ha; cases ha
    · exact ⟨hfl, fun _ => hk⟩

/-! ## The last token of a flow, block or content step -/

lemma dispatchFlow_low (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) :
    ∃ L t, vals s' = L ++ [t] ∧ lowTok t = true := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat (any_goals (split at h))
  all_goals (try (simp at h; done))
  all_goals (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
  all_goals first
    | exact ⟨_, _, scanFlowSequenceStart_vals s, rfl⟩
    | exact ⟨_, _, scanFlowSequenceEnd_vals s, rfl⟩
    | exact ⟨_, _, scanFlowMappingStart_vals s, rfl⟩
    | exact ⟨_, _, scanFlowMappingEnd_vals s, rfl⟩
    | exact ⟨_, _, scanFlowEntry_vals s _ (by assumption), rfl⟩

lemma dispatchBlock_low (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) :
    ∃ L t, vals s' = L ++ [t] ∧ lowTok t = true := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact ⟨_, _, (congrArg toks (scanBlockEntry_tokens s _ (by assumption))).trans (vals_emit _ _), rfl⟩
    | exact ⟨_, _, (congrArg toks (scanKey_tokens s _ (by assumption))).trans (vals_emit _ _), rfl⟩
    | exact ⟨_, _, scanValue_vals s _ (by assumption), rfl⟩

lemma dispatchContent_low (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') :
    ∃ L t, vals s' = L ++ [t] ∧ lowTok t = true := by
  obtain ⟨t, hv, ht⟩ := dispatchContent_pushPlain s c s' h
  exact ⟨_, t, hv, by cases t <;> simp_all [plainTok, lowTok]⟩

/-! ## The preprocess in front of a directive -/

lemma preprocess_allowed {s s2 : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (s2, c))) (ha : s.simpleKeyAllowed = true) :
    s2.simpleKeyAllowed = true := by
  obtain ⟨s_u, s_skip, hsk, rfl, hu⟩ := EntryBoundaryLayout.preprocess_save_elim h
  have h1 := FlowSync.skipToContent_simpleKeyAllowed_mono s s_skip ha hsk
  have h2 : s_u.simpleKeyAllowed = true := by
    rcases hu with rfl | rfl
    · exact h1
    · show (unwindIndents s_skip s_skip.col).simpleKeyAllowed = true
      rw [EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed]; exact h1
  rw [closeStaleExplicitKey_simpleKeyAllowed]
  unfold saveSimpleKey; (repeat' split) <;> exact h2

/-- While a directive may stand, the preprocess leaves the first two replays where they were and
the third up: on the slots it pushed, or on the directive before. -/
lemma preprocess_runs (s s2 : ScannerState) (c : Char)
    (h : scanNextToken_preprocess s = .ok (some (s2, c))) (hI : Inv s)
    (ha : s.allowDirectives = true) :
    seenRun false (vals s2) = seenRun false (vals s) ∧
      allowRun false (vals s2) = allowRun false (vals s) ∧
      dpRun false (vals s2) = true ∧ s2.inFlow = false := by
  obtain ⟨X, ⟨E, hX, hE, -⟩, hp⟩ := PropsAdjacent.preprocess_tokens h
  obtain ⟨hf, hk⟩ := hI.arm ha
  have hf2 : s2.inFlow = false := by
    unfold ScannerState.inFlow at hf ⊢
    rw [FlowSync.preprocess_preserves_flowLevel s s2 c h]; exact hf
  obtain ⟨e1, e2, e3⟩ := runs_blockEnd (vals s) E hE false
  rcases hp with ⟨ht, hna⟩ | ⟨q, ht, hq, -⟩
  · have hv : vals s2 = vals s ++ E := by show toks s2.tokens = _; rw [ht, hX]
    rw [hv]
    refine ⟨e1, e2, ?_, hf2⟩
    rw [e3, ← hI.dp]
    cases hd : s.directivesPresent with
    | true => rfl
    | false => have := hna hf2; rw [preprocess_allowed h (hk hd)] at this; cases this
  · have hv : vals s2 = (vals s ++ E ++ [.placeholder]) ++ [.placeholder] := by
      show toks s2.tokens = _; rw [ht, toks_push, toks_push, hX, hq]
    rw [hv, seenRun_snoc, seenRun_snoc, allowRun_snoc, allowRun_snoc, dpRun_snoc, e1, e2]
    exact ⟨rfl, rfl, rfl, hf2⟩

/-! ## The three structural arms -/

lemma Inv_scanDocumentStart (s : ScannerState) (hD' : DirInv (scanDocumentStart s)) :
    Inv (scanDocumentStart s) := by
  obtain ⟨hv, hdp, ha, -, -⟩ := scanDocumentStart_fields s
  exact Inv.ofEnd hD' hv hdp rfl (Or.inl ⟨rfl, ha⟩)

lemma advanceN_sy (s : ScannerState) (n : Nat) :
    (s.advanceN n).seenYamlDirective = s.seenYamlDirective := by
  unfold ScannerState.advanceN
  induction n generalizing s with
  | zero => unfold ScannerState.advanceNLoop; rfl
  | succ _ ih => unfold ScannerState.advanceNLoop; exact (ih s.advance).trans (advance_sy s)

lemma scanDocumentEnd_sy (s s' : ScannerState) (h : scanDocumentEnd s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advanceN_sy, emit_sy, unwindIndents_sy]

lemma Inv_scanDocumentEnd (s s2 s' : ScannerState) (c : Char)
    (hpre : scanNextToken_preprocess s = .ok (some (s2, c))) (h : scanDocumentEnd s2 = .ok s')
    (hfl : s2.inFlow = false) (hD : DirInv s) (hD' : DirInv s') (hI : Inv s) : Inv s' := by
  obtain ⟨hv, hdp', ha', -, -, -⟩ := scanDocumentEnd_fields s2 s' h
  have hdp : s.directivesPresent = false := by
    rw [← preprocess_preserves_directivesPresent s s2 c hpre]; exact scanDocumentEnd_ok_dp s2 s' h
  have hsy : s'.seenYamlDirective = false := by
    rw [scanDocumentEnd_sy s2 s' h, preprocess_some_seenYamlDirective hpre, hI.seen]
    exact seen_of_closed _ (PostInv.ofDirInv s hD hdp).closed
  refine Inv.ofEnd hD' hv hdp' hsy
    (Or.inr ⟨rfl, ha', ?_, LineOpenGuard.scanDocumentEnd_simpleKeyAllowed h⟩)
  unfold ScannerState.inFlow at hfl ⊢
  rw [scanDocumentEnd_preserves_flowLevel s2 s' h]; exact hfl

/-- The token a directive step pushes, by the directive's name. -/
lemma scanDirective_kind (s s' : ScannerState) (h : scanDirective s = .ok s') :
    ((collectDirectiveNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1 = "YAML" ∧
        ∃ a b, vals s' = vals s ++ [.versionDirective a b]) ∨
      ((collectDirectiveNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1 ≠ "YAML" ∧
        (vals s' = vals s ∨ ∃ a b, vals s' = vals s ++ [.tagDirective a b])) := by
  unfold scanDirective at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · rename_i hname
      split at h
      · rename_i s_inner h_inner
        have h_eq := Except.ok.inj h; subst h_eq
        refine Or.inl ⟨by simpa using hname, ?_⟩
        simp only [vals, skipToEndOfLine_preserves_tokens]
        unfold scanYamlDirective at h_inner
        simp only [bind, Except.bind] at h_inner
        split at h_inner <;> try contradiction
        repeat (any_goals (split at h_inner))
        all_goals (try contradiction)
        all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
        all_goals (simp [toks, ScannerState.emitAt, skipWhitespace_preserves_tokens,
          collectVersionMinorLoop_preserves_tokens, collectVersionMajorLoop_preserves_tokens,
          collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens])
      · contradiction
    · rename_i hname
      refine Or.inr ⟨by simpa using hname, ?_⟩
      split at h
      · split at h
        · rename_i s_inner h_inner
          have h_eq := Except.ok.inj h; subst h_eq
          simp only [vals, skipToEndOfLine_preserves_tokens]
          unfold scanTagDirective at h_inner
          dsimp only [] at h_inner
          simp only [bind, Except.bind] at h_inner
          split at h_inner
          · contradiction
          split at h_inner
          · contradiction
          split at h_inner <;> try (split at h_inner <;> try contradiction)
          all_goals (try contradiction)
          all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
          all_goals (simp [toks, ScannerState.emitAt, collectTagPrefixLoop_preserves_tokens,
            skipWhitespace_preserves_tokens, collectTagHandleDirectiveLoop_preserves_tokens,
            collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens])
        · contradiction
      · simp only [Except.ok.injEq] at h; subst h
        exact Or.inl (by simp [vals, skipToEndOfLine_preserves_tokens,
          skipWhitespace_preserves_tokens, collectDirectiveNameLoop_preserves_tokens,
          advance_preserves_tokens])

lemma Inv_scanDirective (s s2 s' : ScannerState) (c : Char)
    (hpre : scanNextToken_preprocess s = .ok (some (s2, c))) (h : scanDirective s2 = .ok s')
    (hI : Inv s) : Inv s' := by
  have ha : s.allowDirectives = true := by
    rw [← preprocess_preserves_allowDirectives s s2 c hpre]; exact scanDirective_allowDirectives h
  obtain ⟨r1, r2, r3, hf2⟩ := preprocess_runs s s2 c hpre hI ha
  obtain ⟨-, hdp', ha'⟩ := scanDirective_fields s2 s' h
  have hsy := scanDirective_seenYamlDirective h
  have hs2 : s2.seenYamlDirective = seenRun false (vals s2) := by
    rw [preprocess_some_seenYamlDirective hpre, r1]; exact hI.seen
  have hal2 : s2.allowDirectives = allowRun false (vals s2) := by
    rw [preprocess_preserves_allowDirectives s s2 c hpre, r2]; exact hI.allow
  have harm : s'.allowDirectives = true →
      s'.inFlow = false ∧ (s'.directivesPresent = false → s'.simpleKeyAllowed = true) := by
    refine fun _ => ⟨?_, fun hd => by rw [hdp'] at hd; cases hd⟩
    unfold ScannerState.inFlow at hf2 ⊢
    rw [scanDirective_preserves_flowLevel s2 s' h]; exact hf2
  rcases scanDirective_kind s2 s' h with ⟨hn, a, b, hv⟩ | ⟨hn, hv | ⟨a, b, hv⟩⟩
  · exact ⟨by rw [hv, seenRun_snoc, (hsy.1 hn).2]; rfl, by rw [hv, allowRun_snoc, ha', hal2]; rfl,
      by rw [hv, dpRun_snoc, hdp']; rfl, harm⟩
  · exact ⟨by rw [hv, hsy.2 hn]; exact hs2, by rw [hv, ha']; exact hal2, by rw [hv, hdp', r3], harm⟩
  · exact ⟨by rw [hv, seenRun_snoc, hsy.2 hn, hs2]; rfl, by rw [hv, allowRun_snoc, ha', hal2]; rfl,
      by rw [hv, dpRun_snoc, hdp']; rfl, harm⟩

lemma Inv_dispatchStructural (s s2 : ScannerState) (c : Char) (s' : ScannerState)
    (hpre : scanNextToken_preprocess s = .ok (some (s2, c)))
    (h : scanNextToken_dispatchStructural s2 c = .ok (some s'))
    (hD : DirInv s) (hD' : DirInv s') (hI : Inv s) : Inv s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at h)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact Inv_scanDocumentStart s2 hD'
    | exact Inv_scanDocumentEnd s s2 _ c hpre (by assumption) (by simp_all) hD hD' hI
    | exact Inv_scanDirective s s2 _ c hpre (by assumption) hI

/-! ## One scanner step, the seed, the scan prefix -/

lemma Inv_scanNextToken (s s' : ScannerState) (hD : DirInv s) (hD' : DirInv s') (hI : Inv s)
    (h : scanNextToken s = .ok (some s')) : Inv s' := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact Inv_dispatchStructural s s2 c _ h_pre (by assumption) hD hD' hI
  · split at h <;> (try (simp at h; done))
    rename_i u hchk
    have hdp2 := checkNoPendingDirectives_ok s2 u hchk
    have hsy2 : s2.seenYamlDirective = false := by
      rw [preprocess_some_seenYamlDirective h_pre, hI.seen]
      exact seen_of_closed _ (PostInv.ofDirInv s hD
        ((preprocess_preserves_directivesPresent s s2 c h_pre).symm.trans hdp2)).closed
    split at h <;> (try (simp at h; done))
    have hdp3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).directivesPresent
          = false := by
      split <;> simpa using hdp2
    have hsy3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).seenYamlDirective
          = false := by
      split <;> simpa using hsy2
    have had3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).allowDirectives
          = false := by
      split
      · rfl
      · rename_i hn; simpa using hn
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      obtain ⟨L, t, hv, ht⟩ := dispatchFlow_low _ c _ (by assumption)
      exact Inv.ofEnd hD' hv
        ((dispatchFlowIndicators_preserves_directivesPresent (by assumption)).trans hdp3)
        ((dispatchFlowIndicators_sy (by assumption)).trans hsy3)
        (Or.inl ⟨ht, (dispatchFlowIndicators_preserves_allowDirectives (by assumption)).trans had3⟩)
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        obtain ⟨L, t, hv, ht⟩ := dispatchBlock_low _ c _ (by assumption)
        exact Inv.ofEnd hD' hv
          ((dispatchBlockIndicators_preserves_directivesPresent (by assumption)).trans hdp3)
          ((dispatchBlockIndicators_sy (by assumption)).trans hsy3)
          (Or.inl ⟨ht, (dispatchBlockIndicators_preserves_allowDirectives (by assumption)).trans had3⟩)
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        obtain ⟨L, t, hv, ht⟩ := dispatchContent_low _ c _ (by assumption)
        exact Inv.ofEnd hD' hv
          ((dispatchContent_preserves_directivesPresent _ _ _ (by assumption)).trans hdp3)
          ((dispatchContent_sy _ _ _ (by assumption)).trans hsy3)
          (Or.inl ⟨ht, (dispatchContent_preserves_allowDirectives _ _ _ (by assumption)).trans had3⟩)

lemma Inv_scanSeed (input : String) : Inv (scanSeed input) := by
  have h0 : Inv ((ScannerState.mk' input).emit .streamStart) :=
    ⟨by simp [seenRun, seenStep, vals, toks, ScannerState.emit, ScannerState.mk'],
      by simp [allowRun, allowStep, vals, toks, ScannerState.emit, ScannerState.mk'],
      by simp [dpRun, dpStep, vals, toks, ScannerState.emit, ScannerState.mk'],
      fun _ => by simp [ScannerState.inFlow, ScannerState.emit, ScannerState.mk']⟩
  have hB : Inv ((ScannerState.mk' input).emit .streamStart).consumeBOM := by
    obtain ⟨h1, h2, h3, h4⟩ := h0
    have hv : vals ((ScannerState.mk' input).emit .streamStart).consumeBOM =
        vals ((ScannerState.mk' input).emit .streamStart) := by
      simp [vals, consumeBOM_preserves_tokens]
    rw [← hv] at h1 h2 h3
    unfold ScannerState.consumeBOM at h1 h2 h3 ⊢
    exact ⟨by simpa [advance_sy] using h1, by simpa [advance_preserves_allowDirectives] using h2,
      by simpa [advance_preserves_directivesPresent] using h3,
      by simpa [ScannerState.inFlow, advance_preserves_allowDirectives,
        advance_preserves_directivesPresent, advance_preserves_flowLevel,
        advance_preserves_simpleKeyAllowed] using h4⟩
  unfold scanSeed
  split
  · exact hB
  · exact h0

/-- The fold: every state of a scan carries the invariant. -/
lemma inv_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) : Inv s := by
  induction path with
  | seed => exact Inv_scanSeed input
  | step p h ih => exact Inv_scanNextToken _ _ (dirInv_of_prefix p).2 (dirInv_of_prefix (p.step h)).2 ih h

/-- **At every state of a scan, `seenYamlDirective` is the replay of the tokens.** -/
lemma seenReplay_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    SeenReplay s := (inv_of_prefix path).seen

/-- **At every state of a scan, `allowDirectives` is the replay of the tokens.** -/
lemma allowReplay_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    AllowReplay s := (inv_of_prefix path).allow

/-- **At every state of a scan, `directivesPresent` is the replay of the tokens.** -/
lemma dpReplay_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    DpReplay s := (inv_of_prefix path).dp

end L4YAML.Proofs.DirectiveReplay

end Blanket
