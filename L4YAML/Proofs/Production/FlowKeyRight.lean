/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Scanner.ColFloor
public import L4YAML.Proofs.Production.StreamAccum

@[expose] public section Blanket

/-!
# A flow collection's keys stand right of the open levels (item 735)

Inside a flow collection the structural dispatcher refuses a cursor at or left of the top
indentation level, so every key saved there, and every key a nested opener stacks, stands strictly
right of it.  `ColFloor` and `LiveKeyTop` say `≤` and only on the cursor's line; this module carries
the strict, line-free statement the walk needs when a flow `:` writes its key back into its slot.
-/

namespace L4YAML.Proofs.FlowKeyRight

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency

/-- `P` at the live key and at every stacked key from depth `m` up, once the stack is that deep. -/
def KeysFrom (P : YamlPos → Prop) (m : Nat) (s : ScannerState) : Prop :=
  m ≤ s.simpleKeyStack.size →
    (s.simpleKey.possible = true → P s.simpleKey.pos) ∧
    ∀ j (h : j < s.simpleKeyStack.size), m ≤ j → s.simpleKeyStack[j].possible = true →
      P s.simpleKeyStack[j].pos

variable {P : YamlPos → Prop} {m : Nat}

lemma KeysFrom.of_cleared_preserved {s_out s_in : ScannerState}
    (h_sk : s_out.simpleKey.possible = false)
    (h_stack : s_out.simpleKeyStack = s_in.simpleKeyStack)
    (h_inv : KeysFrom P m s_in) : KeysFrom P m s_out := by
  intro hm
  rw [h_stack] at hm
  refine ⟨fun hp => absurd hp (by rw [h_sk]; decide), fun j hj hmj hp => ?_⟩
  simp only [h_stack] at hj hp ⊢; exact (h_inv hm).2 j hj hmj hp

lemma KeysFrom.of_endLine_update {s_out s_in : ScannerState}
    (h_poss : s_out.simpleKey.possible = s_in.simpleKey.possible)
    (h_pos : s_out.simpleKey.pos = s_in.simpleKey.pos)
    (h_stack : s_out.simpleKeyStack = s_in.simpleKeyStack)
    (h_inv : KeysFrom P m s_in) : KeysFrom P m s_out := by
  intro hm
  rw [h_stack] at hm
  refine ⟨fun hp => ?_, fun j hj hmj hp => ?_⟩
  · rw [h_pos]; exact (h_inv hm).1 (by rw [← h_poss]; exact hp)
  · simp only [h_stack] at hj hp ⊢; exact (h_inv hm).2 j hj hmj hp

lemma KeysFrom.of_preserved {s_out s_in : ScannerState}
    (h_sk : s_out.simpleKey = s_in.simpleKey)
    (h_stack : s_out.simpleKeyStack = s_in.simpleKeyStack)
    (h_inv : KeysFrom P m s_in) : KeysFrom P m s_out :=
  KeysFrom.of_endLine_update (by rw [h_sk]) (by rw [h_sk]) h_stack h_inv

/-- A flow opener: the live key goes onto the stack. -/
lemma KeysFrom.of_flow_open {s_out s_in : ScannerState}
    (h_sk : s_out.simpleKey.possible = false)
    (h_stack : s_out.simpleKeyStack = s_in.simpleKeyStack.push s_in.simpleKey)
    (h_inv : KeysFrom P m s_in) : KeysFrom P m s_out := by
  intro hm
  refine ⟨fun hp => absurd hp (by rw [h_sk]; decide), fun j hj hmj hp => ?_⟩
  simp only [h_stack, Array.size_push] at hj
  by_cases hlt : j < s_in.simpleKeyStack.size
  · have he : s_out.simpleKeyStack[j] = s_in.simpleKeyStack[j] := by
      simp only [h_stack]; exact Array.getElem_push_lt hlt
    rw [he] at hp ⊢
    exact (h_inv (by omega)).2 j hlt hmj hp
  · have hj_eq : j = s_in.simpleKeyStack.size := by omega
    subst hj_eq
    have he : s_out.simpleKeyStack[s_in.simpleKeyStack.size] = s_in.simpleKey := by
      simp only [h_stack]; exact Array.getElem_push_eq
    rw [he] at hp ⊢
    exact (h_inv hmj).1 hp

/-- A flow close: the key comes back off the stack. -/
lemma KeysFrom.of_flow_close {s_out s_in : ScannerState}
    (h_sk : s_out.simpleKey = s_in.simpleKeyStack.back?.getD {})
    (h_stack : s_out.simpleKeyStack = s_in.simpleKeyStack.pop)
    (h_inv : KeysFrom P m s_in) : KeysFrom P m s_out := by
  intro hm
  rw [h_stack, Array.size_pop] at hm
  refine ⟨fun hp => ?_, fun j hj hmj hp => ?_⟩
  · by_cases h0 : s_in.simpleKeyStack.size = 0
    · rw [h_sk] at hp
      simp [Array.back?, h0] at hp
    · have h_lt : s_in.simpleKeyStack.size - 1 < s_in.simpleKeyStack.size := by omega
      have h_back : s_in.simpleKeyStack.back?.getD {} =
          s_in.simpleKeyStack[s_in.simpleKeyStack.size - 1]'h_lt := by
        simp [Array.back?, h_lt]
      rw [h_sk, h_back] at hp ⊢
      exact (h_inv (by omega)).2 _ h_lt hm hp
  · simp only [h_stack, Array.size_pop] at hj
    simp only [h_stack, Array.getElem_pop] at hp ⊢
    exact (h_inv (by omega)).2 j (by omega) hmj hp

lemma dispatchStructural_keysFrom {P : YamlPos → Prop} {m : Nat} (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchStructural s c = .ok (some s'))
    (h_inv : KeysFrom P m s) :
    KeysFrom P m s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | -- scanDocumentStart: clears simpleKey, preserves stack
      exact KeysFrom.of_cleared_preserved (s_in := s)
        (scanDocumentStart_clears_simpleKey s) (scanDocumentStart_preserves_simpleKeyStack s) h_inv
    | -- scanDocumentEnd: clears simpleKey, preserves stack
      (rename_i h_eq; exact KeysFrom.of_cleared_preserved (s_in := s)
        (scanDocumentEnd_clears_simpleKey s _ h_eq)
        (scanDocumentEnd_preserves_simpleKeyStack s _ h_eq) h_inv)
    | -- scanDirective: preserves both
      (rename_i h_eq; exact KeysFrom.of_preserved (s_in := s)
        (scanDirective_preserves_simpleKey s _ h_eq)
        (scanDirective_preserves_simpleKeyStack s _ h_eq) h_inv)
    | (simp_all; done)

lemma dispatchFlowIndicators_keysFrom {P : YamlPos → Prop} {m : Nat} (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s'))
    (h_inv : KeysFrom P m s) :
    KeysFrom P m s' := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | -- scanFlowSequenceStart: flow open
      exact KeysFrom.of_flow_open (s_in := s)
        (scanFlowSequenceStart_simpleKey_cleared s)
        (scanFlowSequenceStart_stack_pushed s) h_inv
    | -- scanFlowSequenceEnd: flow close
      exact KeysFrom.of_flow_close (s_in := s) (scanFlowSequenceEnd_simpleKey_restored s) (scanFlowSequenceEnd_stack_popped s) h_inv
    | -- scanFlowMappingStart: flow open
      exact KeysFrom.of_flow_open (s_in := s)
        (scanFlowMappingStart_simpleKey_cleared s)
        (scanFlowMappingStart_stack_pushed s) h_inv
    | -- scanFlowMappingEnd: flow close
      exact KeysFrom.of_flow_close (s_in := s) (scanFlowMappingEnd_simpleKey_restored s) (scanFlowMappingEnd_stack_popped s) h_inv
    | -- scanFlowEntry: clears the current key, preserves the stack (item 9q)
      (rename_i h_eq; exact KeysFrom.of_cleared_preserved (s_in := s)
        (scanFlowEntry_clears_simpleKey s _ h_eq)
        (scanFlowEntry_preserves_simpleKeyStack s _ h_eq) h_inv)
    | (simp_all; done)

lemma dispatchBlockIndicators_keysFrom {P : YamlPos → Prop} {m : Nat} (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s'))
    (h_inv : KeysFrom P m s) :
    KeysFrom P m s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | -- scanBlockEntry: preserves both
      (rename_i h_eq; exact KeysFrom.of_preserved (s_in := s)
        (scanBlockEntry_preserves_simpleKey s _ h_eq)
        (scanBlockEntry_preserves_simpleKeyStack s _ h_eq) h_inv)
    | -- scanKey: clears simpleKey, preserves stack
      (rename_i h_eq; exact KeysFrom.of_cleared_preserved (s_in := s)
        (scanKey_clears_simpleKey s _ h_eq)
        (scanKey_preserves_simpleKeyStack s _ h_eq) h_inv)
    | -- scanValue: clears simpleKey, preserves stack
      (rename_i h_eq; exact KeysFrom.of_cleared_preserved (s_in := s)
        (scanValue_clears_simpleKey s _ h_eq)
        (scanValue_preserves_simpleKeyStack s _ h_eq) h_inv)
    | (simp_all; done)

lemma dispatchContent_keysFrom {P : YamlPos → Prop} {m : Nat} (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s')
    (h_inv : KeysFrom P m s) :
    KeysFrom P m s' := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Pure.pure, Except.pure] at h
  -- Handle anchor/alias/tag explicitly (need generalize for ok-equation)
  split at h
  · -- '&': scanAnchorOrAlias bind
    split at h   -- item 9e: the property-run guard
    · simp at h
    generalize h_anch : scanAnchorOrAlias s true = result at h
    cases result with
    | error e => simp at h
    | ok s_a =>
      simp only [Except.ok.injEq] at h; subst h
      exact KeysFrom.of_preserved (s_in := _) rfl rfl
        (KeysFrom.of_preserved (s_in := s)
          (scanAnchorOrAlias_preserves_simpleKey s true s_a h_anch)
          (scanAnchorOrAlias_preserves_simpleKeyStack s true s_a h_anch) h_inv)
  · split at h
    · -- '*': alias
      split at h   -- item 9e: the property-run guard
      · simp at h
      split at h
      · contradiction
      · -- item 9h: peel `validateAliasClose`; the alias facts are unchanged.
        exact KeysFrom.of_preserved (s_in := s)
          (scanAnchorOrAlias_preserves_simpleKey s false _ (aliasArm_scan_ok h))
          (scanAnchorOrAlias_preserves_simpleKeyStack s false _ (aliasArm_scan_ok h)) h_inv
    · split at h
      · -- '!': tag
        split at h   -- item 9e: the property-run guard
        · simp at h
        generalize h_tag : scanTag s = result at h
        cases result with
        | error e => simp at h
        | ok s_t =>
          simp only [Except.ok.injEq] at h; subst h
          exact KeysFrom.of_preserved (s_in := s)
            (scanTag_preserves_simpleKey s s_t h_tag)
            (scanTag_preserves_simpleKeyStack s s_t h_tag) h_inv
      · -- remaining: block scalar, quoted, plain
        repeat (any_goals (split at h))
        all_goals (try contradiction)
        all_goals (try (simp only [Except.ok.injEq] at h; subst h))
        all_goals (
          first
    | -- block scalar returns directly (4.32.0): clears simpleKey (uses `h`, not a
      -- split-introduced equation, because the branch is now `scanBlockScalar s`)
      (exact KeysFrom.of_cleared_preserved (s_in := s)
        (scanBlockScalar_clears_simpleKey s _ h)
        (scanBlockScalar_preserves_simpleKeyStack s _ h) h_inv)
    | -- plain scalar returns directly (4.32.0): preserves both
      (exact KeysFrom.of_preserved (s_in := s)
        (scanPlainScalar_preserves_simpleKey s _ h)
        (scanPlainScalar_preserves_simpleKeyStack s _ h) h_inv)
    | -- endLine update (isTrue): possible preserved, tokenIndex preserved, stack preserved
      (rename_i h_eq_dq _
       -- Try scanDoubleQuoted first
       first
       | (have h_sk := scanDoubleQuoted_preserves_simpleKey s _ h_eq_dq
          have h_st := scanDoubleQuoted_preserves_simpleKeyStack s _ h_eq_dq
          exact KeysFrom.of_endLine_update (s_in := s) (by simp [h_sk]) (by simp [h_sk]) (by simp [h_st]) h_inv)
       | (have h_sk := scanSingleQuoted_preserves_simpleKey s _ h_eq_dq
          have h_st := scanSingleQuoted_preserves_simpleKeyStack s _ h_eq_dq
          exact KeysFrom.of_endLine_update (s_in := s) (by simp [h_sk]) (by simp [h_sk]) (by simp [h_st]) h_inv))
    | -- endLine update (isFalse): unchanged
      (rename_i h_eq_dq _
       first
       | (have h_sk := scanDoubleQuoted_preserves_simpleKey s _ h_eq_dq
          have h_st := scanDoubleQuoted_preserves_simpleKeyStack s _ h_eq_dq
          exact KeysFrom.of_preserved (s_in := s) h_sk h_st h_inv)
       | (have h_sk := scanSingleQuoted_preserves_simpleKey s _ h_eq_dq
          have h_st := scanSingleQuoted_preserves_simpleKeyStack s _ h_eq_dq
          exact KeysFrom.of_preserved (s_in := s) h_sk h_st h_inv))
    | (simp_all; done))

/-- One scanner step, by its dispatcher: the structural check passed, and one of the four produced
the state. -/
lemma step_elim {s s' : ScannerState} (hok : scanNextToken s = .ok (some s')) :
    ∃ sp c, scanNextToken_preprocess s = .ok (some (sp, c)) ∧
      (∃ r, scanNextToken_dispatchStructural sp c = .ok r) ∧
      (scanNextToken_dispatchStructural sp c = .ok (some s') ∨
        ∃ sa, (sa = sp ∨ sa = { sp with allowDirectives := false, documentEverStarted := true }) ∧
          (scanNextToken_dispatchFlowIndicators sa c = .ok (some s') ∨
            scanNextToken_dispatchBlockIndicators sa c = .ok (some s') ∨
            scanNextToken_dispatchContent sa c = .ok s')) := by
  unfold scanNextToken at hok
  simp only [bind, Except.bind, pure, Except.pure, Bind.bind, Pure.pure] at hok
  split at hok
  · cases hok
  · split at hok
    · simp at hok
    · rename_i sp c h_pre
      refine ⟨sp, c, h_pre, ?_⟩
      split at hok
      · cases hok
      split at hok
      · cases hok
      split at hok
      · cases hok
      · split at hok
        · rename_i s_ds h_ds
          simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
          exact ⟨⟨_, h_ds⟩, .inl h_ds⟩
        · rename_i h_ds
          refine ⟨⟨_, h_ds⟩, .inr ?_⟩
          split at hok
          · cases hok
          split at hok
          · cases hok
          · rcases h_ad : sp.allowDirectives with _ | _
            <;> simp only [h_ad, Bool.false_eq_true, ↓reduceIte] at hok
            · generalize h_fi : scanNextToken_dispatchFlowIndicators sp c = fi at hok
              cases fi with
              | error => cases hok
              | ok fi_opt =>
                cases fi_opt with
                | some s_fi =>
                  simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
                  exact ⟨_, .inl rfl, .inl h_fi⟩
                | none =>
                  generalize h_bi : scanNextToken_dispatchBlockIndicators sp c = bi at hok
                  cases bi with
                  | error => cases hok
                  | ok bi_opt =>
                    cases bi_opt with
                    | some s_bi =>
                      simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
                      exact ⟨_, .inl rfl, .inr (.inl h_bi)⟩
                    | none =>
                      generalize h_av : scanNextToken_checkAdjacentValue sp c = av at hok
                      cases av with
                      | error => cases hok
                      | ok _ =>
                      generalize h_dc : scanNextToken_dispatchContent sp c = dc at hok
                      cases dc with
                      | error => cases hok
                      | ok s_dc =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
                        exact ⟨_, .inl rfl, .inr (.inr h_dc)⟩
            · generalize h_sp2 :
                (({ sp with allowDirectives := false, documentEverStarted := true }
                  : ScannerState)) = sp2 at hok
              generalize h_fi : scanNextToken_dispatchFlowIndicators sp2 c = fi at hok
              cases fi with
              | error => cases hok
              | ok fi_opt =>
                cases fi_opt with
                | some s_fi =>
                  simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
                  exact ⟨sp2, .inr rfl, .inl h_fi⟩
                | none =>
                  generalize h_bi : scanNextToken_dispatchBlockIndicators sp2 c = bi at hok
                  cases bi with
                  | error => cases hok
                  | ok bi_opt =>
                    cases bi_opt with
                    | some s_bi =>
                      simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
                      exact ⟨sp2, .inr rfl, .inr (.inl h_bi)⟩
                    | none =>
                      generalize h_av : scanNextToken_checkAdjacentValue sp2 c = av at hok
                      cases av with
                      | error => cases hok
                      | ok _ =>
                      generalize h_dc : scanNextToken_dispatchContent sp2 c = dc at hok
                      cases dc with
                      | error => cases hok
                      | ok s_dc =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hok; subst hok
                        exact ⟨sp2, .inr rfl, .inr (.inr h_dc)⟩

/-- The structural dispatcher's flow check, strictly: a cursor it lets through stands right of the
top level. -/
lemma structural_flow_right {s : ScannerState} {c : Char} {r : Option ScannerState}
    (hok : scanNextToken_dispatchStructural s c = .ok r) (hf : s.inFlow = true) :
    s.currentIndent < (s.col : Int) := by
  unfold scanNextToken_dispatchStructural at hok
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind] at hok
  split at hok
  · contradiction
  · rename_i hcond
    simp only [hf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hcond
    omega

/-- **A flow collection's keys stand right of the top level** (item 735): the live key and every key
stacked above the collection's base.  A projection of the scanner's state. -/
def FlowKeyRight (s : ScannerState) : Prop :=
  KeysFrom (fun p => s.currentIndent < (p.col : Int)) 1 s

lemma FlowKeyRight.initial (input : String) : FlowKeyRight (ScannerState.mk' input) := by
  intro hm
  simp [ScannerState.mk'] at hm

/-- The invariant reads `simpleKey`, `simpleKeyStack` and `indents` only. -/
lemma FlowKeyRight.of_fields_eq {s s' : ScannerState} (h : FlowKeyRight s)
    (hk : s'.simpleKey = s.simpleKey) (hst : s'.simpleKeyStack = s.simpleKeyStack)
    (hi : s'.indents = s.indents) : FlowKeyRight s' := by
  have hci : s'.currentIndent = s.currentIndent := by simp [ScannerState.currentIndent, hi]
  unfold FlowKeyRight; rw [hci]
  exact KeysFrom.of_preserved hk hst h

/-- The preprocess inside a flow collection, once the structural check has passed. -/
lemma FlowKeyRight.preprocess {s sp : ScannerState} {c : Char} {r : Option ScannerState}
    (h : FlowKeyRight s) (hin : s.inFlow = true)
    (h_pre : scanNextToken_preprocess s = .ok (some (sp, c)))
    (h_r : scanNextToken_dispatchStructural sp c = .ok r) : FlowKeyRight sp := by
  have hst : sp.simpleKeyStack = s.simpleKeyStack := preprocess_preserves_simpleKeyStack s sp c h_pre
  have hfl : sp.flowLevel = s.flowLevel :=
    L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hip : sp.currentIndent = s.currentIndent := by
    simp [ScannerState.currentIndent, L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow hin h_pre]
  intro hm
  rw [hst] at hm
  refine ⟨fun hp => ?_, fun j hj hmj hp => ?_⟩
  · rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre with ⟨-, hpos⟩ | hk
    · show sp.currentIndent < (sp.simpleKey.pos.col : Int)
      rw [hpos]; exact structural_flow_right h_r hinp
    · show sp.currentIndent < (sp.simpleKey.pos.col : Int)
      rw [hk] at hp ⊢; rw [hip]; exact (h hm).1 hp
  · show sp.currentIndent < (sp.simpleKeyStack[j].pos.col : Int)
    simp only [hst] at hj hp ⊢; rw [hip]; exact (h hm).2 j hj hmj hp

/-- **The step.**  In block context the stack is empty and the statement is vacuous; inside a flow
collection the levels stand still, a fresh key is saved at a cursor the structural check let
through, and the dispatchers only keep, clear, stack or restore keys. -/
lemma FlowKeyRight.step {s s' : ScannerState} (hok : scanNextToken s = .ok (some s'))
    (h : FlowKeyRight s) (hsz : s.simpleKeyStack.size = s.flowLevel) : FlowKeyRight s' := by
  obtain ⟨sp, c, h_pre, ⟨r, h_r⟩, h_d⟩ := step_elim hok
  have hst : sp.simpleKeyStack = s.simpleKeyStack := preprocess_preserves_simpleKeyStack s sp c h_pre
  have hfl : sp.flowLevel = s.flowLevel :=
    L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s sp c h_pre
  have hsp : KeysFrom (fun p => s'.currentIndent < (p.col : Int)) 1 sp := by
    intro hm
    rw [hst] at hm
    have hin : s.inFlow = true := by unfold ScannerState.inFlow; simp; omega
    have hinp : sp.inFlow = true := by unfold ScannerState.inFlow; simp; omega
    have hi' : s'.currentIndent = s.currentIndent := by
      simp [ScannerState.currentIndent, L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow s s' hin hok]
    have hip : sp.currentIndent = s.currentIndent := by
      simp [ScannerState.currentIndent, L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow hin h_pre]
    rw [hi']
    refine ⟨fun hp => ?_, fun j hj hmj hp => ?_⟩
    · rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre with ⟨-, hpos⟩ | hk
      · rw [hpos, ← hip]; exact structural_flow_right h_r hinp
      · rw [hk] at hp ⊢; exact (h hm).1 hp
    · simp only [hst] at hj hp ⊢; exact (h hm).2 j hj hmj hp
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact dispatchStructural_keysFrom sp c s' h_d hsp
  · have hsa' : KeysFrom (fun p => s'.currentIndent < (p.col : Int)) 1 sa := by
      rcases hsa with rfl | rfl
      · exact hsp
      · exact KeysFrom.of_preserved rfl rfl hsp
    rcases h_d with h_d | h_d | h_d
    · exact dispatchFlowIndicators_keysFrom sa c s' h_d hsa'
    · exact dispatchBlockIndicators_keysFrom sa c s' h_d hsa'
    · exact dispatchContent_keysFrom sa c s' h_d hsa'

end L4YAML.Proofs.FlowKeyRight
