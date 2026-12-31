/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.OpensFrames

/-!
# Item 1069 — `KeepTokens`, the second named premise of item 1061, proved

Capstone: `parse_iff_grammar`, through `Owed.start` at the two close arms.  A step that is no bracket keeps the
tokens in front of the live key's slot, the brackets, and the flow.  The keys and the bracket values are the
library's `FlowReplay.Kept` (stated once there, `Keep` derived from it); the old slots token by token are the
landed `Pre`, `Disp` and `KeysOK`.  `owedAlong_of_keyIn` is item 1061's joint induction on one premise fewer:
`KeyInAlong` and `OpenStart` remain.  Nothing is paid here.
-/

namespace L4YAML.Tests.Guards.OpensCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf bundle_of_prefix corr_of_prefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf liveKeys)
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.FlowReplay L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers

/-! ## B1.1 the keys and the brackets, from the library's `Kept` -/

/-- A step that is no bracket is `Kept`: preprocessing, the directive gate, then its arm. -/
lemma kt_step {a : Arm} (ho : a ∉ openers) (hc : a ∉ closers) {s s' p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') : Kept s s' := by
  have h0 := Kept_preprocess s p c hpre
  have had : Kept p (adOf p) := by
    unfold adOf; split
    · exact Kept.ofTokens _ _ rfl (keyEq_ok rfl) rfl
    · exact Kept.refl _
  have hcon : ∀ c, scanNextToken_dispatchContent (adOf p) c = .ok s' → Kept s s' := fun c h =>
    h0.trans (had.trans (Kept_dispatchContent _ c s' h))
  cases a
  case seqStart | mapStart => exact absurd (by simp [openers]) ho
  case seqEnd | mapEnd => exact absurd (by simp [closers]) hc
  case docStart => obtain ⟨-, -, rfl⟩ := ha; exact h0.trans (Kept_scanDocumentStart p)
  case docEnd => exact h0.trans (Kept_scanDocumentEnd p s' ha)
  case directive => exact h0.trans (Kept_scanDirective p s' ha)
  case flowEntry =>
    exact h0.trans (had.trans (Kept.same _ s' [.flowEntry] (L4YAML.Proofs.DocStartLiveInv.scanFlowEntry_vals _ _ ha) (by simp [isBracket])
      (keyCleared_ok (scanFlowEntry_clears_simpleKey _ _ ha)) (scanFlowEntry_preserves_simpleKeyStack _ _ ha)))
  case blockEntry => exact h0.trans (had.trans (Kept_scanBlockEntry _ s' ha.2))
  case key => exact h0.trans (had.trans (Kept_scanKey _ s' ha.2))
  case value => exact h0.trans (had.trans (Kept_scanValue _ s' ha.2))
  case plain => exact hcon c ha.2.2
  all_goals exact hcon c ha.2

/-! ## B1.2 the old slots, token by token -/

/-- A step is one dispatcher behind preprocessing (`stepFacts`' own derivation, which discards it). -/
lemma disp_step {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    (∃ n, Pre s p n) ∧ Disp p s' := by
  obtain ⟨p', c', hpre', harm⟩ := step_arms h
  rw [hpre] at hpre'; cases hpre'
  refine ⟨pre_of hpre (fun t ht hp => prop_last path ht hp), ?_⟩
  have hb := bundle_of_prefix path
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨spp, hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  have hfl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre
  have hpk' : (adOf p).peek? = some c := by
    have : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
    rw [this]; exact preprocess_peek_eq s p c hpre
  rcases harm with hs | hf | hbk | ⟨-, hc⟩
  · rcases structural_elim hs with ⟨hnf, hat, rfl⟩ | he | hd
    · have hz : s.flowLevel = 0 := by simpa [ScannerState.inFlow, hfl] using hnf
      have hsync := L4YAML.Proofs.FlowSync.FlowSync_preprocess s p c hpre hb.saved.2
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [hsync.2, ← hsync.1, hfl, hz]
      exact disp_docStart (docStart_line hcp hat (L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simp [ScannerState.inFlow, hz]) hpre)) hst
    · exact disp_docEnd he
    · exact disp_directive hd
  · exact disp_ad (disp_flow hf)
  · refine disp_ad ?_
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hbk with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact disp_ad (disp_content hc)

/-- The tokens in front of the live key's slot (in front of the end, with no live key) are kept, and so is
every bracket. -/
lemma slots {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    (∃ j, s'.tokens.toList.take j = s.tokens.toList.take j ∧
      (j = s.tokens.size ∨ (s.simpleKey.possible = true ∧ j = s.simpleKey.tokenIndex))) ∧
    ∀ (j : Nat) (t : PT), s.tokens[j]? = some t → br t = true → s'.tokens[j]? = some t := by
  obtain ⟨⟨n, hP⟩, hD⟩ := disp_step path h hpre
  have hk := keysOK_of_prefix path
  have hlive : s.simpleKey.possible = true → s.simpleKey ∈ liveKeys s := fun hp => by simp [liveKeys, hp]
  -- a slot of `s` the step rewrote is one of the live key's two
  have hold : ∀ j, j < s.tokens.size → s'.tokens[j]? = s.tokens[j]? ∨
      (s.simpleKey.possible = true ∧ (j = s.simpleKey.tokenIndex ∨ j = s.simpleKey.tokenIndex + 1)) := fun j hj => by
    have hjp : j < p.tokens.size := by
      have := hP.old j hj
      rw [Array.getElem?_eq_getElem hj] at this
      exact Nat.lt_of_not_le fun hn => by rw [Array.getElem?_eq_none hn] at this; cases this
    have hkey : p.simpleKey.possible = true → (j = p.simpleKey.tokenIndex ∨ j = p.simpleKey.tokenIndex + 1) →
        s.simpleKey.possible = true ∧ (j = s.simpleKey.tokenIndex ∨ j = s.simpleKey.tokenIndex + 1) := fun hpp e => by
      rcases hP.key with ⟨-, hk⟩ | hF
      · rw [hk] at hpp e; exact ⟨hpp, e⟩
      · have := hF.idx; omega
    rcases hD.old j hjp with e | ⟨hpp, v, -, ⟨-, e⟩ | ⟨-, e, -⟩⟩
    · exact .inl (e.trans (hP.old j hj))
    · exact .inr (hkey hpp (.inr e))
    · exact .inr (hkey hpp (.inl e))
  refine ⟨?_, fun j t ht hb => ?_⟩
  · by_cases hp : s.simpleKey.possible = true
    · refine ⟨s.simpleKey.tokenIndex, List.ext_getElem? fun j => ?_, .inr ⟨hp, rfl⟩⟩
      have := (hk _ (hlive hp)).1
      simp only [List.getElem?_take]
      split
      · rename_i hj
        rcases hold j (by omega) with e | ⟨-, e⟩
        · simpa using e
        · omega
      · rfl
    · refine ⟨s.tokens.size, List.ext_getElem? fun j => ?_, .inl rfl⟩
      simp only [List.getElem?_take]
      split
      · rename_i hj
        rcases hold j hj with e | ⟨hp', -⟩
        · simpa using e
        · exact absurd hp' hp
      · rfl
  · have hj : j < s.tokens.size := by
      exact Nat.lt_of_not_le fun hn => by rw [Array.getElem?_eq_none hn] at ht; cases ht
    rcases hold j hj with e | ⟨hp, e⟩
    · rw [e, ht]
    · obtain ⟨t', ht', hv, -⟩ := (hk _ (hlive hp)).2 j e
      rw [ht] at ht'; cases ht'
      simp [br, isBracket, hv] at hb

/-! ## B1.3 the flow, and the brackets as a list -/

/-- The flow is kept (the stack is the replay of the tokens, which `Kept` does not move). -/
lemma flow_kept {i : String} {s s' : ScannerState} (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hT : Kept s s') : s'.flowStack = s.flowStack ∧ s'.flowLevel = s.flowLevel := by
  have hI := flowInv_of_prefix path
  have hI' := FlowInv_scanNextToken s s' hI h
  have he : s'.flowStack = s.flowStack := by
    apply Array.toList_inj.1
    rw [hI'.1.1, hI.1.1, flowReplay_eq, flowReplay_eq, (hT.keep hI.2.1).2]
  exact ⟨he, by rw [hI'.1.2, hI.1.2, he]⟩

/-- Two token lists with the same brackets at the same slots have the same brackets. -/
lemma br_congr : ∀ (A B : List PT), (∀ (j : Nat) (t : PT), br t = true → (A[j]? = some t ↔ B[j]? = some t)) →
    A.filter br = B.filter br
  | [], B, h => by
    refine (List.filter_eq_nil_iff.2 fun t ht hb' => ?_).symm
    have hb : br t = true := by cases h' : br t <;> simp_all
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
    simpa using (h j t hb).2 hj
  | a :: A, [], h => by
    refine List.filter_eq_nil_iff.2 fun t ht hb' => ?_
    have hb : br t = true := by cases h' : br t <;> simp_all
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
    simpa using (h j t hb).1 hj
  | a :: A, b :: B, h => by
    have ih := br_congr A B (fun j t hb => by simpa using h (j + 1) t hb)
    cases ha : br a <;> cases hb : br b
    · simp [ha, hb, ih]
    · have := (h 0 b hb).2 (by simp); simp at this; subst this; rw [ha] at hb; cases hb
    · have := (h 0 a ha).1 (by simp); simp at this; subst this; rw [ha] at hb; cases hb
    · have := (h 0 a ha).1 (by simp); simp at this; subst this; simp [ha, ih]

/-- The same brackets at the same slots across a step that is no bracket. -/
lemma br_slots {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hT : Kept s s') (j : Nat) (t : PT) (hb : br t = true) : s'.tokens[j]? = some t ↔ s.tokens[j]? = some t := by
  refine ⟨fun ht => ?_, fun ht => (slots path h hpre).2 j t ht hb⟩
  have h1 := hT.brk j t.val (by simp [vals, toks, ht]) hb
  obtain ⟨t₀, h0, hv⟩ : ∃ t₀ : PT, s.tokens[j]? = some t₀ ∧ t₀.val = t.val := by
    simpa [vals, toks] using h1
  have := (slots path h hpre).2 j t₀ h0 (by rw [br, hv]; exact hb)
  rw [ht] at this; cases this; exact h0

/-- **`KeepTokens`**, the second named premise of item 1061. -/
lemma keepTokens : KeepTokens := fun a ho hc i s s' p c path h hpre ha => by
  have hT := kt_step ho hc hpre ha
  obtain ⟨j, h1, h2⟩ := (slots path h hpre).1
  exact ⟨j, h1, h2, br_congr _ _ (fun j t hb => by simpa using br_slots path h hpre hT j t hb), flow_kept path h hT⟩

/-- Item 1061's joint induction with `KeepTokens` discharged: `KeyInAlong` and `OpenStart` remain. -/
lemma owedAlong_of_keyIn (hS : OwedSeed) (hK : KeyInAlong) (hOp : OpenStart)
    (L : ∀ f a, payment f a = .open → (f, a) ∉ fromHere → Leaf f a) :
    ∀ i s, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s ∧ Opens i s :=
  owedAlong_of_carried hS hK keepTokens hOp L

-- Axiom guard on every proved side: the standard three only, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``kt_step, ``flow_kept, ``br_congr,
      ``L4YAML.Proofs.FlowReplay.Kept.refl, ``L4YAML.Proofs.FlowReplay.Kept.trans,
      ``L4YAML.Proofs.FlowReplay.Kept.append, ``L4YAML.Proofs.FlowReplay.Kept.same,
      ``L4YAML.Proofs.FlowReplay.Kept_preprocess, ``L4YAML.Proofs.FlowReplay.Kept_saveSimpleKey,
      ``L4YAML.Proofs.FlowReplay.Kept_scanValuePrepare, ``L4YAML.Proofs.FlowReplay.Kept_scanValue,
      ``L4YAML.Proofs.FlowReplay.Kept_dispatchContent] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "{n}: axioms {ax}"

-- The sides on the landed `Disp` and the joint induction: no `sorryAx`; the standard three and `native_decide`
-- call sites inherited through the landed `disp_*` lemmas and `leaf_of_paid`.
open Lean Elab Command in
run_cmd do
  for n in [``disp_step, ``slots, ``br_slots, ``keepTokens, ``owedAlong_of_keyIn] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
        (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
      throwError "{n}: axioms {ax}"

end L4YAML.Tests.Guards.OpensCarrier
