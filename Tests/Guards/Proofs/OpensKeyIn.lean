/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.OpensKeepTokens

/-!
# Item 1070 — `KeyInAlong`, the first named premise of item 1061, proved

Capstone: `parse_iff_grammar`, through `Owed.start` at the two close arms.  Along a scan the saved keys stand
inside their collections.  A step that is no bracket keeps `KeyIn` by the library's `Kept` and item 1069's
`br_slots`; an opener pushes the live key under one more opener, a closer restores the innermost stacked key
behind one more closer.  `owedAlong_of_openStart` is item 1061's joint induction on `OpenStart` alone.
Nothing is paid here.
-/

namespace L4YAML.Tests.Guards.OpensCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Proofs.FlowReplay L4YAML.Proofs.DirectiveRuns

lemma br_real (t : PT) (h : br t = true) : isReal t = true := by
  cases hv : t.val <;> simp_all [br, isBracket, isReal]

/-- The walk from a slot reads the brackets from that slot on. -/
lemma walk_from (s : ScannerState) (n d : Nat) :
    walk (realFrom s n) d = walk (((s.tokens.toList.drop n).filter br).reverse) d := by
  rw [← walk_br (realFrom s n), realFrom, ← List.filter_reverse, ← List.filter_reverse, List.filter_filter]
  congr 2; funext t; cases hb : br t <;> simp [br_real, hb]

/-- `KeyIn` across two states with the same brackets at the same slots and `Kept` keys. -/
lemma keyIn_kept {s s' : ScannerState} (hT : Kept s s')
    (hb : ∀ (j : Nat) (t : PT), br t = true → (s'.tokens[j]? = some t ↔ s.tokens[j]? = some t)) (hK : KeyIn s) :
    KeyIn s' := by
  have hw : ∀ n d, walk (realFrom s' n) d = walk (realFrom s n) d := fun n d => by
    rw [walk_from, walk_from, br_congr (s'.tokens.toList.drop n) (s.tokens.toList.drop n)
      (fun j t ht => by simpa using hb (n + j) t ht)]
  refine ⟨fun hp => ?_, fun j k hj hp => ?_⟩
  · rcases hT.key hp with ⟨hp0, e⟩ | hge
    · rw [e, hw]; exact hK.1 hp0
    · rw [hw, realFrom, List.drop_eq_nil_of_le (by simpa using hge)]; simp [walk]
  · rw [hw]; exact hK.2 j k (hT.stack ▸ hj) hp

/-- The old brackets kept slot by slot give the same brackets at the same slots. -/
lemma br_iff {s s' : ScannerState} (hT : Kept s s')
    (hold : ∀ (j : Nat) (t : PT), s.tokens[j]? = some t → s'.tokens[j]? = some t) (j : Nat) (t : PT)
    (hb : br t = true) : s'.tokens[j]? = some t ↔ s.tokens[j]? = some t := by
  refine ⟨fun ht => ?_, hold j t⟩
  obtain ⟨t₀, h0, -⟩ : ∃ t₀ : PT, s.tokens[j]? = some t₀ ∧ t₀.val = t.val := by
    simpa [vals, toks] using hT.brk j t.val (by simp [vals, toks, ht]) hb
  have := hold j t₀ h0
  rw [ht] at this; cases this; exact h0

/-- One real token pushed: the walk from a slot reads it first. -/
lemma realFrom_push {q s' : ScannerState} {t : PT} (ht : s'.tokens = q.tokens.push t) (hr : isReal t = true)
    (n : Nat) : realFrom s' n = [] ∨ realFrom s' n = t :: realFrom q n := by
  by_cases hn : n ≤ q.tokens.size
  · right
    have hn' : n ≤ q.tokens.toList.length := by simpa using hn
    simp [realFrom, ht, List.drop_append_of_le_length hn', List.filter_append, hr]
  · left
    have hn' : (q.tokens.toList ++ [t]).length ≤ n := by simp; omega
    simp [realFrom, ht, List.drop_eq_nil_of_le hn']

/-- An opener pushes the live key under one more opener. -/
lemma keyIn_open {q s' : ScannerState} (h : s' = scanFlowSequenceStart q ∨ s' = scanFlowMappingStart q)
    (hK : KeyIn q) : KeyIn s' := by
  obtain ⟨t, ht, hv, hp, hst⟩ : ∃ t : PT, s'.tokens = q.tokens.push t ∧
      (t.val = .flowSequenceStart ∨ t.val = .flowMappingStart) ∧ s'.simpleKey.possible = false ∧
      s'.simpleKeyStack = q.simpleKeyStack.push q.simpleKey := by
    rcases h with rfl | rfl
    · exact ⟨_, (by simp only [scanFlowSequenceStart, L4YAML.Proofs.ScannerFlowCollection.advance_tokens, ScannerState.emit]; rfl), .inl rfl,
        L4YAML.Proofs.ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared q, L4YAML.Proofs.ScannerCorrectness.scanFlowSequenceStart_stack_pushed q⟩
    · exact ⟨_, (by simp only [scanFlowMappingStart, L4YAML.Proofs.ScannerFlowCollection.advance_tokens, ScannerState.emit]; rfl), .inr rfl,
        L4YAML.Proofs.ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared q, L4YAML.Proofs.ScannerCorrectness.scanFlowMappingStart_stack_pushed q⟩
  have hr : isReal t = true := by rcases hv with hv | hv <;> simp [isReal, hv]
  have hw : ∀ n d, walk (realFrom q n) (d + 1) ≠ none → walk (realFrom s' n) (d + 2) ≠ none := fun n d hq => by
    rcases realFrom_push ht hr n with e | e
    · simp [e, walk]
    · rw [e]; rcases hv with hv | hv <;> simpa [walk, hv] using hq
  refine ⟨fun h => (by rw [hp] at h; cases h), fun j k hj hk => ?_⟩
  rw [hst] at hj
  match j, hj with
  | 0, hj =>
    obtain rfl : q.simpleKey = k := by simpa using hj
    exact hw _ 0 (hK.1 hk)
  | j + 1, hj => exact hw _ (j + 1) (hK.2 j k (by simpa using hj) hk)

/-- A closer restores the innermost stacked key behind one more closer. -/
lemma keyIn_close {q s' : ScannerState} (h : s' = scanFlowSequenceEnd q ∨ s' = scanFlowMappingEnd q)
    (hK : KeyIn q) : KeyIn s' := by
  obtain ⟨t, ht, hv, hp, hst⟩ : ∃ t : PT, s'.tokens = q.tokens.push t ∧
      (t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd) ∧ s'.simpleKey = q.simpleKeyStack.back?.getD {} ∧
      s'.simpleKeyStack = q.simpleKeyStack.pop := by
    rcases h with rfl | rfl
    · exact ⟨_, (by simp only [scanFlowSequenceEnd, L4YAML.Proofs.ScannerFlowCollection.advance_tokens, ScannerState.emit]; rfl), .inl rfl,
        L4YAML.Proofs.ScannerCorrectness.scanFlowSequenceEnd_simpleKey_restored q, L4YAML.Proofs.ScannerCorrectness.scanFlowSequenceEnd_stack_popped q⟩
    · exact ⟨_, (by simp only [scanFlowMappingEnd, L4YAML.Proofs.ScannerFlowCollection.advance_tokens, ScannerState.emit]; rfl), .inr rfl,
        L4YAML.Proofs.ScannerCorrectness.scanFlowMappingEnd_simpleKey_restored q, L4YAML.Proofs.ScannerCorrectness.scanFlowMappingEnd_stack_popped q⟩
  have hr : isReal t = true := by rcases hv with hv | hv <;> simp [isReal, hv]
  have hw : ∀ n d, walk (realFrom q n) (d + 1) ≠ none → walk (realFrom s' n) d ≠ none := fun n d hq => by
    rcases realFrom_push ht hr n with e | e
    · simp [e, walk]
    · rw [e]; rcases hv with hv | hv <;> simpa [walk, hv] using hq
  refine ⟨fun h => ?_, fun j k hj hk => ?_⟩
  · rw [hp] at h ⊢
    cases hb : q.simpleKeyStack.back? with
    | none => rw [hb] at h; cases h
    | some k =>
      rw [hb] at h
      exact hw _ 1 (hK.2 0 k (by rw [← List.head?_eq_getElem?, List.head?_reverse]; simpa [Array.back?, List.getLast?_eq_getElem?] using hb) h)
  · rw [hst] at hj
    exact hw _ (j + 2) (hK.2 (j + 1) k (by rw [← List.getElem?_tail, List.tail_reverse]; simpa using hj) hk)

lemma keyIn_seed (i : String) : KeyIn (scanSeed i) := by
  have h1 : (scanSeed i).simpleKey.possible = false ∧ (scanSeed i).simpleKeyStack = #[] := by
    unfold scanSeed
    split <;> simp [ScannerState.consumeBOM, L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKey,
      L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKeyStack, ScannerState.mk', ScannerState.emit]
  exact ⟨fun h => (by rw [h1.1] at h; cases h), fun j k hj _ => (by rw [h1.2] at hj; simp at hj)⟩

/-- **`KeyInAlong`**, the first named premise of item 1061. -/
lemma keyInAlong : KeyInAlong := fun i s path => by
  induction path with
  | seed => exact keyIn_seed i
  | @step s₀ s₁ q h ih =>
    obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
    have hq : KeyIn (adOf p) := by
      have hT : Kept s₀ (adOf p) := (Kept_preprocess _ p c hpre).trans (by
        unfold adOf; split
        · exact Kept.ofTokens _ _ rfl (keyEq_ok rfl) rfl
        · exact Kept.refl _)
      obtain ⟨n, hP⟩ := (disp_step q h hpre).1
      refine keyIn_kept hT (br_iff hT fun j t ht => ?_) ih
      have hj : j < s₀.tokens.size := Nat.lt_of_not_le fun hn => by rw [Array.getElem?_eq_none hn] at ht; cases ht
      have he : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
      rw [he, hP.old j hj, ht]
    by_cases ho : a ∈ openers
    · refine keyIn_open ?_ hq
      cases a <;> simp [openers] at ho
      · exact .inl ha
      · exact .inr ha
    by_cases hc : a ∈ closers
    · refine keyIn_close ?_ hq
      cases a <;> simp [closers] at hc
      · exact .inl ha
      · exact .inr ha
    have hT := kt_step ho hc hpre ha
    exact keyIn_kept hT (br_slots q h hpre hT) ih

/-- Item 1061's joint induction with `KeyInAlong` and `KeepTokens` discharged: `OpenStart` remains. -/
lemma owedAlong_of_openStart (hS : OwedSeed) (hOp : OpenStart)
    (L : ∀ f a, payment f a = .open → (f, a) ∉ fromHere → Leaf f a) :
    ∀ i s, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s ∧ Opens i s :=
  owedAlong_of_keyIn hS keyInAlong hOp L

-- Axiom guard on every proved side: the standard three only, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``br_real, ``walk_from, ``keyIn_kept, ``br_iff, ``realFrom_push, ``keyIn_open, ``keyIn_close,
      ``keyIn_seed] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "{n}: axioms {ax}"

-- The induction: no `sorryAx`; the standard three and `native_decide` call sites inherited through the landed
-- `disp_*` lemmas and `leaf_of_paid`.
open Lean Elab Command in
run_cmd do
  for n in [``keyInAlong, ``owedAlong_of_openStart] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
        (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
      throwError "{n}: axioms {ax}"

end L4YAML.Tests.Guards.OpensCarrier
