/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.OpensKeyIn

/-!
# Item 1072 — `OpenStart` on one named premise, `OpenRest`

Capstone: `parse_iff_grammar`, through `Owed.start` at the two close arms.  Behind an opener the state closed
once stands over the state in front as a content step's does (`over_open`), so behind a property and behind an
indicator its start is the one items 899 and 900 gave the content arms (`over_property`, `over_indicator`).  The
rest, the stream's start or a finished node in front, is the premise `OpenRest`.  Nothing is paid here.
-/

namespace L4YAML.Tests.Guards.OpensCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)
open L4YAML.Tests.Guards.OwedStart (core core_eq head_core startAt startOff rewind_push cutAt_all indicator
  head_plain indents_of_replay)

/-- A state stands over another as a content step's does: tokens appended, the target, the flow, a node pending. -/
structure Over (s x : ScannerState) : Prop where
  toks : ∃ M, x.tokens.toList = s.tokens.toList ++ M
  target : target x = ((realToks s).dropWhile (·.val.isNodeProperty)).length
  level : x.flowLevel = s.flowLevel
  stack : x.flowStack = s.flowStack
  pending : Pending x

/-- Over a property in front, the start is the one the state in front owed (`start_behind_property`). -/
lemma over_property {i : String} {s x : ScannerState} (hX : Over s x) (hO : Owed i s)
    {h : PT} {rest : List PT} (hr : realToks s = h :: rest) (hh : h.val.isNodeProperty = true) :
    ∃ r, rewind i x = some r ∧ Cursor i r := by
  obtain ⟨M, ht⟩ := hX.toks
  have hf : finished h.val = false := by
    cases hv : h.val <;> simp [hv, YamlToken.isNodeProperty] at hh <;> rfl
  have hts : target s = ((realToks s).dropWhile (·.val.isNodeProperty)).length := by
    unfold target; simp [hr, hf]
  have hps : Pending s := by
    unfold Pending
    rw [hts, hr, List.dropWhile_cons_of_pos (by simpa using hh)]
    have := (List.dropWhile_sublist (l := rest) fun t : PT => t.val.isNodeProperty).length_le
    simp only [List.length_cons]; omega
  obtain ⟨r, hrw, hcur⟩ := hO.start hps
  obtain ⟨pre, off, rfl, hrw'⟩ := rewind_push ht (hX.target.trans hts.symm) hX.pending hrw
  refine ⟨_, hrw', ?_⟩
  have e : core (startAt i x pre off) = core (startAt i s pre off) := core_eq rfl rfl rfl rfl hX.level hX.stack
  rw [OwedStart.cursor_of_head (head_core rfl), e]
  exact (OwedStart.cursor_of_head (head_core rfl)).1 hcur

/-- Over an indicator in front, the start is the state in front (`start_behind_indicator`). -/
lemma over_indicator {i : String} {s x : ScannerState} (hX : Over s x) (path : ScanPrefix i s) (hO : Owed i s)
    {L₀ : List PT} {v : PT} {wd : Nat} (hl : s.tokens.toList = L₀ ++ [v]) (hw : indicator v.val = some wd) :
    ∃ r, rewind i x = some r ∧ Cursor i r := by
  obtain ⟨M, ht⟩ := hX.toks
  have ho : s.offset = v.pos.offset + wd :=
    (L4YAML.Proofs.StepFacts.offset_behind_indicator path hl (by rw [← OwedStepFacts.indicator_eq]; exact hw)).1
  have hv : isReal v = true ∧ v.val.isNodeProperty = false := by
    cases hvv : v.val <;> simp [indicator, hvv] at hw <;> simp [isReal, hvv, YamlToken.isNodeProperty]
  have hR : realToks s = v :: L₀.reverse.filter isReal := by simp [realToks, hl, hv.1]
  have hk : target x = (L₀.filter isReal).length + 1 := by
    rw [hX.target, hR, List.dropWhile_cons_of_neg (by simp [hv.2])]; simp
  have hcut : cutAt x.tokens.toList (target x) = L₀ ++ [v] := by
    rw [ht, hl, hk]; simpa using cutAt_all M hv.1 L₀
  have hoff : startOff x.tokens.toList (L₀ ++ [v]) v = some s.offset := by
    cases hvv : v.val <;> simp [indicator, hvv] at hw <;> subst hw <;> simp [startOff, hvv, ho]
  have hrw : rewind i x = some (startAt i x (L₀ ++ [v]) s.offset) := by
    have hp' : ¬ target x = (realToks x).length := hX.pending
    rw [OwedStart.rewind_eq]; simp [hp', hcut, hoff]
  refine ⟨_, hrw, ?_⟩
  have htok : (L₀ ++ [v]).toArray = s.tokens := by rw [← hl]
  have e : core (startAt i x (L₀ ++ [v]) s.offset) = core s :=
    core_eq htok rfl (by show (cursorOf i s.offset).2 = s.col; rw [L4YAML.Tests.Guards.CursorReplayAgreement.cursorOf_of_prefix path])
      (by unfold startAt; dsimp only; rw [htok]; exact (indents_of_replay hO.indents).symm) hX.level hX.stack
  rw [OwedStart.cursor_of_head (head_core rfl), e]
  exact (OwedStart.cursor_of_head (head_plain hl hw)).1 hO.here

/-- Behind an opener the state closed once stands over the state in front. -/
lemma over_open {a : Arm} (ho : a ∈ openers) {s s' p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') : Over s (closeTop s') := by
  obtain ⟨⟨N, hN, hNr⟩, fs, fl⟩ := front hpre
  obtain ⟨t, b, ht, hv, hs, hl⟩ : ∃ (t : PT) (b : Bool), s'.tokens.toList = (adOf p).tokens.toList ++ [t] ∧
      (t.val = .flowSequenceStart ∨ t.val = .flowMappingStart) ∧ s'.flowStack = (adOf p).flowStack.push b ∧
      s'.flowLevel = (adOf p).flowLevel + 1 := by
    simp only [openers, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> subst ha
    · exact ⟨_, true, by simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]; rfl,
        .inl rfl, by simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
        by simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]⟩
    · exact ⟨_, false, by simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]; rfl,
        .inr rfl, by simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
        by simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]⟩
  rw [fs] at hs; rw [fl] at hl; rw [hN] at ht
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := closeN_fields 1 s'
  have hr : realToks s' = t :: realToks s := by
    rw [L4YAML.Tests.Guards.OwedHere.realToks_append (List.append_assoc _ _ _ ▸ ht)]
    have : N.reverse.filter isReal = [] := List.filter_eq_nil_iff.2 fun u hu => by simp [hNr u (List.mem_reverse.1 hu)]
    have hr : isReal t = true := by rcases hv with e | e <;> simp [isReal, e]
    simp [this, hr]
  have hT : target (closeTop s') = ((realToks s).dropWhile (·.val.isNodeProperty)).length := by
    rw [show closeTop s' = closeN 1 s' from rfl, target_closed 0 s', hr]
    conv => lhs; unfold afterNode
    rcases hv with e' | e' <;> simp only [e'] <;> rfl
  refine ⟨⟨N ++ [t] ++ D, by rw [show closeTop s' = closeN 1 s' from rfl, d1, ht]; simp⟩, hT, ?_, ?_, ?_⟩
  · rw [show closeTop s' = closeN 1 s' from rfl, d5, hl]; omega
  · apply Array.toList_inj.1
    rw [show closeTop s' = closeN 1 s' from rfl, d4, hs]; simp
  · show target (closeTop s') ≠ _
    rw [hT, L4YAML.Tests.Guards.OwedHere.realToks_append (show (closeTop s').tokens.toList = s'.tokens.toList ++ D from d1), hr]
    have := (List.dropWhile_sublist (l := realToks s) fun t : PT => t.val.isNodeProperty).length_le
    simp only [List.length_append, List.length_cons]; omega

/-- **The one named premise**: the opener's start where the token in front is no property and no indicator of a
width (the stream's start, or a finished node). -/
def OpenRest : Prop := ∀ a ∈ openers, ∀ (i : String) (s s' p : ScannerState) (c : Char),
  (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s → scanNextToken s = .ok (some s') →
  scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  lastIs s (·.isNodeProperty) = false → (∀ L₀ v, s.tokens.toList = L₀ ++ [v] → indicator v.val = none) →
  ∃ s₀, rewind i (closeTop s') = some s₀ ∧ Cursor i s₀

/-- **`OpenStart` on `OpenRest`**: the split of `leaf_start_content_of`, at an opener. -/
lemma openStart_of_rest (hR : OpenRest) : OpenStart := by
  intro a ho i s s' p c m path hO h hpre ha
  have hX := over_open ho hpre ha
  cases hr : realToks s with
  | nil =>
    refine hR a ho i s s' p c m path hO h hpre ha (by simp [lastIs, hr]) fun L₀ v hl => ?_
    cases hw : indicator v.val with
    | none => rfl
    | some wd => exact absurd (head_plain (i := i) hl hw) (by
        have : isReal v = true := by cases hv : v.val <;> simp [indicator, hv] at hw <;> simp [isReal, hv]
        simp [realToks, hl, this] at hr)
  | cons t rest =>
    by_cases hp : t.val.isNodeProperty = true
    · exact over_property hX hO hr hp
    · rcases List.eq_nil_or_concat s.tokens.toList with hl | ⟨L₀, v, hl⟩
      · exact hR a ho i s s' p c m path hO h hpre ha (by simp [lastIs, hr, hp]) fun L₀ v hl' => by simp [hl] at hl'
      · rw [List.concat_eq_append] at hl
        cases hw : indicator v.val with
        | none =>
          refine hR a ho i s s' p c m path hO h hpre ha (by simp [lastIs, hr, hp]) fun L₁ v₁ hl' => ?_
          obtain ⟨-, hv⟩ := List.append_inj' (hl.symm.trans hl') rfl
          cases hv; exact hw
        | some wd => exact over_indicator hX path hO hl hw

/-- Item 1061's joint induction on `OpenRest` alone. -/
lemma owedAlong_of_openRest (hS : OwedSeed) (hR : OpenRest)
    (L : ∀ f a, payment f a = .open → (f, a) ∉ fromHere → Leaf f a) :
    ∀ i s, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s ∧ Opens i s :=
  owedAlong_of_openStart hS (openStart_of_rest hR) L

-- Axiom guard on every proved side: the standard three only, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``over_property, ``over_indicator, ``over_open, ``openStart_of_rest] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "{n}: axioms {ax}"

-- The induction: no `sorryAx`; the standard three and `native_decide` call sites inherited through the landed lemmas.
open Lean Elab Command in
run_cmd do
  let ax ← liftCoreM (collectAxioms ``owedAlong_of_openRest)
  unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
      (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
    throwError "owedAlong_of_openRest: axioms {ax}"

end L4YAML.Tests.Guards.OpensCarrier
