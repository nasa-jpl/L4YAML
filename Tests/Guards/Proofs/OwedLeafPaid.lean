/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.IndentBarFalse
import Tests.Guards.Proofs.OwedLeafOrder

/-!
# Item 1018 — the paid leaves of the `Owed` step, each with its proof, and their count

`leaf_of_paid` proves every leaf `OwedStepSplit.payment` marks paid; `expectedLeaves` pins the count beside it, so
the paid count is pinned only where every paid leaf is proved.  The lemmas are moved from `OwedStepSplit.lean` and
`OwedLeafOrder.lean` under their names; this module is downstream of every proof of a leaf.
-/

namespace L4YAML.Tests.Guards.OwedStepSplit
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement

/-- **Every leaf marked paid is proved.** -/
lemma leaf_of_paid (f : Field) (a : Arm) (hp : payment f a ≠ .open) : Leaf f a := by
  intro i s s' p c m path hO h hpre ha
  have path' : ScanPrefix i s' := .step path h
  cases f with
  | indents => exact owed_indent path'
  | flow => exact owed_flow path'
  | here =>
    cases a <;> first
      | exact absurd rfl hp
      | exact OwedHere.cursor_marker m path h hpre ha.1 (.inl ha.2)
      | (obtain ⟨hat, hnf⟩ := OwedHere.docEnd_boundary h hpre ha
         exact OwedHere.cursor_marker m path h hpre hnf (.inr ⟨hat, ha⟩))
      | exact OwedHere.cursor_flowEntry path hO h hpre ha
      | exact OwedHere.cursor_directive m path hO.here h hpre ha
      | exact ScalarReadSkeleton.here_blockScalar i s s' p c m path hO h hpre ha
  | start =>
    cases hl : a.last with
    | none =>
      by_cases hd : a = .directive
      · subst hd; exact start_directive i s s' p c m path hO h hpre ha
      · exact absurd (by cases a <;> first | rfl | exact absurd rfl hd | cases hl) hp
    | some v =>
      obtain ⟨l, hv⟩ := arm_last ha hl
      refine fun hpend => absurd hpend (not_pending_of_last hv ?_ ?_ ?_) <;>
        cases a <;> simp only [Arm.last, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;> rfl

/-- **The split over the open leaves only.** -/
lemma owedStepFree_of_open (L : ∀ f a, payment f a = .open → Leaf f a) : OwedStepFree :=
  owedStepFree_of_leaves fun f a =>
    if h : payment f a = .open then L f a h else leaf_of_paid f a h

/-- The count: `leaf_of_paid` proves every leaf `payment` marks paid, and `owedStepFree_of_open` takes
the rest as hypotheses, so a leaf moves from open to paid here only with its proof.  The premise-free
step is neither proved nor refuted: no unpaid leaf is refuted by a lemma, and the twin reads none false on its rows.
Item 895 moved `here` 0 → 3: the cursor behind `---` and `...` is `cursor_marker`, behind `,` `cursor_flowEntry`.
Item 952 moved it 3 → 4: the cursor behind a directive is `cursor_directive`.
Item 1018 moved it 4 → 5: the cursor behind a block scalar is `here_blockScalar` (item 1014). -/
def expectedLeaves : String :=
  "leaves=72 paid=50 refuted=0 open=22 (twin-false=0) | indents=18/18 flow=18/18 here=5/18 start=9/18 | docStart=4/4 docEnd=4/4 " ++
  "directive=4/4 seqStart=3/4 seqEnd=2/4 mapStart=3/4 mapEnd=2/4 flowEntry=4/4 blockEntry=3/4 key=3/4 " ++
  "value=3/4 anchor=2/4 alias=2/4 tag=2/4 blockScalar=3/4 doubleQuoted=2/4 singleQuoted=2/4 plain=2/4"

#guard leafCount == expectedLeaves

end L4YAML.Tests.Guards.OwedStepSplit

namespace L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit

/-- The same from the seed and the open leaves. -/
lemma owedAlong_of_open (hS : OwedSeed) (L : ∀ f a, payment f a = .open → Leaf f a) : OwedAlong :=
  owedAlong_of hS (owedStepFree_of_open L)

end L4YAML.Tests.Guards.OwedLeafOrder

#print axioms L4YAML.Tests.Guards.OwedStepSplit.leaf_of_paid
#print axioms L4YAML.Tests.Guards.OwedStepSplit.owedStepFree_of_open
#print axioms L4YAML.Tests.Guards.OwedLeafOrder.owedAlong_of_open

-- No `sorryAx`: the standard three and `native_decide` call sites inherited from the library, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``L4YAML.Tests.Guards.OwedStepSplit.leaf_of_paid, ``L4YAML.Tests.Guards.OwedStepSplit.owedStepFree_of_open,
      ``L4YAML.Tests.Guards.OwedLeafOrder.owedAlong_of_open] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
        (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
      throwError "{n}: axioms {ax}"
