/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.IndentBarFalse
import Tests.Guards.Proofs.OwedLeafOrder
import Tests.Guards.Proofs.StartBehindAll

/-!
# Item 1018 — the paid leaves of the `Owed` step, each with its proof, and their count

`leaf_of_paid` proves every leaf `OwedStepSplit.payment` marks paid; `expectedLeaves` pins the count beside it, so
the paid count is pinned only where every paid leaf is proved.  The lemmas are moved from `OwedStepSplit.lean` and
`OwedLeafOrder.lean` under their names; this module is downstream of every proof of a leaf.
-/

namespace L4YAML.Tests.Guards.OwedStepSplit
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedLeafOrder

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
      · by_cases hm : a ∈ OwedStart.content
        · exact leaf_start_content_of hm (StartRestSplit.startRest_of_split (StartRestSplit.startAtStream hm)
            (StartBehindAll.startBehindNode hm)) i s s' p c m path hO h hpre ha
        · refine absurd ?_ hp
          cases a
          all_goals first
            | rfl
            | exact absurd rfl hd
            | (exfalso; apply hm; decide)
            | cases hl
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
Item 1018 moved it 4 → 5: the cursor behind a block scalar is `here_blockScalar` (item 1014).
Item 1054 moved `start` 9 → 16: the seven content cases are `startAtStream` (item 1007) and `startBehindNode`. -/
def expectedLeaves : String :=
  "leaves=72 paid=57 refuted=0 open=15 (twin-false=0) | indents=18/18 flow=18/18 here=5/18 start=16/18 | docStart=4/4 docEnd=4/4 " ++
  "directive=4/4 seqStart=3/4 seqEnd=2/4 mapStart=3/4 mapEnd=2/4 flowEntry=4/4 blockEntry=3/4 key=3/4 " ++
  "value=3/4 anchor=3/4 alias=3/4 tag=3/4 blockScalar=4/4 doubleQuoted=3/4 singleQuoted=3/4 plain=3/4"

#guard leafCount == expectedLeaves

/-- **The seven leaves item 1054 paid**, each by name, so that each has its own axiom reading below. -/
lemma paid_start_anchor : Leaf .start .anchor := leaf_of_paid _ _ (by decide)
lemma paid_start_alias : Leaf .start .alias := leaf_of_paid _ _ (by decide)
lemma paid_start_tag : Leaf .start .tag := leaf_of_paid _ _ (by decide)
lemma paid_start_blockScalar : Leaf .start .blockScalar := leaf_of_paid _ _ (by decide)
lemma paid_start_doubleQuoted : Leaf .start .doubleQuoted := leaf_of_paid _ _ (by decide)
lemma paid_start_singleQuoted : Leaf .start .singleQuoted := leaf_of_paid _ _ (by decide)
lemma paid_start_plain : Leaf .start .plain := leaf_of_paid _ _ (by decide)

end L4YAML.Tests.Guards.OwedStepSplit

namespace L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit

/-- The same from the seed and the open leaves. -/
lemma owedAlong_of_open (hS : OwedSeed) (L : ∀ f a, payment f a = .open → Leaf f a) : OwedAlong :=
  owedAlong_of hS (owedStepFree_of_open L)

end L4YAML.Tests.Guards.OwedLeafOrder

#print axioms L4YAML.Tests.Guards.OwedStepSplit.leaf_of_paid
#print axioms L4YAML.Tests.Guards.OwedStepSplit.owedStepFree_of_open
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_anchor
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_alias
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_tag
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_blockScalar
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_doubleQuoted
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_singleQuoted
#print axioms L4YAML.Tests.Guards.OwedStepSplit.paid_start_plain
#print axioms L4YAML.Tests.Guards.OwedLeafOrder.owedAlong_of_open

-- No `sorryAx`: the standard three and `native_decide` call sites inherited from the library, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``L4YAML.Tests.Guards.OwedStepSplit.leaf_of_paid, ``L4YAML.Tests.Guards.OwedStepSplit.owedStepFree_of_open,
      ``L4YAML.Tests.Guards.OwedLeafOrder.owedAlong_of_open,
      ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_anchor, ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_alias,
      ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_tag, ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_blockScalar,
      ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_doubleQuoted,
      ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_singleQuoted,
      ``L4YAML.Tests.Guards.OwedStepSplit.paid_start_plain] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
        (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
      throwError "{n}: axioms {ax}"
