import Tests.AdversarialInstantiation.OwedSideTie
import Tests.AdversarialInstantiation.PlainArmCollect
import Tests.Guards.Proofs.OwedStart
import Tests.Guards.Proofs.PlainKeyShared
import Tests.Guards.Proofs.PlainLoopFacts
import Lean
/-! Item 1024: what the columns of `P1024.read` say of `Arm.At`'s `.plain` case, and that a caller holding
`Arm.plain.At` now supplies the structural hypothesis of `end_no_entry_r`. -/
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.NodeWalkPrice
open L4YAML.Tests.Guards.PlainSidesCorrected L4YAML.Tests.Guards.PlainLoopFacts
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Tests.AdversarialInstantiation.P1021R (sel structB)
namespace Tests.AdversarialInstantiation.P1024A
variable {i : String} {s s' p : ScannerState} {c : Char}

/-- the twin is the conjunct, both ways -/
lemma structB_iff : structB p c = true ↔ scanNextToken_dispatchStructural p c = .ok none := by
  unfold structB; split <;> simp_all
/-- every step of the plain arm is one the rows ask, not the converse -/
lemma asked_of_at (h : Arm.plain.At p c s') : sel .plain p c s' = true := P1021T.sel_of_at h (by simp)
/-- the column holds wherever the restated arm does -/
lemma structB_of_at (h : Arm.plain.At p c s') : structB p c = true := structB_iff.2 h.1

/-! The bare and the property walk of `here × plain` hold `path`, `hk`, `hpre` and `ha`; the structural hypothesis is
`ha.1`, and the line alone stays the caller's. -/
example (path : ScanPrefix i s) (hk : Front.bare.At s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : Arm.plain.At p c s') (hline : s'.line = p.line) : EndNoEntry i s s' :=
  end_no_entry_r path hk.1 hpre ha p c hpre ha.1 hline
example (path : ScanPrefix i s) (hk : Front.prop.At s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : Arm.plain.At p c s') (hline : s'.line = p.line) : EndNoEntry i s s' :=
  end_no_entry_r path hk.1 hpre ha p c hpre ha.1 hline

-- every declaration whose statement or proof the restatement changed, and the lemmas above
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let clean := [``Arm.At, ``content_elim, ``step_arm, ``OwedHere.flowExplicitOpen_step, ``OwedStart.content_step,
    ``plain_at, ``stays_on_line, ``structB_iff, ``asked_of_at, ``structB_of_at]
  let lib := [``PlainKeyShared.plain_shared, ``end_no_entry]
  let l ← (clean ++ lib).mapM fun n => do return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
  unless (l.drop 1).all (fun (n, _) => env.find? n matches some (.thmInfo _)) do
    throwError "item 1024: a lemma is not a lemma"
  unless (l.take clean.length).all (fun (_, ax) => ax.all std.contains) do
    throwError "item 1024: a declaration depends on an axiom outside the standard three"
  unless (l.drop clean.length).all (fun (_, ax) => ax.all fun a => std.contains a ||
      ((a.toString.splitOn "L4YAML.Proofs.").length > 1 && (a.toString.splitOn "._native.native_decide.").length > 1)) do
    throwError "item 1024: a lemma depends on an axiom outside the standard three and the library's `native_decide`s"
end Tests.AdversarialInstantiation.P1024A
