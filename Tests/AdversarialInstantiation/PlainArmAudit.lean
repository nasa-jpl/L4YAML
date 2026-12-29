import Tests.AdversarialInstantiation.OwedSideTie
import Tests.AdversarialInstantiation.PlainArmCollect
import Tests.Guards.Proofs.PlainLoopFacts
/-! Item 1024: what the columns of `P1024.read` say of `Arm.At`'s `.plain` case. -/
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P1021R (sel structB)
namespace Tests.AdversarialInstantiation.P1024A
variable {i : String} {s s' p : ScannerState} {c : Char}

/-- the twin is the conjunct, both ways -/
lemma structB_iff : structB p c = true ↔ scanNextToken_dispatchStructural p c = .ok none := by
  unfold structB; split <;> simp_all
/-- every step of the plain arm is one the rows ask, not the converse -/
lemma asked_of_at (h : Arm.plain.At p c s') : sel .plain p c s' = true := P1021T.sel_of_at h (by simp)
end Tests.AdversarialInstantiation.P1024A
