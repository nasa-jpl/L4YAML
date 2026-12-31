import Tests.AdversarialInstantiation.PlainPieceTie
import Tests.Guards.Proofs.PlainGlue
/-! Item 1029: `P1023H.PlainHeadAt` and `P1023H.MarkerFreeAt`, proved as conclusions of `Arm.plain.At` at every state
of a scan prefix.  The head is `canStartPlainScalarBool`'s (the content dispatcher); no marker is the structural
conjunct's.  Neither reads the flow level. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf corr_of_prefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PlainKeyShared L4YAML.Tests.Guards.PlainLoopFacts
open Tests.AdversarialInstantiation.P1023H
namespace Tests.AdversarialInstantiation.P1029P
variable {i : String} {s s' p : ScannerState} {c : Char}
export L4YAML.Tests.Guards.PlainGlue (plain_land plainP_of_start plainHeadAt structural_at_marker markerFreeAt)

/-- **`PlainHeadAt` outside flow** (the ruled scope): the flow level is the state's in front of the preprocess -/
lemma plainHeadAt_outside_flow (path : ScanPrefix i s) (_ : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') : PlainHead i s :=
  plainHeadAt i s p c s' path hpre hat

/-- both, used at the plain arm of `step_arm`'s output -/
example (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s')) :
    ∃ p c a, scanNextToken_preprocess s = .ok (some (p, c)) ∧ Arm.At a p c s' ∧
      (a = .plain → PlainHead i s ∧ MarkerFree i s) := by
  obtain ⟨p, c, a, hp, ha⟩ := step_arm h
  exact ⟨p, c, a, hp, ha, fun e => by
    subst e; exact ⟨plainHeadAt i s p c s' path hp ha, markerFreeAt i s p c s' path hp ha⟩⟩
/-- the ruled scope, at the same place -/
example (path : ScanPrefix i s) (hf : s.flowLevel = 0) (h : scanNextToken s = .ok (some s')) :
    ∃ p c a, scanNextToken_preprocess s = .ok (some (p, c)) ∧ Arm.At a p c s' ∧ (a = .plain → PlainHead i s) := by
  obtain ⟨p, c, a, hp, ha⟩ := step_arm h
  exact ⟨p, c, a, hp, ha, fun e => by subst e; exact plainHeadAt_outside_flow path hf hp ha⟩

/-- the axioms of every lemma of this file: the standard three, no `native_decide` site inherited -/
def lemmas : List Lean.Name := [``plain_land, ``plainP_of_start, ``plainHeadAt, ``plainHeadAt_outside_flow,
  ``structural_at_marker, ``markerFreeAt]
run_cmd Lean.Elab.Command.liftCoreM do
  for n in lemmas do
    let ax ← Lean.collectAxioms n
    unless ax.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{n} depends on {ax}"
end Tests.AdversarialInstantiation.P1029P
