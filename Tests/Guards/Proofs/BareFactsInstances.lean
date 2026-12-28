import Tests.Guards.Proofs.BareReadInstances
import Tests.Guards.Proofs.DoubleQuotedBare
import Tests.Guards.Proofs.PlainKeyShared
/-! Item 1015: which declarations instantiate `NodeWalkPrice.BareFacts`, read off the environment as
`BareReadInstances.lean` reads `BareRead`: its last conjunct reads false at `Arm.plain` (witness `a:b⏎c`), so a landed
use there would rest on a false premise.  The two quoted arms are the control.  The closure is that of
`BareReadInstances.lean` and the two modules imported here; an `example` leaves no declaration and is not counted. -/
namespace L4YAML.Tests.Guards.BareFactsInstances
open Lean L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.BareReadInstances (users)

/-- `BareFacts` at `arm`, and a declaration whose type takes `BareFacts` applied at `arm` -/
def at_ (env : Environment) (arm : Name) : Array Name × Array Name :=
  let takes := (users env fun e => e.isConstOf ``BareFacts).filter fun n =>
    n != ``BareFacts && (env.find? n).any fun ci => (ci.type.find? fun e => e.isAppOf ``BareFacts).isSome
  (users env fun e => e.isApp && e.isAppOf ``BareFacts && e.appArg!.isConstOf arm,
   users env fun e => e.isApp && e.appArg!.isConstOf arm && e.getAppFn.constName?.any takes.contains)

def reading : CoreM String := do
  let env ← getEnv
  let short := fun (ns : Array Name) => (ns.map fun n => n.replacePrefix `L4YAML.Tests.Guards .anonymous).toList
  return "\n".intercalate <| [``Arm.doubleQuoted, ``Arm.singleQuoted, ``Arm.alias, ``Arm.plain].map fun a =>
    let (x, y) := at_ env a
    s!"{a.getString!}: at the arm {short x}; through a declaration that takes it {short y}"

/--
info: doubleQuoted: at the arm [DoubleQuotedBare.bareFacts_doubleQuoted, NodeWalkPrice.hereLeaf_doubleQuoted_of]; through a declaration that takes it [DoubleQuotedBare.walk_bare_doubleQuoted, NodeWalkPrice.hereLeaf_doubleQuoted_of]
singleQuoted: at the arm [NodeWalkPrice.hereLeaf_singleQuoted_of, SingleQuotedBare.bareFacts_singleQuoted]; through a declaration that takes it [NodeWalkPrice.hereLeaf_singleQuoted_of, SingleQuotedBare.walk_bare_singleQuoted]
alias: at the arm []; through a declaration that takes it []
plain: at the arm []; through a declaration that takes it []
-/
#guard_msgs in run_cmd Elab.Command.liftCoreM do logInfo (← reading)

end L4YAML.Tests.Guards.BareFactsInstances
