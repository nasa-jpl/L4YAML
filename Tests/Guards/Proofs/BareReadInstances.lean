import Tests.Guards.Proofs.PlainSidesSkeleton
import Tests.Guards.Proofs.SingleQuotedBare
import Tests.Guards.Proofs.HeadPeelBare
import Tests.Guards.Proofs.TailPeel
import Tests.Guards.Proofs.PropScanFacts
import Tests.Guards.Proofs.QuotedPropPrice
import Tests.Guards.Proofs.ScalarReadBare
/-! Which declarations instantiate `NodeWalkPrice.BareRead`, read off the environment: its key half reads false at
`Arm.plain` (witness `a:{`), so a landed use there would rest on a false premise.  Two ways in are counted: `BareRead`
itself applied to an arm, and a declaration that takes `BareRead a` applied at an arm.  The two quoted arms are the
control: the walk must find them.  Every module of `Tests/Guards` that imports
`NodeWalkPrice` is in the closure here; an `example` leaves no declaration and is not counted. -/
namespace L4YAML.Tests.Guards.BareReadInstances
open Lean L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.OwedStepSplit

/-- the declarations of the `Tests` modules whose type or value meets `p` -/
def users (env : Environment) (p : Expr → Bool) : Array Name :=
  (env.constants.map₁.fold (init := #[]) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | some ix =>
      if (`Tests).isPrefixOf env.header.moduleNames[ix.toNat]! &&
          ((ci.type.find? p).isSome || (ci.value? (allowOpaque := true)).any fun v => (v.find? p).isSome)
      then acc.push n else acc
    | none => acc).qsort Name.lt

/-- `BareRead` at `arm`, and a declaration whose type takes `BareRead` applied at `arm` -/
def at_ (env : Environment) (arm : Name) : Array Name × Array Name :=
  let takes := (users env fun e => e.isConstOf ``BareRead).filter fun n =>
    n != ``BareRead && (env.find? n).any fun ci => (ci.type.find? fun e => e.isAppOf ``BareRead).isSome
  (users env fun e => e.isApp && e.isAppOf ``BareRead && e.appArg!.isConstOf arm,
   users env fun e => e.isApp && e.appArg!.isConstOf arm && e.getAppFn.constName?.any takes.contains)

def reading : CoreM String := do
  let env ← getEnv
  let short := fun (ns : Array Name) => (ns.map fun n => n.replacePrefix `L4YAML.Tests.Guards .anonymous).toList
  return "\n".intercalate <| [``Arm.doubleQuoted, ``Arm.singleQuoted, ``Arm.alias, ``Arm.plain].map fun a =>
    let (x, y) := at_ env a
    s!"{a.getString!}: at the arm {short x}; through a declaration that takes it {short y}"

/--
info: doubleQuoted: at the arm [DoubleQuotedBare.bareRead_doubleQuoted, NodeWalkPrice.hereLeaf_doubleQuoted_of]; through a declaration that takes it [DoubleQuotedBare.walk_bare_doubleQuoted, NodeWalkPrice.hereLeaf_doubleQuoted_of]
singleQuoted: at the arm [NodeWalkPrice.hereLeaf_singleQuoted_of, SingleQuotedBare.bareRead_singleQuoted]; through a declaration that takes it [NodeWalkPrice.hereLeaf_singleQuoted_of, SingleQuotedBare.walk_bare_singleQuoted]
alias: at the arm []; through a declaration that takes it []
plain: at the arm []; through a declaration that takes it []
-/
#guard_msgs in run_cmd Elab.Command.liftCoreM do logInfo (← reading)

end L4YAML.Tests.Guards.BareReadInstances
