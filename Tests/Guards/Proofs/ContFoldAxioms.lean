/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.HereBlockFold
import Tests.Guards.Proofs.OwedHereFlowFold
import Tests.Guards.Proofs.HereSeqStartFold
import Lean

/-!
# The fold's axioms, and where its flow start parts from the present one (experiment)
-/

namespace Tests.Guards.ContFoldAxioms
open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.ContFold L4YAML.Tests.Guards.OwedStatement

open Lean Elab Command in
/-- `#same_axioms a b`: the two declarations depend on the same axioms; `#std_axioms a`: on the standard three only. -/
elab "#same_axioms " a:ident b:ident : command => do
  let x ← liftCoreM (collectAxioms (← liftCoreM (realizeGlobalConstNoOverloadWithInfo a)))
  let y ← liftCoreM (collectAxioms (← liftCoreM (realizeGlobalConstNoOverloadWithInfo b)))
  unless x.qsort Name.lt == y.qsort Name.lt do throwError "axioms differ: {x} vs {y}"

open Lean Elab Command in
@[inherit_doc «command#same_axioms__»]
elab "#std_axioms " a:ident : command => do
  let x ← liftCoreM (collectAxioms (← liftCoreM (realizeGlobalConstNoOverloadWithInfo a)))
  unless x.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do throwError "axioms: {x}"

open Lean Elab Command in
/-- `#inherited_axioms a`: the standard three and `native_decide` call sites of the library only. -/
elab "#inherited_axioms " a:ident : command => do
  let x ← liftCoreM (collectAxioms (← liftCoreM (realizeGlobalConstNoOverloadWithInfo a)))
  unless x.all (fun n => n ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
      ((n.toString.splitOn "native_decide").length > 1 && (n.toString.splitOn "L4YAML.Proofs").length > 1)) do
    throwError "axioms: {x}"

#std_axioms levels_eq
#std_axioms explicit_eq
#std_axioms park_eq
#std_axioms propsOf_eq
#std_axioms flowStart_eq
#std_axioms plain_run
#std_axioms quiet_run
#std_axioms L4YAML.Tests.Guards.OwedHereFold.cursor_flowEntry'
#inherited_axioms L4YAML.Tests.Guards.HereSeqStartFold.leaf_seqStart
#same_axioms L4YAML.Tests.Guards.HereBlockFold.here_blockScalar' L4YAML.Tests.Guards.ScalarReadSkeleton.here_blockScalar


/-- A state whose tokens are one anchor and no flow opener. -/
def bare : ScannerState :=
  { (default : ScannerState) with tokens := #[⟨⟨0, 0, 0⟩, .streamStart, ⟨0, 0, 0⟩⟩, ⟨⟨3, 0, 3⟩, .anchor "a", ⟨5, 0, 5⟩⟩] }

/- With no opener the present `flowStart` is the anchor's position and the fold's is the default: the tie
`flowStart_eq` needs its opener.  `flowStart` is read only by `FlowHead`, inside flow. -/
#guard flowStart bare == ⟨3, 0, 3⟩ ∧ (cont "" bare.tokens.toList).flowStart == ⟨0, 0, 0⟩

end Tests.Guards.ContFoldAxioms
