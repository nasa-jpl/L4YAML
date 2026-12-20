import Lean
import L4YAML.Proofs.Serialization.TraceOf.Converse

/-!
# The open fields of 7.7's biconditional (item 569)

`parse_iff_grammar_of_gap` states `parse_iff_grammar` from `IffGap input`.  What the capstone still
owes is the fields of that structure.  This census reads the field list off the environment and
counts a field PAID when `payers` names a declaration for it; the guard checks that each payer
exists, is not itself stated under `IffGap` or `ConverseGap`, and has no `sorryAx`.  `open` is the
rest: the capstone is unconditional when it reads 0.  The guard does not check that a payer's
statement is the field; that is read at review.

`trace` is ONE leg.  It asks for a single pair `B`, `BF` serving all six fields of `ScanTraceGap`,
so six lemmas proved under different invariants do not pay it (review of PR #418); its payer
gives `∃ B BF, ScanTraceGap B BF input` on a successful scan given either premise of 7.7.
`traceFields` is the size of that structure, a reading without a target: a field added to it makes the one leg larger.
-/

namespace L4YAML.Tests.Guards.IffGapCensus

open Lean Elab Command
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- `(field of `IffGap`, the declaration that proves it for every input)`. -/
def payers : List (String × Name) := []

def expectedFields : String :=
  "IffGap=[scans,trace,shape,verdict] ScanTraceGap=[seed,block,flowOpen,flowStep,flowClose,finish]"

def expectedSummary : String := "legs=4 paid=0 open=4 traceFields=6"

run_cmd do
  let env ← getEnv
  let gaps : List Name := [``IffGap, ``ConverseGap]
  let legs := (getStructureFields env ``IffGap).toList.map toString
  let tr := (getStructureFields env ``ScanTraceGap).toList.map toString
  let leaves := legs
  for (f, n) in payers do
    unless leaves.contains f do throwError "IffGapCensus: `{f}` is not a field"
    let some ci := env.find? n | throwError "IffGapCensus: payer `{n}` of `{f}` is not declared"
    if gaps.any fun g => (ci.type.find? (·.isConstOf g)).isSome then
      throwError "IffGapCensus: payer `{n}` of `{f}` is stated under a gap"
    if (← liftCoreM (collectAxioms n)).contains ``sorryAx then
      throwError "IffGapCensus: payer `{n}` of `{f}` depends on `sorryAx`"
  let paid := (leaves.filter fun f => payers.any (·.1 == f)).length
  let gotF := s!"IffGap=[{",".intercalate legs}] ScanTraceGap=[{",".intercalate tr}]"
  let got := s!"legs={legs.length} paid={paid} open={legs.length - paid} traceFields={tr.length}"
  if gotF != expectedFields then
    throwError "IffGapCensus fields moved.\nexpected: {expectedFields}\ngot:      {gotF}"
  if got != expectedSummary then
    throwError "IffGapCensus moved.\nexpected: {expectedSummary}\ngot:      {got}"

end L4YAML.Tests.Guards.IffGapCensus
