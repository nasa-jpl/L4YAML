import Lean
import L4YAML.Proofs.Serialization.TraceOf.Converse

/-!
# The open fields of 7.7's biconditional (item 567)

`parse_iff_grammar_of_gap` states `parse_iff_grammar` from `IffGap input`.  What the capstone still
owes is the fields of that structure, with `trace` counted by the fields of the `ScanTraceGap` it
asks for.  This census reads both field lists off the environment and counts a field PAID when
`payers` names a declaration for it; the guard checks that each payer exists, is not itself stated
under a gap structure (its type mentions none of them), and has no `sorryAx`.  `open` is the rest:
the capstone is unconditional when it reads 0.

A field added to either structure moves `leaves` and `open` together, so a leg cannot be split off
unrecorded.
-/

namespace L4YAML.Tests.Guards.IffGapCensus

open Lean Elab Command
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- `(field, the declaration that proves it for every input)`.  A `ScanTraceGap` field is written
`trace.<field>`. -/
def payers : List (String × Name) := []

def expectedFields : String :=
  "IffGap=[scans,trace,shape,verdict] ScanTraceGap=[seed,block,flowOpen,flowStep,flowClose,finish]"

def expectedSummary : String := "legs=4 leaves=9 paid=0 open=9"

run_cmd do
  let env ← getEnv
  let gaps : List Name := [``IffGap, ``ConverseGap, ``ScanTraceGap]
  let legs := (getStructureFields env ``IffGap).toList.map toString
  let tr := (getStructureFields env ``ScanTraceGap).toList.map toString
  let leaves := legs.filter (· != "trace") ++ tr.map ("trace." ++ ·)
  for (f, n) in payers do
    unless leaves.contains f do throwError "IffGapCensus: `{f}` is not a field"
    let some ci := env.find? n | throwError "IffGapCensus: payer `{n}` of `{f}` is not declared"
    if gaps.any fun g => (ci.type.find? (·.isConstOf g)).isSome then
      throwError "IffGapCensus: payer `{n}` of `{f}` is stated under a gap"
    if (← liftCoreM (collectAxioms n)).contains ``sorryAx then
      throwError "IffGapCensus: payer `{n}` of `{f}` depends on `sorryAx`"
  let paid := (leaves.filter fun f => payers.any (·.1 == f)).length
  let gotF := s!"IffGap=[{",".intercalate legs}] ScanTraceGap=[{",".intercalate tr}]"
  let got := s!"legs={legs.length} leaves={leaves.length} paid={paid} open={leaves.length - paid}"
  if gotF != expectedFields then
    throwError "IffGapCensus fields moved.\nexpected: {expectedFields}\ngot:      {gotF}"
  if got != expectedSummary then
    throwError "IffGapCensus moved.\nexpected: {expectedSummary}\ngot:      {got}"

end L4YAML.Tests.Guards.IffGapCensus
