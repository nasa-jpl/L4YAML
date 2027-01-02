import Lean
import L4YAML.Proofs.GrammarEquivalence.IffGapCensus

/-! The census half of `IffGapCensus`: the pins and the commands that check them.
The statements and proofs are in `L4YAML/Proofs/GrammarEquivalence/IffGapCensus.lean`. -/

namespace L4YAML.Tests.Guards.IffGapCensus
open Lean Elab Command
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.TokenGrammar

/-- `(field of `IffGap`, the declaration that proves it for every input)`. -/
def payers : List (String × Name) := []

def expectedFields : String :=
  "IffGap=[scans,trace,shape] ScanTraceGap=[seed,block,flowOpen,flowStep,flowClose]"

def expectedSummary : String := "legs=3 paid=0 open=3 traceFields=5"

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

open Lean in
run_cmd do
  let env ← getEnv
  for (n, k) in [(``shapeAt_39, 39), (``shapeAt_41, 41)] do
    let some ci := env.find? n | throwError "IffGapCensus: `{n}` is not declared"
    unless ci.type == mkApp (mkConst ``ShapeAt) (mkNatLit k) do
      throwError "IffGapCensus: `{n}` is not stated as `ShapeAt {k}`: {ci.type}"
/-- `(leaf, the declaration whose type is the leaf's statement)`, for the leaves paid upstream of `Section77.lean`;
`IffGapLeafCensus.lean` adds the rest and holds the census. -/
def leafPayers : List (String × Name) :=
  [("scans.8", ``scansAt_8), ("scans.9", ``scansAt_9), ("scans.10", ``scansAt_10), ("scans.11", ``scansAt_11), ("scans.13", ``scansAt_13), ("scans.15", ``scansAt_15),
   ("scans.27", ``scansAt_27), ("scans.28", ``scansAt_28),
   ("scans.29", ``scansAt_29), ("scans.31", ``scansAt_31), ("scans.37", ``scansAt_37), ("scans.39", ``scansAt_39), ("scans.43", ``scansAt_43),
   ("shape.props", ``shapeProps), ("shape.blocks", ``shapeBlocks),
   ("shape.0", ``shapeAt_0), ("shape.1", ``shapeAt_1), ("shape.2", ``shapeAt_2), ("shape.3", ``shapeAt_3),
   ("shape.4", ``shapeAt_4), ("shape.5", ``shapeAt_5), ("shape.6", ``shapeAt_6), ("shape.7", ``shapeAt_7),
   ("shape.8", ``shapeAt_8), ("shape.9", ``shapeAt_9), ("shape.10", ``shapeAt_10), ("shape.11", ``shapeAt_11),
   ("shape.12", ``shapeAt_12),
   ("shape.13", ``shapeAt_13), ("shape.14", ``shapeAt_14), ("shape.15", ``shapeAt_15), ("shape.16", ``shapeAt_16),
   ("shape.17", ``shapeAt_17), ("shape.18", ``shapeAt_18), ("shape.19", ``shapeAt_19), ("shape.20", ``shapeAt_20),
   ("shape.21", ``shapeAt_21), ("shape.22", ``shapeAt_22), ("shape.23", ``shapeAt_23), ("shape.24", ``shapeAt_24),
   ("shape.25", ``shapeAt_25), ("shape.26", ``shapeAt_26), ("shape.28", ``shapeAt_28), ("shape.29", ``shapeAt_29), ("shape.31", ``shapeAt_31),
   ("shape.32", ``shapeAt_32),
   ("shape.33", ``shapeAt_33),
   ("shape.34", ``shapeAt_34), ("shape.35", ``shapeAt_35), ("shape.37", ``shapeAt_37), ("shape.38", ``shapeAt_38),
   ("shape.39", ``shapeAt_39),
   ("shape.40", ``shapeAt_40), ("shape.41", ``shapeAt_41), ("shape.42", ``shapeAt_42), ("shape.43", ``shapeAt_43), ("shape.44", ``shapeAt_44),
   ("shape.45", ``shapeAt_45), ("shape.46", ``shapeAt_46)]

-- The leaf census (`allLeafPayers`, `expectedLeaves`) is in `IffGapLeafCensus.lean`, downstream of `Section77.lean`.


end L4YAML.Tests.Guards.IffGapCensus
