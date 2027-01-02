import Tests.Guards.Proofs.IffGapCensus
import L4YAML.Proofs.GrammarEquivalence.Section77

/-!
# The 97 leaves of `IffGap`: which are paid, and by what

The census that was the tail of `IffGapCensus.lean`, moved downstream of `Section77.lean`, whose `scans` and
`shape` pay the leaves `IffGapCensus.lean` leaves open and whose `traceAll_universal` pays `trace`.
-/

namespace L4YAML.Tests.Guards.IffGapCensus

open Lean Elab Command
open L4YAML L4YAML.Scanner L4YAML.TokenParser

lemma scansAt_0 : ScansAt 0 := Section77.scans 0 (by decide)
lemma scansAt_1 : ScansAt 1 := Section77.scans 1 (by decide)
lemma scansAt_2 : ScansAt 2 := Section77.scans 2 (by decide)
lemma scansAt_3 : ScansAt 3 := Section77.scans 3 (by decide)
lemma scansAt_4 : ScansAt 4 := Section77.scans 4 (by decide)
lemma scansAt_5 : ScansAt 5 := Section77.scans 5 (by decide)
lemma scansAt_6 : ScansAt 6 := Section77.scans 6 (by decide)
lemma scansAt_7 : ScansAt 7 := Section77.scans 7 (by decide)
lemma scansAt_12 : ScansAt 12 := Section77.scans 12 (by decide)
lemma scansAt_14 : ScansAt 14 := Section77.scans 14 (by decide)
lemma scansAt_16 : ScansAt 16 := Section77.scans 16 (by decide)
lemma scansAt_17 : ScansAt 17 := Section77.scans 17 (by decide)
lemma scansAt_18 : ScansAt 18 := Section77.scans 18 (by decide)
lemma scansAt_19 : ScansAt 19 := Section77.scans 19 (by decide)
lemma scansAt_20 : ScansAt 20 := Section77.scans 20 (by decide)
lemma scansAt_21 : ScansAt 21 := Section77.scans 21 (by decide)
lemma scansAt_22 : ScansAt 22 := Section77.scans 22 (by decide)
lemma scansAt_23 : ScansAt 23 := Section77.scans 23 (by decide)
lemma scansAt_24 : ScansAt 24 := Section77.scans 24 (by decide)
lemma scansAt_25 : ScansAt 25 := Section77.scans 25 (by decide)
lemma scansAt_26 : ScansAt 26 := Section77.scans 26 (by decide)
lemma scansAt_30 : ScansAt 30 := Section77.scans 30 (by decide)
lemma scansAt_32 : ScansAt 32 := Section77.scans 32 (by decide)
lemma scansAt_33 : ScansAt 33 := Section77.scans 33 (by decide)
lemma scansAt_34 : ScansAt 34 := Section77.scans 34 (by decide)
lemma scansAt_35 : ScansAt 35 := Section77.scans 35 (by decide)
lemma scansAt_36 : ScansAt 36 := Section77.scans 36 (by decide)
lemma scansAt_38 : ScansAt 38 := Section77.scans 38 (by decide)
lemma scansAt_40 : ScansAt 40 := Section77.scans 40 (by decide)
lemma scansAt_41 : ScansAt 41 := Section77.scans 41 (by decide)
lemma scansAt_42 : ScansAt 42 := Section77.scans 42 (by decide)
lemma scansAt_44 : ScansAt 44 := Section77.scans 44 (by decide)
lemma scansAt_45 : ScansAt 45 := Section77.scans 45 (by decide)
lemma scansAt_46 : ScansAt 46 := Section77.scans 46 (by decide)
lemma shapeAt_27 : ShapeAt 27 := Section77.shape 27 (by decide)
lemma shapeAt_30 : ShapeAt 30 := Section77.shape 30 (by decide)
lemma shapeAt_36 : ShapeAt 36 := Section77.shape 36 (by decide)
lemma traceAll : TraceAll := KeyContentComplete.traceAll_universal

/-- `(leaf, the declaration whose type is the leaf's statement)`, all 97. -/
def allLeafPayers : List (String × Name) :=
  leafPayers ++
  [("scans.0", ``scansAt_0), ("scans.1", ``scansAt_1), ("scans.2", ``scansAt_2), ("scans.3", ``scansAt_3), ("scans.4", ``scansAt_4), ("scans.5", ``scansAt_5), ("scans.6", ``scansAt_6), ("scans.7", ``scansAt_7), ("scans.12", ``scansAt_12), ("scans.14", ``scansAt_14), ("scans.16", ``scansAt_16), ("scans.17", ``scansAt_17), ("scans.18", ``scansAt_18), ("scans.19", ``scansAt_19), ("scans.20", ``scansAt_20), ("scans.21", ``scansAt_21), ("scans.22", ``scansAt_22), ("scans.23", ``scansAt_23), ("scans.24", ``scansAt_24), ("scans.25", ``scansAt_25), ("scans.26", ``scansAt_26), ("scans.30", ``scansAt_30), ("scans.32", ``scansAt_32), ("scans.33", ``scansAt_33), ("scans.34", ``scansAt_34), ("scans.35", ``scansAt_35), ("scans.36", ``scansAt_36), ("scans.38", ``scansAt_38), ("scans.40", ``scansAt_40), ("scans.41", ``scansAt_41), ("scans.42", ``scansAt_42), ("scans.44", ``scansAt_44), ("scans.45", ``scansAt_45), ("scans.46", ``scansAt_46), ("shape.27", ``shapeAt_27), ("shape.30", ``shapeAt_30), ("shape.36", ``shapeAt_36), ("trace", ``traceAll)]

/-- `(leaf, the declaration that proves its negation)`. -/
def leafRefuters : List (String × Name) := []

def expectedLeaves : String :=
  "leaves=97 paid=97 open=0 refuted=0 scans=47/47 shape=49/49 trace=1/1"

open Meta in
run_cmd do
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "IffGapLeafCensus: no `ScanError`"
  let n := ii.ctors.length
  if n != errorCtors then
    throwError "IffGapLeafCensus: `errorCtors` is {errorCtors}, `ScanError` has {n} constructors"
  let ks := List.range n
  let leaves : List (String × String × Expr) :=
    ks.map (fun k => (s!"scans.{k}", "scans", mkApp (mkConst ``ScansAt) (mkNatLit k))) ++
    [("shape.props", "shape", mkConst ``ShapeProps), ("shape.blocks", "shape", mkConst ``ShapeBlocks)] ++
    ks.map (fun k => (s!"shape.{k}", "shape", mkApp (mkConst ``ShapeAt) (mkNatLit k))) ++
    [("trace", "trace", mkConst ``TraceAll)]
  let stated (tag : String) (l : String) (d : Name) (neg : Bool) : CommandElabM Unit := do
    let some (_, _, p) := leaves.find? (·.1 == l) | throwError "IffGapLeafCensus: `{l}` is not a leaf"
    let some ci := env.find? d | throwError "IffGapLeafCensus: {tag} `{d}` of `{l}` is not declared"
    let want := if neg then mkApp (mkConst ``Not) p else p
    unless ← liftTermElabM (isDefEq ci.type want) do
      throwError "IffGapLeafCensus: {tag} `{d}` does not state `{l}`"
    if (← liftCoreM (collectAxioms d)).contains ``sorryAx then
      throwError "IffGapLeafCensus: {tag} `{d}` of `{l}` depends on `sorryAx`"
  for (l, d) in allLeafPayers do stated "payer" l d false
  for (l, d) in leafRefuters do stated "refuter" l d true
  if let some (l, _) := allLeafPayers.find? fun (l, _) => leafRefuters.any (·.1 == l) then
    throwError "IffGapLeafCensus: `{l}` is both paid and refuted"
  let paidOf (leg : String) := (leaves.filter fun (l, g, _) => g == leg && allLeafPayers.any (·.1 == l)).length
  let ofLeg (leg : String) := (leaves.filter (·.2.1 == leg)).length
  let paid := (leaves.filter fun (l, _, _) => allLeafPayers.any (·.1 == l)).length
  let refuted := (leaves.filter fun (l, _, _) => leafRefuters.any (·.1 == l)).length
  let per := " ".intercalate (["scans", "shape", "trace"].map fun g => s!"{g}={paidOf g}/{ofLeg g}")
  let got := s!"leaves={leaves.length} paid={paid} open={leaves.length - paid} refuted={refuted} {per}"
  if got != expectedLeaves then
    throwError "IffGapLeafCensus leaves moved.\nexpected: {expectedLeaves}\ngot:      {got}"


-- `L4YAML.Proofs.GrammarEquivalence.parse_iff_grammar` depends on the standard three and `native_decide` call sites only.
run_cmd do
  let ax ← liftCoreM (collectAxioms ``L4YAML.Proofs.GrammarEquivalence.parse_iff_grammar)
  let bad := ax.filter fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound ||
    (a.toString.splitOn "native_decide").length > 1)
  unless bad.isEmpty do throwError "IffGapLeafCensus: `parse_iff_grammar` depends on {bad}"

end L4YAML.Tests.Guards.IffGapCensus
