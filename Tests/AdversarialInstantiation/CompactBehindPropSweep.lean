module
public import Tests.AdversarialInstantiation.CompactBehindProp
public meta import Tests.AdversarialInstantiation.CompactBehindProp

/-! # Item 977 — `P977`'s rows on the large populations, by hand: search only, not a gate -/

@[expose] public section
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P977

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "flow" => P930.flowSweep | "prop" => P930.propSweep
  | "names" => P954.popNames () | "flowTag" => P954.popFlowTag () | "nodes" => P962.pop | "tail" => P971.pop
  | "positions" => (positions ()).flatMap (·.2.2.2.2.map (·.1))
  | n => ((P955.pops.find? (·.1 == n)).map fun p => p.2 ()).getD []

public def main (args : List String) : IO Unit := do
  for a in args do
    if a == "fails" then
      for (row, t) in (positions ()).map fun p => (p, Task.spawn fun _ => fails p.2.2.2.2) do
        IO.println s!"fails {row.1} | {row.2.1} | {row.2.2.1} | {row.2.2.2.1} | {t.get}"
    else
      let p := popOf a
      IO.println s!"table {a} {p.length} {P955.par p table P943.addL (List.replicate 16 0)}"
      IO.println s!"dropped {a} {P955.par p dropped P943.addL (List.replicate 3 0)}"
    (← IO.getStdout).flush
