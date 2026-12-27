module
public import Tests.AdversarialInstantiation.TailPeelRows
public meta import Tests.AdversarialInstantiation.TailPeelRows

/-! # Item 971 — `P971`'s rows on item 954's large populations, by hand: search only, not a gate -/

@[expose] public section
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P971

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "flow" => P930.flowSweep | "prop" => P930.propSweep
  | "names" => P954.popNames () | "flowTag" => P954.popFlowTag () | "nodes" => P962.pop | "tail" => pop
  | n => ((P955.pops.find? (·.1 == n)).map fun p => p.2 ()).getD []

def par {α : Type} (pop : List String) (f : List String → α) : List α :=
  ((P941.parts pop 64).map fun p => Task.spawn fun _ => f p).map (·.get)

def one (name : String) : IO Unit := do
  let ins := popOf name
  let z := fun n w => List.replicate n (List.replicate w 0)
  IO.println s!"{name} {ins.length}"
  IO.println s!"  tail {(par ins tailRow).foldl P941.addRows (z 2 22)}"
  IO.println s!"  prop {(par ins propRow).foldl P941.addRows (z 9 5)}"
  IO.println s!"  star {(par ins starRow).foldl (List.zipWith (· + ·)) [0, 0]}"
  IO.println s!"  lost {repr ((par ins (tailLost · true)).flatten.take 6)} {repr ((par ins (tailLost · false)).flatten.take 6)}"

public def main (args : List String) : IO Unit := do
  for a in args do one a; (← IO.getStdout).flush
