module
public import Tests.AdversarialInstantiation.PropWalkRows
public meta import Tests.AdversarialInstantiation.PropWalkRows

/-! # Item 954's rows on the large sweeps: `lake exe propwalksweep`.  Read by hand, twice; not a gate. -/

@[expose] public section
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P954
open L4YAML.Tests.Guards.OwedStepSplit

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "flow" => P930.flowSweep | "prop" => P930.propSweep
  | "names" => popNames () | "flowTag" => popFlowTag ()
  | n => ((P955.pops.find? (·.1 == n)).map fun p => p.2 ()).getD []

def par {α : Type} (pop : List String) (f : List String → α) : List α :=
  ((P941.parts pop 64).map fun p => Task.spawn fun _ => f p).map (·.get)

def one (args : List String) : IO Unit := do
  match args with
  | ["cells", pop] =>
    let r := (par (popOf pop) cellRow).foldl (List.zipWith P941.addRows)
      (List.replicate 2 (List.replicate 4 (List.replicate 5 0)))
    for (a, row) in arms.zip r do IO.println s!"cells {pop} {(popOf pop).length} {repr a} {row}"
  | ["facts", pop] =>
    let r := (par (popOf pop) factRow).foldl (List.zipWith P941.addRows)
      (List.replicate 2 (List.replicate 4 (List.replicate 18 0)))
    for (a, row) in arms.zip r do IO.println s!"facts {pop} {repr a} {row}"
  | ["factLost", pop, a, k, j, m] =>
    let arm : Arm := if a == "anchor" then .anchor else .tag
    IO.println s!"factLost {pop} {a} {k} {j} {m} {repr ((par (popOf pop) (factLost · arm k.toNat! j.toNat! (m == "member"))).flatten.take 12)}"
  | ["head", pop] =>
    let r := (par (popOf pop) headRow).foldl (List.zipWith P941.addRows)
      (List.replicate 2 (List.replicate 2 (List.replicate 10 0)))
    for (a, row) in arms.zip r do IO.println s!"head {pop} {repr a} {row}"
  | ["flowPeel", pop] =>
    let r := (par (popOf pop) flowRow).foldl (List.zipWith P941.addRows)
      (List.replicate 2 (List.replicate 2 (List.replicate 6 0)))
    for (a, row) in arms.zip r do IO.println s!"flowPeel {pop} {repr a} {row}"
  | ["headChar", pop] => IO.println s!"headChar {pop} {(par (popOf pop) headChar).all id}"
  | ["headLost", pop, a, k, m] =>
    let arm : Arm := if a == "anchor" then .anchor else .tag
    IO.println s!"headLost {pop} {a} {k} {m} {repr ((par (popOf pop) (headLost · arm k.toNat! (m == "member"))).flatten.take 12)}"
  | ["lost", pop, a, k, m] =>
    let arm : Arm := if a == "anchor" then .anchor else .tag
    IO.println s!"lost {pop} {a} {k} {m} {repr ((par (popOf pop) (lostAt · arm k.toNat! (m == "member"))).flatten.take 12)}"
  | _ => IO.println "propwalksweep (cells|facts|head|flowPeel|headChar) POP | factLost POP (anchor|tag) CLASS J (member|non) | (lost|headLost) POP (anchor|tag) CLASS (member|non); POP: w2 w3 flow prop places ends indent levels tabs names flowTag"

/-- Commands separated by `/`: every process first evaluates the imported row constants, minutes on one thread. -/
public def main (args : List String) : IO Unit := do
  for cmd in args.splitOnP (· == "/") do one cmd; (← IO.getStdout).flush
