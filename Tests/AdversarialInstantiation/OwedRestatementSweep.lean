module
public import Tests.AdversarialInstantiation.OwedEmptyKey
public meta import Tests.AdversarialInstantiation.OwedEmptyKey
open Tests.AdversarialInstantiation.P943 Tests.AdversarialInstantiation Tests.TraceEnum L4YAML

/-! Item 943's and item 955's rows on the populations too large for the build: `lake exe owedsweep row narrow w3` and the like.
Read by hand, twice; not a gate. -/

def fxOf : String → Fix
  | "docEnd" => {docEnd := 2} | "comment" => {comment := true} | "sep" => {sep := true}
  | "wide" => wide | "narrow" => narrow | "saved" => P955.saved | "onLine" => P955.onLine | "lastProp" => P955.lastProp
  | "openLevel" => P955.openLevel | _ => {}

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "flow" => P930.flowSweep | "prop" => P930.propSweep
  | "lost" => P930.lost | p => ((P955.pops.lookup p).map (· ())).getD []

public def main (args : List String) : IO Unit := do
  match args with
  | ["row", fx, pop] => IO.println s!"row {fx} {pop} {rowPar (fxOf fx) (popOf pop)}"
  | ["newOn", fx, pop] =>
    let ts := (parts (popOf pop) 8).map fun p => Task.spawn fun _ => newOn (fxOf fx) p
    IO.println s!"newOn {fx} {pop} {repr (ts.flatMap (·.get))}"
  | ["twinDiff", fx, pop] =>
    let ts := (parts (popOf pop) 8).map fun p => Task.spawn fun _ => twinDiff (fxOf fx) p
    IO.println s!"twinDiff {fx} {pop} {(ts.map (·.get)).sum}"
  | ["table", fx, pop] => IO.println s!"table {fx} {pop} {P955.tablePar (fxOf fx) (popOf pop)}"
  | ["newly", fx, pop] => IO.println s!"newly {fx} {pop} {P955.newlyRow (fxOf fx) (popOf pop)}"
  | ["disagree", pop] =>
    IO.println s!"disagree {pop} {P955.par (popOf pop) (·.countP fun i => (Tests.TraceEnum.traces i).isEmpty == P955.accepts i) (· + ·) 0}"
  | ["deep941"] => IO.println s!"deep941 {((List.range 18).map fun a => P941.armSum P941.deep.1 a)} {P941.deep.2}"
  | ["close", pop] => IO.println s!"close {pop} {closeRow (popOf pop)}"
  | ["closeLost", pop] => IO.println s!"closeLost {pop} {repr (closeLost (popOf pop) 12)}"
  | _ => IO.println ("owedsweep (row|newOn|twinDiff) (old|docEnd|comment|sep|wide|narrow) (w2|w3|flow|prop|lost) | (close|closeLost) POP | " ++
    "(table|newly) (saved|onLine|lastProp|openLevel) POP | disagree POP, where POP is also places|ends|indent|levels|tabs")
