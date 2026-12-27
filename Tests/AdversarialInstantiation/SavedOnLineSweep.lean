module
public import Tests.AdversarialInstantiation.SavedOnLineRows
public meta import Tests.AdversarialInstantiation.SavedOnLineRows
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.SavedOnLineRows

/-! `SavedOnLine`'s rows on the populations too large for the build: `lake exe savedonlinesweep hist two`.
Read by hand, twice; not a gate.  A search on Boolean mirrors, not a proof. -/

def popOf : String → List String
  | "two" => P957.two | "pop" => P960.pop | "unsaved" => P960.unsaved
  | _ => pinned

public def main (args : List String) : IO Unit := do
  match args with
  | ["hist", pop] => for (l, a, r) in hist (popOf pop) do IO.println s!"hist {pop} ({a}, {r}) {l}"
  | ["stops", pop] => IO.println s!"stops {pop} {repr (stops (popOf pop))}"
  | ["examples", pop, pat] => IO.println s!"examples {pop} {repr (examples pat 6 (popOf pop))}"
  | _ => IO.println "savedonlinesweep (hist|stops) POP | examples POP PATTERN; POP: two pop unsaved pinned"
