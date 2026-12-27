module
public import Tests.AdversarialInstantiation.SavedOnLineRows
public meta import Tests.AdversarialInstantiation.SavedOnLineRows
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.SavedOnLineRows

/-! `SavedOnLine`'s rows on the populations too large for the build: `lake exe savedonlinesweep hist two`.
Read by hand, twice; not a gate.  A search on Boolean mirrors, not a proof. -/

def popOf : String → List String
  | "two" => P957.two | "pop" => P960.pop | "unsaved" => P960.unsaved | "saved" => saved
  | "markers" => P960.markers | "shapes" => P957.shapes | "opens" => P957.opens | "named" => P957.named
  | "compacts" => compacts | "dirs" => dirs | "lefts" => lefts | "fins" => fins | "parks" => parks | "props" => props
  | _ => pinned

def sideOf (s : String) : Bool := s != "unsaved"

public def main (args : List String) : IO Unit := do
  match args with
  | ["size", pop] =>
    IO.println s!"size {pop} {(popOf pop).length} accepted {((popOf pop).filter (P869.cls · == 0)).length}"
  | ["hist", sd, pop] =>
    for (l, a, r) in histOf (sideOf sd) (popOf pop) do IO.println s!"hist {sd} {pop} ({a}, {r}) {l}"
  | ["stops", sd, pop] => IO.println s!"stops {sd} {pop} {repr (stopsOf (sideOf sd) (popOf pop))}"
  | ["disj", pop] =>
    for (l, a, r) in dHist (popOf pop) do IO.println s!"disj {pop} ({a}, {r}) {l}"
  | ["step", pop] =>
    IO.println s!"step {pop} {repr (stepTally (popOf pop))} {repr (stepErrs (popOf pop))}"
  | ["colon", pop] =>
    for (l, a, r) in colonHist (popOf pop) do IO.println s!"colon {pop} ({a}, {r}) {l}"
    IO.println s!"colon {pop} stops {repr ((colonStops (popOf pop)).take 20)} of {(colonStops (popOf pop)).length}"
  | ["dstops", pop] => IO.println s!"dstops {pop} {repr (dStops (popOf pop))}"
  | ["examples", sd, pop, pat] =>
    IO.println s!"examples {sd} {pop} {repr (examples (sideOf sd) pat 6 (popOf pop))}"
  | _ => IO.println "savedonlinesweep (size POP | (hist|stops) (saved|unsaved) POP | examples (saved|unsaved) POP PATTERN | (disj|dstops|step|colon) POP); POP: two pop unsaved saved pinned dirs lefts fins parks props"
