module
public import Tests.AdversarialInstantiation.PropKeyRows
public meta import Tests.AdversarialInstantiation.PropKeyRows
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P1004 Tests.AdversarialInstantiation

/-! Item 1004's rows on the populations too large for the build: `lake exe propkeysweep hist two` and the
like.  Read by hand, twice; not a gate.  A search on Boolean mirrors, not a proof. -/

def popOf : String → List String
  | "pop2" => P918.pop2 | "pop3" => P918.pop 3 | "p926" => P926.pop | "flow" => P928.flowPop
  | "deep" => P948.deep | "p901" => P901.pop 5 | "p901f" => P901.popF 5
  | "two" => two | "pinned" => pinned
  | _ => []

public def main (args : List String) : IO Unit := do
  match args with
  | ["hist", pop] =>
    IO.println s!"size {pop} {(popOf pop).length} accepted {((popOf pop).filter (P869.cls · == 0)).length}"
    for (l, c) in hist (popOf pop) do IO.println s!"hist {pop} {c} {l}"
  | ["examples", pop, pat] => IO.println s!"examples {pop} {repr (examples pat 4 (popOf pop))}"
  | _ => IO.println "propkeysweep hist POP | examples POP PATTERN; POP: pop2 pop3 p926 flow deep p901 p901f two pinned"
