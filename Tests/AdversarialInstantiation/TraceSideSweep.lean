module
public import Tests.AdversarialInstantiation.TraceSidePrice
public meta import Tests.AdversarialInstantiation.TraceSidePrice
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation

/-! Item 957's rows on the populations too large for the build: `lake exe tracesidesweep reading two` and the
like.  Read by hand, twice; not a gate.  A search on Boolean mirrors of the sides, not a proof. -/

def popOf : String → List String
  | "pop2" => P918.pop2 | "pop3" => P918.pop 3 | "p926" => P926.pop | "flow" => P928.flowPop
  | "deep" => P948.deep | "p901" => P901.pop 5 | "p901f" => P901.popF 5
  | "two" => two | "opens" => opens | "named" => named | "shapes" => shapes
  | "old" => P918.pop2 ++ P918.pop 3 ++ P926.pop ++ P948.deep ++ P901.pop 5 ++ P901.popF 5 ++ P928.flowPop
  | _ => two ++ named ++ opens

public def main (args : List String) : IO Unit := do
  match args with
  | ["size", pop] =>
    IO.println s!"size {pop} {(popOf pop).length} accepted {((popOf pop).filter (P869.cls · == 0)).length}"
  | ["reading", pop] =>
    let (t, st) := reading (popOf pop)
    for (s, r) in sides.zip t do IO.println s!"reading {pop} {s} asked {r.1} stops {r.2}"
    for x in st do IO.println s!"reading {pop} stops {repr x}"
  | ["classes", pop] =>
    for (l, a, r) in classHist (popOf pop) do IO.println s!"classes {pop} ({a}, {r}) {l}"
  | ["closeline", pop] => IO.println s!"closeline {pop} {closeLineTally (popOf pop)}"
  | ["examples", pop, pat] => IO.println s!"examples {pop} {repr (classExamples pat 4 (popOf pop))}"
  | _ => IO.println "tracesidesweep (size|reading|classes|closeline) POP | examples POP PATTERN; POP: pop2 pop3 p926 flow deep p901 p901f two opens named shapes old new"
