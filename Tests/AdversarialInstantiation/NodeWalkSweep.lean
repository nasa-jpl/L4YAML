module
public import Tests.AdversarialInstantiation.QuotedPropRows
public meta import Tests.AdversarialInstantiation.QuotedPropRows
open Tests.AdversarialInstantiation.P953 Tests.AdversarialInstantiation Tests.TraceEnum L4YAML
open L4YAML.Tests.Guards.OwedStepSplit

/-! Item 953's rows on the populations too large for the build: `lake exe nodewalksweep cells w3` and the like.
Read by hand, twice; not a gate. -/

def armOfName : String → Arm
  | "alias" => .alias | "doubleQuoted" => .doubleQuoted | "singleQuoted" => .singleQuoted | _ => .plain

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "flow" => P930.flowSweep | "prop" => P930.propSweep
  | "directed" => directed.flatMap (·.2.2)
  | "props" => arms.flatMap propPop
  | n => propPop (armOfName n)

def qpop : String → Arm → List String
  | "two", a => P965.pop a | "one", a => P965.pop1 a | "blanks", a => P965.popBlanks a
  | "uneven", a => P965.popUneven a | "flow", a => P965.popFlow a
  | "w3", _ => P941.sweep 3 | "flow3", _ => P930.flowSweep | _, _ => P930.propSweep

def par {α : Type} (pop : List String) (f : List String → α) : List α :=
  ((P941.parts pop 16).map fun p => Task.spawn fun _ => f p).map (·.get)

def sum3 (x y : List (List (List Nat))) : List (List (List Nat)) := x.zipWith P941.addRows y

public def main (args : List String) : IO Unit := do
  match args with
  | ["size", pop] => IO.println s!"size {pop} {(popOf pop).length}"
  | ["cells", pop] =>
    let r := (par (popOf pop) cellRow).foldl sum3 (List.replicate 4 (List.replicate 4 (List.replicate 5 0)))
    for (a, row) in arms.zip r do IO.println s!"cells {pop} {repr a} {row}"
  | ["bare", pop] =>
    let r := (par (popOf pop) bareRow).foldl P941.addRows (List.replicate 4 (List.replicate 18 0))
    for (a, row) in arms.zip r do IO.println s!"bare {pop} {repr a} {row}"
  | ["qprop", a, pop] =>
    IO.println s!"qprop {a} {pop} {(par (qpop pop (armOfName a)) (P965.row (armOfName a))).foldl (List.zipWith (· + ·)) (List.replicate 30 0)}"
  | ["qpropLost", a, pop, j, m] =>
    IO.println s!"qpropLost {a} {pop} {j} {m} {repr ((par (qpop pop (armOfName a)) (P965.lost (armOfName a) · j.toNat! (m == "member"))).flatten.take 12)}"
  | ["qflow", a, pop] =>
    IO.println s!"qflow {a} {pop} {(par (qpop pop (armOfName a)) (P965.flowRow (armOfName a))).foldl (List.zipWith (· + ·)) (List.replicate 8 0)}"
  | ["qflowLost", a, pop, m] =>
    IO.println s!"qflowLost {a} {pop} {m} {repr ((par (qpop pop (armOfName a)) (P965.flowLost (armOfName a) · (m == "member"))).flatten.take 12)}"
  | ["quote", pop] =>
    IO.println s!"quote {pop} {(par (popOf pop) P959.quoteRow).foldl (List.zipWith (· + ·)) [0, 0, 0, 0, 0]}"
  | ["cause", pop, a] =>
    let r := (par (popOf pop) (causeRow · (armOfName a))).foldl (List.zipWith (· + ·)) [0, 0, 0, 0]
    IO.println s!"cause {pop} {a} {r}"
  | ["refuters", pop, a, own] =>
    IO.println s!"refuters {pop} {a} {own} {repr ((par (popOf pop) (refuters · (armOfName a) (own == "own"))).flatten.take 12)}"
  | ["lost", pop, a, k, m] =>
    IO.println s!"lost {pop} {a} {k} {m} {repr ((par (popOf pop) (lostAt · (armOfName a) k.toNat! (m == "member"))).flatten.take 12)}"
  | ["bareLost", pop, a, j, m] =>
    IO.println s!"bareLost {pop} {a} {j} {m} {repr ((par (popOf pop) (bareLost · (armOfName a) j.toNat! (m == "member"))).flatten.take 12)}"
  | _ => IO.println "nodewalksweep (size|cells|bare|quote) POP | qprop ARM QPOP | qpropLost ARM QPOP J (member|non) | qflow ARM QPOP | qflowLost ARM QPOP (member|non) | cause POP ARM | refuters POP ARM (own|any) | lost POP ARM CLASS (member|non) | bareLost POP ARM J (member|non); POP: w2 w3 flow prop directed props props:ARM"
