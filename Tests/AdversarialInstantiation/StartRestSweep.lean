module
public import Tests.AdversarialInstantiation.StartRestRows
public meta import Tests.AdversarialInstantiation.StartRestRows
public import Tests.AdversarialInstantiation.StartAtStreamRows
public meta import Tests.AdversarialInstantiation.StartAtStreamRows
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1000 L4YAML
open L4YAML.Tests.Guards.OwedStepSplit

/-! Item 1000's and item 1007's rows on populations too large for the build: `lake exe startrestsweep reach w2`.  Read by hand. -/

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "a2" => aliasSweep 2 | "a3" => aliasSweep 3
  | "f2" => P1007.finishedSweep 2 | "f3" => P1007.finishedSweep 3 | "start" => P1007.startPop
  | _ => []

def par {α : Type} (pop : List String) (f : List String → α) : List α :=
  ((P941.parts pop 16).map fun p => Task.spawn fun _ => f p).map (·.get)

public def main (args : List String) : IO Unit := do
  match args with
  | ["size", pop] => IO.println s!"size {pop} {(popOf pop).length}"
  | ["reach", pop] =>
    let r := (par (popOf pop) reachRow).foldl P941.addRows (List.replicate 7 (List.replicate 15 0))
    for (a, row) in L4YAML.Tests.Guards.OwedStart.content.zip r do IO.println s!"reach {pop} {repr a} {row}"
  | ["out", pop] =>
    let r := (par (popOf pop) outRow).foldl P941.addRows (List.replicate 7 (List.replicate 4 0))
    for (a, row) in L4YAML.Tests.Guards.OwedStart.content.zip r do IO.println s!"out {pop} {repr a} {row}"
  | ["wit", pop, k, mem, bad] =>
    for a in L4YAML.Tests.Guards.OwedStart.content do
      IO.println s!"wit {pop} {repr a} front={k} mem={mem} bad={bad} {repr (witness (popOf pop) a k.toNat! (mem == "1") (bad == "1"))}"
  | ["stream", pop, mem] =>
    let r := (par (popOf pop) (P1007.streamRow (mem == "1"))).foldl P941.addRows (List.replicate 7 (List.replicate 6 0))
    for (a, row) in L4YAML.Tests.Guards.OwedStart.content.zip r do IO.println s!"stream {pop} mem={mem} {repr a} {row}"
  | ["off", pop] => IO.println s!"off {pop} {((par (popOf pop) P1007.offStream).foldl (· + ·) 0)}"
  | ["swit", pop, mem, bad] =>
    for a in L4YAML.Tests.Guards.OwedStart.content do
      IO.println s!"swit {pop} {repr a} mem={mem} bad={bad} {repr (P1007.witness (popOf pop) a (mem == "1") (bad == "1"))}"
  | "show" :: is =>
    for i in is do
      let i := (i.replace "\\n" "\n").replace "\\uFEFF" "\uFEFF"
      IO.println (s!"{repr i} mem={!(Tests.TraceEnum.traces i).isEmpty} " ++ String.intercalate " " ((P930.steps i).1.map fun (s, s') =>
        s!"[{repr (armOf s)} rest={P941.restAt s} owed={P868B.owedB i s} front={front s} pend={decide (L4YAML.Tests.Guards.OwedStatement.Pending s')} start={P868B.startB i s'}]"))
  | _ => IO.println "usage"
