module
public import Tests.AdversarialInstantiation.StartRestRows
public meta import Tests.AdversarialInstantiation.StartRestRows
public import Tests.AdversarialInstantiation.StartAtStreamRows
public meta import Tests.AdversarialInstantiation.StartAtStreamRows
public import Tests.AdversarialInstantiation.OwedStartPrice
public import Tests.AdversarialInstantiation.OpensFrameRows
public meta import Tests.AdversarialInstantiation.OpensFrameRows
public import Tests.AdversarialInstantiation.KeyInRows
public meta import Tests.AdversarialInstantiation.KeyInRows
public import Tests.AdversarialInstantiation.OpenStartRows
public meta import Tests.AdversarialInstantiation.OpenStartRows
public meta import Tests.AdversarialInstantiation.OwedStartPrice
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1000 L4YAML
open L4YAML.Tests.Guards.OwedStepSplit

/-! Item 1000's, item 1007's and item 1040's rows on populations too large for the build: `lake exe startrestsweep reach w2`.  Read by hand. -/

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
  | ["open", pop, mem] =>
    let r := (par (popOf pop) (P1040.startRow (mem == "1"))).foldl P941.addRows (List.replicate 9 (List.replicate 15 0))
    for (a, row) in P1040.openStart.zip r do IO.println s!"open {pop} mem={mem} {repr a} {row}"
  | ["behind", pop] =>
    let r := (par (popOf pop) P1040.behindRow).foldl P941.addRows (List.replicate 7 (List.replicate 22 0))
    for (a, row) in L4YAML.Tests.Guards.OwedStart.content.zip r do IO.println s!"behind {pop} {repr a} {row}"
  | ["opens", pop, mem] =>
    IO.println s!"opens {pop} mem={mem} {(par (popOf pop) (P1040.opensRow (mem == "1"))).foldl (fun x y => x.zipWith (· + ·) y) [0, 0, 0, 0, 0]}"
  | ["close", pop] =>
    let r := (par (popOf pop) P1040.closeRow).foldl P941.addRows (List.replicate 2 (List.replicate 5 0))
    for (a, row) in [Arm.seqEnd, Arm.mapEnd].zip r do IO.println s!"close {pop} {repr a} {row}"
  | ["skel", pop, mem] =>
    let r := (par (popOf pop) (P1040.skelRow (mem == "1"))).foldl P941.addRows (List.replicate 7 (List.replicate 11 0))
    for (a, row) in L4YAML.Tests.Guards.OwedStart.content.zip r do
      IO.println s!"skel {pop} mem={mem} {repr a} {row}"
  | ["owit", pop, arm, k, mem, bad] =>
    for a in P1040.openStart do
      if s!"{repr a}".endsWith arm then
        IO.println s!"owit {pop} {repr a} front={k} mem={mem} bad={bad} {repr (P1040.witness (popOf pop) a k.toNat! (mem == "1") (bad == "1"))}"
  | ["frame", pop] =>
    IO.println s!"frame {pop} {(par (popOf pop) P1061.frameRow).foldl (fun x y => x.zipWith (· + ·) y) (List.replicate 8 0)}"
  | ["walk", pop] =>
    IO.println s!"walk {pop} {(par (popOf pop) P1061.walkRow).foldl (fun x y => x.zipWith (· + ·) y) (List.replicate 6 0)}"
  | ["keyctl", pop] =>
    IO.println s!"keyctl {pop} {(par (popOf pop) P1069.ctlRow).foldl (fun x y => x.zipWith (· + ·) y) (List.replicate 9 0)}"
  | ["sides", pop] =>
    IO.println s!"sides {pop} {(par (popOf pop) P1069.sideRow).foldl (fun x y => x.zipWith (· + ·) y) (List.replicate 10 0)}"
  | ["twinopen", pop] =>
    IO.println s!"twinopen {pop} {(par (popOf pop) P1061.twinOpenRow).foldl (fun x y => x.zipWith (· + ·) y) [0, 0, 0]}"
  | ["openstart", pop, mem, own] =>
    IO.println s!"openstart {pop} mem={mem} own={own} {(par (popOf pop) (P1072.openRow (mem == "1") (own == "1"))).foldl (fun x y => x.zipWith (· + ·) y) (List.replicate 8 0)}"
  | _ => IO.println "usage"
