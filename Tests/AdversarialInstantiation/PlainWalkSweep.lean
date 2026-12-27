module
public import Tests.AdversarialInstantiation.PlainWalkRows
public meta import Tests.AdversarialInstantiation.PlainWalkRows
open Tests.AdversarialInstantiation.P970 Tests.AdversarialInstantiation L4YAML
open L4YAML.Tests.Guards.OwedStepSplit

/-! Item 970's rows on the populations too large for the build: `lake -d suite exe plainwalksweep cause w3` and the
like.  Read by hand, twice; not a gate. -/

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "pinned" => pinned
  | _ => (pinned ++ P953.propPop Arm.plain).eraseDups

def par {α : Type} (pop : List String) (f : List String → α) : List α :=
  ((P941.parts pop 64).map fun p => Task.spawn fun _ => f p).map (·.get)

public def main (args : List String) : IO Unit := do
  match args with
  | ["cause", pop] =>
    IO.println s!"cause {pop} {(popOf pop).length} {(par (popOf pop) causeRow).foldl (List.zipWith (· + ·)) (List.replicate 7 0)}"
  | ["tail", pop] =>
    let r := (par (popOf pop) tailRow).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 4 (List.replicate 7 0))
    IO.println s!"tail {pop} {(popOf pop).length} {r}"
  | _ => IO.println "plainwalksweep (cause|tail) POP; POP: w2 w3 pinned directed"
