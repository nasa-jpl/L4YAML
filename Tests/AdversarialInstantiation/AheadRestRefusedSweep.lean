module
public import Tests.AdversarialInstantiation.AheadRestRefused
public meta import Tests.AdversarialInstantiation.AheadRestRefused
open Tests.AdversarialInstantiation

/-! Item 1012's rows on the populations too large for the build: `lake -d suite exe aheadrestrefused refused p926`.
Read by hand, twice; not a gate.  A search on Boolean mirrors, not a proof. -/

def basePop : String → List String
  | "p926" => P926.pop | "two" => P957.two | "pinned" => P957.shapes ++ P957.opens ++ P957.named
  | "directed" => P1012.directed
  | "probe" => P1003.probe | "probeline" => P1003.probeLine
  | _ => []

/-- `POP-undeclared`: the population with `!t` read `!e!t`. -/
def popOf (p : String) : List String :=
  match p.splitOn "-" with
  | [q, "undeclared"] => P1012.undeclared (basePop q)
  | [q, "doubled"] => (basePop q).map ("%TAG ! a\n%TAG ! a\n---\n" ++ ·)
  | [q, "later"] => (basePop q).map (· ++ "\n---\n!e!x c")
  | _ => basePop p

def modeOf : String → Option (List String → List P1012.Cell)
  | "outcomes" => some P1012.outcomes | "sides" => some P1012.bySide | "refused" => some P1012.refusedBySide
  | "refusedfull" => some P1012.refusedFull | "full" => some P1012.full
  | "uncleared" => some P1012.unclearedByFact | "alone" => some P1012.factAlone
  | "cls" => some P1012.refusedByCls | "left" => some P1012.refusedByLeft | "inputs" => some P1012.inputsByCls
  | "askedcls" => some P1012.askedByCls
  | _ => none

public def main (args : List String) : IO UInt32 := do
  match args with
  | [mode, pop] =>
    match modeOf mode, popOf pop with
    | some f, rs@(_ :: _) =>
      let h := f rs
      let (a, n) := h.foldl (fun (a, n) c => (a + c.yes, n + c.no)) (0, 0)
      IO.println s!"{mode} {pop}: {rs.length} inputs, {h.length} classes, rows ({a}, {n})"
      for c in h do IO.println s!"{mode} {pop} ({c.yes}, {c.no}) {c.key} | {repr c.yesFirst} | {repr c.noFirst}"
      return 0
    | _, _ => pure ()
  | _ => pure ()
  IO.println "aheadrestrefused (outcomes|sides|refused|refusedfull|full|uncleared|alone|cls|left|inputs|askedcls) POP; POP: p926 two pinned probe probeline directed; POP-undeclared"
  return 1
