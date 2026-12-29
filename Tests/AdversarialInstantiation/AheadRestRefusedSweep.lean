module
public import Tests.AdversarialInstantiation.AheadRestSideRows
public meta import Tests.AdversarialInstantiation.AheadRestSideRows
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
  | _ => basePop p

def modeOf : String → Option (List String → List P1012.Cell)
  | "outcomes" => some P1012.outcomes | "sides" => some P1012.bySide | "refused" => some P1012.refusedBySide
  | "refusedfull" => some P1012.refusedFull | "full" => some P1012.full
  | "uncleared" => some P1012.unclearedByFact | "alone" => some P1012.factAlone
  | "cls" => some P1012.refusedByCls | "left" => some P1012.refusedByLeft | "inputs" => some P1012.inputsByCls
  | "askedcls" => some P1012.askedByCls | "four" => some P1012S.four | "cases" => some P1012S.cases
  | _ => none

public def main (args : List String) : IO UInt32 := do
  match args with
  | "exhaust" :: k :: m :: sets =>
    for s in sets do
      let [al, n] := s.splitOn ":" | return 1
      let ps := if al == "wide" then P1017.wide else if al == "deep" then P1017.deep else P1017.props
      for (l, c, w) in P1017.exhaust ps n.toNat! k.toNat! m.toNat! do IO.println s!"{s} | {c} | {l} | {repr w}"
      (← IO.getStdout).flush
    return 0
  | ["nested"] =>
    for (l, c, w) in P1017.tallyOf P1017.steps P1017.nested do IO.println s!"nested | {c} | {l} | {repr w}"
    return 0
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
  IO.println "aheadrestrefused (outcomes|sides|refused|refusedfull|full|uncleared|alone|cls|left|inputs|askedcls|four|cases) POP; POP: p926 two pinned probe probeline directed; POP-undeclared\naheadrestrefused exhaust SHARD SHARDS (wide|deep|props):LENGTH ...\naheadrestrefused nested"
  return 1
