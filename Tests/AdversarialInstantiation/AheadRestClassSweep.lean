module
public import Tests.AdversarialInstantiation.AheadRestClasses
public meta import Tests.AdversarialInstantiation.AheadRestClasses
public import Tests.AdversarialInstantiation.KeyRunIndex
open Tests.AdversarialInstantiation

/-! Item 1003's rows on the populations too large for the build: `lake exe aheadrestsweep classes p926`,
`aheadrestsweep base two`, `aheadrestsweep flip two`.  Read by hand, twice; not a gate.  A search on
Boolean mirrors, not a proof. -/

def popOf : String → List String
  | "p926" => P926.pop | "two" => P957.two | "shapes" => P957.shapes | "named" => P957.named | "opens" => P957.opens
  | "probe" => P1003.probe | "probeline" => P1003.probeLine
  | _ => []

public def main (args : List String) : IO Unit := do
  match args with
  | ["mid", pop] =>
    IO.println (P976.midReport pop (if pop == "pinned" then P957.shapes ++ P957.opens ++ P957.named else popOf pop))
  | [mode, pop] =>
    let rs := popOf pop
    let h := P1003.hist (mode == "flip") (mode == "classes") rs
    let h := if mode == "classes" then h.filter fun x => P957.sideOf x.1 == "aheadRest" else h
    IO.println s!"{mode} {pop}: {rs.length} inputs, {h.length} rows"
    for (l, a, n, ex) in h do IO.println s!"{mode} {pop} ({a}, {n}) {l} {repr ex}"
  | _ => IO.println "aheadrestsweep (classes|base|flip|mid) POP; POP: p926 two shapes named opens (mid: also p975 pinned probe probeline)"
