module
public import Tests.AdversarialInstantiation.PropKeyRows
public meta import Tests.AdversarialInstantiation.PropKeyRows
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P1004 Tests.AdversarialInstantiation

/-! Item 1004's rows on the populations too large for the build: `lake exe propkeysweep hist two` and the
like; `histr`: the same rows on the refused inputs.  Read by hand, twice; not a gate.  A search on Boolean mirrors, not a proof. -/

def popOf : String → List String
  | "pop2" => P918.pop2 | "pop3" => P918.pop 3 | "p926" => P926.pop | "flow" => P928.flowPop
  | "deep" => P948.deep | "p901" => P901.pop 5 | "p901f" => P901.popF 5
  | "two" => two | "pinned" => pinned
  | _ => []

public def main (args : List String) : IO Unit := do
  match args with
  | ["hist", pop] =>
    IO.println s!"size {pop} {(popOf pop).length} accepted {((popOf pop).filter (P869.cls · == 0)).length}"
    let acc := (popOf pop).filter (P869.cls · == 0)
    let prs := acc.flatMap fun r => (rows r).map fun l => (l, r)
    let ls := prs.map (·.1)
    for l in ls.eraseDups.mergeSort (· ≤ ·) do
      let w := if (l.splitOn "silent").length > 1 then s!" first {repr ((prs.find? (·.1 == l)).map (·.2))}" else ""
      IO.println s!"hist {pop} {ls.count l} {l}{w}"
  | ["histr", pop] =>
    let ls := ((popOf pop).filter (P869.cls · != 0)).flatMap rows
    IO.println s!"size {pop} refused {((popOf pop).filter (P869.cls · != 0)).length}"
    for l in ls.eraseDups.mergeSort (· ≤ ·) do
      IO.println s!"histr {pop} {ls.count l} {l}"
  | ["examples", pop, pat] => IO.println s!"examples {pop} {repr (examples pat 4 (popOf pop))}"
  | _ => IO.println "propkeysweep hist POP | histr POP | examples POP PATTERN; POP: pop2 pop3 p926 flow deep p901 p901f two pinned"
