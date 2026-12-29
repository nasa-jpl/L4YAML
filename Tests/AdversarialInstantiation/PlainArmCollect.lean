module

public import Tests.AdversarialInstantiation.LoopFactCollect
public meta import Tests.AdversarialInstantiation.LoopFactCollect

/-! Item 1024: the conjunct `scanNextToken_dispatchStructural p c = .ok none` of `Arm.At`'s `.plain` case, read at
EVERY plain step of `P930.steps`: inside flow and behind a property too, where item 1022's column `plain: no
structural step` asks the bare steps outside flow only.  `structB` is the conjunct and `sel .plain` holds wherever
`Arm.plain.At` does (`PlainArmAudit.lean`), so a false reading here is a step the restated arm would lose. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1024
open L4YAML.Scanner
open Tests.AdversarialInstantiation.P1021R (sel structB)
open Tests.AdversarialInstantiation.P1021 (pairs)

/-- one input: plain steps, those where the conjunct is false, all steps where it is false -/
def read (i : String) : List Nat :=
  let ps := (P930.steps i).1.filterMap fun (s, s') => match scanNextToken_preprocess s with
    | .ok (some (p, c)) => some (sel .plain p c s', structB p c) | _ => none
  [(ps.filter (·.1)).length, (ps.filter fun x => x.1 && !x.2).length, (ps.filter (!·.2)).length]
def sums (rows : List String) : List Nat := (rows.map read).foldl (List.zipWith (· + ·)) [0, 0, 0]

/-- the plain steps inside flow and behind a property -/
def fronts : List String := ["[a\nb]", "{a: b, c}", "[? a: b]", "&x a: b"]

def rowPairs : Bool := pairs.map read == [[0, 0, 0]] ++ List.replicate 7 [1, 0, 0]
#guard rowPairs
def rowThree : Bool := ["[a: b]", "- a", "a: b"].map read == [[2, 0, 0], [1, 0, 0], [2, 0, 0]]
#guard rowThree
def rowFronts : Bool := fronts.map read == [[1, 0, 0], [3, 0, 0], [2, 0, 0], [2, 0, 0]]
#guard rowFronts
/-- the column discriminates: at `---` and `...` it is false, and neither is a plain step -/
def rowMarkers : Bool := read "--- a\n..." == [1, 0, 2]
#guard rowMarkers
/-- item 1022's members, and its inputs with no trace or rejected at a step -/
def rowLists : Bool := (sums P1022.members).take 2 == [26, 0] && (sums P1022.others).take 2 == [11, 0]
#guard rowLists
def rowNone : Bool := P1022.none_.map read == List.replicate 4 [0, 0, 0]
#guard rowNone

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1022.collect
  let state ← IO.mkRef ({ category := "P1024" } : Tests.TestCollector)
  check state "P1024 P the four pairs: the conjunct false at 0 of 7 plain steps" rowPairs
  check state "P1024 T `[a: b]`, `- a`, `a: b`: false at 0 of 5 plain steps" rowThree
  check state "P1024 F inside flow and behind a property: false at 0 of 8 plain steps" rowFronts
  check state "P1024 S `---` and `...`: false at both, neither a plain step" rowMarkers
  check state "P1024 L members and inputs with no trace: false at 0 of 26 and 0 of 11 plain steps" rowLists
  check state "P1024 N the empty input and three with no plain step: 0 asked" rowNone
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P1024
