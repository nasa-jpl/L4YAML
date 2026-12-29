module

public import Tests.AdversarialInstantiation.OwedSideCollect
public meta import Tests.AdversarialInstantiation.OwedSideCollect
public import Tests.AdversarialInstantiation.MirrorTieCollect

/-! Item 1022: the six columns of the two loop facts `StaysOnLine` and `EndNoEntry` behind item 1021's 25, pinned on
small inputs before either fact is proved.  The predictions are in the item's entry of `DOCS.md`, committed before
this file; `LoopFactTie.lean` says what a column shows of its constant. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1022
open Tests.AdversarialInstantiation.P1021R (row names nSides)
open Tests.AdversarialInstantiation.P1021 (n1021 pairs)

/-- the six columns, each `[asked, false]` members, `[asked, false]` non-members -/
def read (rows : List String) : List (List Nat) := (row rows).1.drop n1021
/-- per input, the six columns' `[asked, false]` over its steps, members and non-members together -/
def per (rows : List String) : List (List (List Nat)) :=
  rows.map fun i => (read [i]).map fun x => [x.getD 0 0 + x.getD 2 0, x.getD 1 0 + x.getD 3 0]

/-- members beside the pairs: keys, a `:` inside a plain, a comment, two lines, a nested key -/
def members : List String := P1019.inputs ++ ["a b: c", "a:b: c", "a  \t: b", "- a\n  b: c", "a\n b\n", "? a\n: b"]
/-- inputs with no trace: the scan goes through (`a: b: c`, `a\n\tb: c`, …) or is rejected at a step -/
def others : List String := ["a: b: c", "a\n\tb: c", "- a\nb", "a\n- b", "\"a", "a: [", "a: 'b", "a\t:\"", "--- a\n--- b: c\n--- :"]
/-- no step at all, or none behind the last state -/
def none_ : List String := ["", " ", "\n", "#"]

/-- one input's six columns: `k` steps asked and none false -/
def ok (k : Nat) : List (List Nat) := List.replicate 6 [k, 0]
/-- one input's six columns where its one plain spans two lines: the first two false, the third not asked -/
def two : List (List Nat) := [[1, 1], [1, 1], [0, 0], [1, 0], [1, 0], [1, 0]]

/-- the four pairs: 7 plain steps; `a⏎a` alone reads both constants' columns false, `:` has no plain step -/
def rowPairs : Bool := per pairs == [ok 0, ok 1, two, ok 1, ok 1, ok 1, ok 1, ok 1] &&
  read pairs == [[7, 1, 0, 0], [7, 1, 0, 0], [6, 0, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0]]
#guard rowPairs
/-- sixteen inputs with a trace, 26 plain steps: `EndNoEntry`'s column is false at 3 members' steps, each a plain on
two lines; on the kept line it is false at none; the two loop statements and the hypothesis at none -/
def rowMembers : Bool := per members == [ok 1, two, ok 1, ok 2, ok 4, ok 1, ok 1, two, ok 1, ok 3, ok 2, ok 2, ok 2,
    two, two, ok 2] &&
  read members == [[25, 3, 1, 1], [25, 3, 1, 1], [22, 0, 0, 0], [25, 0, 1, 0], [25, 0, 1, 0], [25, 0, 1, 0]]
#guard rowMembers
/-- nine inputs with no trace, 11 plain steps -/
def rowOthers : Bool := per others == [ok 2, two, ok 2, two, ok 0, ok 1, ok 1, ok 1, ok 2] &&
  read others == [[2, 1, 9, 1], [2, 1, 9, 1], [1, 0, 8, 0], [2, 0, 9, 0], [2, 0, 9, 0], [2, 0, 9, 0]]
#guard rowOthers
/-- the empty input and three with no plain step: nothing asked, so nothing read -/
def rowNone : Bool := per none_ == [ok 0, ok 0, ok 0, ok 0] && read none_ == List.replicate 6 [0, 0, 0, 0]
#guard rowNone
#guard names.length == 31 && (names.drop n1021).length == 6

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1025.collect
  let state ← IO.mkRef ({ category := "P1022" } : Tests.TestCollector)
  check state "P1022 P the four pairs, 7 plain steps: both constants' columns false at `a⏎a` only; on the kept line `EndNoEntry`'s false at 0 of 6" rowPairs
  check state "P1022 M sixteen members, 26 plain steps: `EndNoEntry`'s column false at 3 members' steps, 0 of 22 on the kept line" rowMembers
  check state "P1022 O nine inputs with no trace, 11 plain steps: the columns false at 2, 0 of 9 on the kept line" rowOthers
  check state "P1022 N the empty input and three with no plain step: 0 asked" rowNone
  check state "P1022 L the loop's line under a colon end: 0 false of 44 plain steps" ((read (pairs ++ members ++ others)).getD 3 [] == [34, 0, 10, 0])
  check state "P1022 C the stop at a colon and no structural step: 0 false of 44 plain steps each" ((read (pairs ++ members ++ others)).drop 4 == [[34, 0, 10, 0], [34, 0, 10, 0]])
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P1022
