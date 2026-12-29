module

public import Tests.AdversarialInstantiation.StepsPrefixCollect
public import Tests.AdversarialInstantiation.OwedSideRows
public meta import Tests.AdversarialInstantiation.OwedSideRows

/-! Item 1021: the standing instrument's rows on small inputs, pinned.  The predictions are in the item's entry of
`DOCS.md`, committed before this file. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1021
open Tests.AdversarialInstantiation.P1021R (row names nSides)

/-- this item's sides; item 1022's columns stand behind them and are pinned in `LoopFactCollect.lean` -/
def n1021 : Nat := 25
/-- per side with a step asked: its index and `[asked, false]` members, `[asked, false]` non-members -/
def read (rows : List String) : List (Nat × List Nat) :=
  ((((row rows).1.zip (List.range nSides)).take n1021).filter fun (x, _) => x.getD 0 0 + x.getD 2 0 > 0).map fun (x, k) => (k, x)

/-- the sides read false on a member's step, by name -/
def falseOn (rows : List String) : List String :=
  (((row rows).1.zip names).take n1021).filterMap fun (x, n) => if x.getD 1 0 > 0 then some n else none

/-- the pairs every new statement naming the consumed input or the saved key's line is read on -/
def pairs : List String := [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"]
/-- inputs that take each open content arm bare, behind a property and in flow -/
def arms : List String := ["&a b", "!t b", "&a\nb", "- &a !t b", "|\n a\n", "k: >\n a\n", "&a |\n b\n", "\"a\"", "'a'",
  "&a \"b\"", "!t 'b'", "\"a\": b", "&a 'b': c", "- &a b\n- *a", "&a b: *a", "[&a b, *a]", "{a: &b c, d: *b}", "&a *b", "&a\n*b"]

#guard names.length == nSides
/-- each of the eight pair inputs is reached: its steps in `P930.steps`, all read -/
def rowPairs : Bool := pairs.map (fun i => (P930.steps i).1.length) == [1, 2, 1, 1, 1, 1, 3, 3] &&
  read pairs == [(0, [7, 0, 0, 0]), (1, [7, 0, 0, 0]), (2, [7, 0, 0, 0]), (3, [7, 0, 0, 0]), (4, [7, 1, 0, 0]),
    (7, [11, 0, 0, 0]), (24, [13, 0, 0, 0])]
#guard rowPairs
/-- item 1019's ten members: the five `plain` sides at 16 steps, `KeySavedE`'s column not true at 2 (no key there) -/
def rowMembers : Bool := read P1019.inputs == [(0, [16, 0, 0, 0]), (1, [16, 0, 0, 0]), (2, [16, 0, 0, 0]),
  (3, [16, 0, 0, 0]), (4, [16, 2, 0, 0]), (7, [16, 0, 0, 0]), (24, [24, 0, 0, 0])] && falseOn P1019.inputs == [names[4]!]
#guard rowMembers
/-- the content arms: every side but `AliasPropAllowed` (no member's step) asked, none false at a member's step -/
def rowArms : Bool := (read arms).map (·.1) == (List.range n1021).filter (· != 21) && falseOn arms == [] &&
  (read arms).map (·.2.getD 0 0) == [3, 3, 3, 3, 3, 3, 3, 24, 11, 2, 1, 1, 1, 2, 2, 10, 8, 10, 3, 3, 3, 2, 11, 54]
#guard rowArms
/-- an alias behind a property is not a member: `PropStar`'s conclusion is false at its one step, and only there -/
def rowStar : Bool := (read ["&a *b"]).filter (·.2.getD 3 0 > 0) == [(16, [0, 0, 1, 1])]
#guard rowStar

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1020.collect
  let state ← IO.mkRef ({ category := "P1021" } : Tests.TestCollector)
  check state "P1021 P the eight pair inputs: 13 steps of `P930.steps`, each read; no side false but `KeySavedE`'s column at 1" rowPairs
  check state "P1021 M ten members: the plain sides at 16 steps, 0 false; `KeySavedE`'s column not true at 2" rowMembers
  check state "P1021 A nineteen inputs on the content arms: 24 of 25 sides asked, 0 false at a member's step" rowArms
  check state "P1021 S `&a *b`, not a member: `PropStar`'s conclusion false at its step" rowStar
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1021
