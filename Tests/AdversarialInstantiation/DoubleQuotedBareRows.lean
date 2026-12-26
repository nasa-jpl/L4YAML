module

public import Tests.AdversarialInstantiation.NodeWalkRows
public meta import Tests.AdversarialInstantiation.NodeWalkRows

/-!
# Item 956 — `BareFacts .doubleQuoted` and `BareRead .doubleQuoted`: rows

Rows by the two statements' text (`Tests/Guards/Proofs/NodeWalkPrice.lean`), at the double-quoted steps outside flow
with no property in front, from a state on the cursor twin; neither statement takes membership, so members and
non-members are read alike.  The population is a compile-time `#guard` and a row of the runner's chain.  The columns are `P953.bareAt`'s: the scanner's facts, the flow node with comments
behind, the key a `:` follows, the key saved.  Searches over the grammar's mirror, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P956
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (bareAt front)

/-- double-quoted texts: empty, blanks, an escaped quote, a hex escape, an escaped break, continuation lines indented
and not, a blank line, a comment's and a key's text inside, a document marker on a continuation line -/
def quotes : List String :=
  ["\"q\"", "\"\"", "\"a b\"", "\"a\\\"b\"", "\"\\x41\"", "\"a\\\n b\"", "\"a\n b\"", "\"a\nb\"", "\"a\n\n b\"",
   "\"a # b\"", "\"a: b\"", "\"a\n--- b\"", "\"a\n  b\""]

def pop : List String :=
  let tails := ["", " ", " # c", ": c", " : c", ":", "\n: c", "x", "\n", " :\n c", ",", "\nb", "\n- b", "\n  x: y", " ]", "\n\"r\"", "\n...\n\"r\""]
  let ctx := ["", "- ", "k: ", "k:\n ", "? ", "- - ", "---\n", "--- ", "z\n...\n", "- k: ", "  ", "k:\n"]
  quotes.flatMap fun q => tails.flatMap fun t => ctx.map fun c => c ++ q ++ t

/-- steps of the arm outside flow with no property in front, from the cursor twin, at members then at non-members;
then the failures of the facts, the node's stop, the key's blanks, the key saved, members and non-members together -/
def row (rows : List String) : List Nat := Id.run do
  let mut r : Array Nat := Array.replicate 6 0
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 1 else 0
    for (s, s') in (steps i).1 do
      if front s == 0 && P868B.cursorB i s && armOf s == some .doubleQuoted then
        let bs := bareAt i s s'
        r := r.modify off (· + 1)
        for (j, k) in [(1, 2), (3, 3), (5, 4), (6, 5)] do
          if !bs.getD j true then r := r.modify k (· + 1)
  return r.toList

/-- the first inputs with a failure -/
def lost (rows : List String) (n : Nat := 6) : List String :=
  (rows.filter fun i => (steps i).1.any fun (s, s') =>
    front s == 0 && P868B.cursorB i s && armOf s == some .doubleQuoted &&
      [1, 3, 5, 6].any fun j => !(bareAt i s s').getD j true).take n

/-- 990 steps at members and no failure.  EMPTY: the non-member side (the cursor twin holds in front of no bare
double-quoted step of a non-member here). -/
def expected : List Nat := [990, 0, 0, 0, 0, 0]

#guard pop.length == 2652
#guard row pop == expected

open Tests

/-- item 953's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P953.collect
  let state ← IO.mkRef ({ category := "P956" } : Tests.TestCollector)
  check state "P956 B the double-quoted bare step on 2,652 directed inputs: 990 member steps from the cursor twin, the facts, the node's stop, the key's blanks and the key saved fail at none; no non-member step" (row pop == expected)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P956
