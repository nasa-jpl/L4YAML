module

public import Tests.AdversarialInstantiation.HereDirectiveRows
public meta import Tests.AdversarialInstantiation.HereDirectiveRows

/-!
# Item 959 — `BareFacts .singleQuoted` and `BareRead .singleQuoted`: rows

Rows by the two statements' text (`Tests/Guards/Proofs/NodeWalkPrice.lean`), at the single-quoted steps outside flow
with no property in front, from a state on the cursor twin; neither statement takes membership.  The columns of
`row` are `P953.bareAt`'s: the scanner's facts, the flow node with comments behind, the key a `:` follows, the key
saved.

A single-quoted scalar's end is not a function of its text: at a `''` the grammar also reads the scalar that stops
at the first quote of the pair.  `quoteRow` is the row of the three statements that pick the scanner's reading
(the `''` reading): the scanner stops in front of no `'`; a flow node the grammar stops in front of a `'` has no
comments behind; a key the grammar stops in front of a `'` has no blanks-then-`:` behind.  Its second column is the
side on which the statement without its hypothesis fails.  Searches over the grammar's mirror and the Bool twin
`P868B.cursorB`, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P959
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (bareAt front propPop)

/-- single-quoted texts: empty, blanks, a `''` inside, alone, at either end and across a line, continuation lines
indented and not, a blank line, a comment's and a key's text inside, a document marker on a continuation line, a
backslash, a `"` -/
def quotes : List String :=
  ["'q'", "''", "'a b'", "'a''b'", "''''", "'q''q'", "'''a'", "'a'''", "'a\n b'", "'a\nb'", "'a\n\n b'",
   "'a # b'", "'a: b'", "'a\n--- b'", "'a\n  b'", "'a\\'", "'\"'", "'a''\n ''b'"]

def pop : List String :=
  let tails := ["", " ", " # c", ": c", " : c", ":", "\n: c", "x", "\n", " :\n c", ",", "\nb", "\n- b", "\n  x: y",
    " ]", "\n'r'", "\n...\n'r'", "'", "'r'", " 'r'"]
  let ctx := ["", "- ", "k: ", "k:\n ", "? ", "- - ", "---\n", "--- ", "z\n...\n", "- k: ", "  ", "k:\n"]
  quotes.flatMap fun q => tails.flatMap fun t => ctx.map fun c => c ++ q ++ t

def bare (i : String) (s : ScannerState) : Bool :=
  front s == 0 && P868B.cursorB i s && armOf s == some .singleQuoted

/-- steps of the arm outside flow with no property in front, from the cursor twin, at members then at non-members;
then the failures of the facts, the node's stop, the key's blanks, the key saved, members and non-members together -/
def row (rows : List String) : List Nat := Id.run do
  let mut r : Array Nat := Array.replicate 6 0
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 1 else 0
    for (s, s') in (steps i).1 do
      if bare i s then
        let bs := bareAt i s s'
        r := r.modify off (· + 1)
        for (j, k) in [(1, 2), (3, 3), (5, 4), (6, 5)] do
          if !bs.getD j true then r := r.modify k (· + 1)
  return r.toList

def atQuote (m : SurfPos) : Bool := m.chars.head? == some '\''

/-- **The `''` reading.**  Bare steps; those at which the grammar reads a flow node or a key's scalar that stops in
front of a `'` (the hypotheses dropped: the stop is then not the scanner's); the scanner's stop in front of a `'`;
such a node with comments behind; such a key's scalar with blanks then a `:` behind. -/
def quoteRow (rows : List String) : List Nat := Id.run do
  let mut r : Array Nat := Array.replicate 5 0
  for i in rows do
    for (s, s') in (steps i).1 do
      if bare i s then
        let q := skipSep (surf i s)
        let nodes := ((List.range (i.length + 2)).flatMap fun n =>
          (Tests.TraceEnum.tFlowNode n .flowOut q).map (·.1)).filter atQuote
        let keys := ((Tests.TraceEnum.tFlowNode 0 .blockKey q).map (·.1)).filter atQuote
        r := r.modify 0 (· + 1)
        if !nodes.isEmpty || !keys.isEmpty then r := r.modify 1 (· + 1)
        if atQuote (surf i s') then r := r.modify 2 (· + 1)
        if nodes.any fun m => !(Tests.TraceEnum.sSLComments m).isEmpty then r := r.modify 3 (· + 1)
        if keys.any fun m => (Tests.TraceEnum.gopt Tests.TraceEnum.sSepInLine m).any
            (·.chars.head? == some ':') then r := r.modify 4 (· + 1)
  return r.toList

/-- the first inputs with a failure -/
def lost (rows : List String) (n : Nat := 6) : List String :=
  (rows.filter fun i => (steps i).1.any fun (s, s') =>
    bare i s && [1, 3, 5, 6].any fun j => !(bareAt i s s').getD j true).take n

/-- 1,683 steps at members and no failure.  EMPTY: the non-member side (the cursor twin holds in front of no bare
single-quoted step of a non-member here). -/
def expected : List Nat := [1683, 0, 0, 0, 0, 0]

/-- Of the 1,683 steps the grammar reads a node or key that stops in front of a `'` at 687; the scanner stops in
front of none; no such node has comments behind and no such key blanks then a `:`. -/
def expectedQuote : List Nat := [1683, 687, 0, 0, 0]

#guard pop.length == 4320
#guard row pop == expected
#guard quoteRow pop == expectedQuote
-- EMPTY: the two-property population has no bare single-quoted step (each is behind a property).
#guard row (propPop .singleQuoted) == [0, 0, 0, 0, 0, 0]

open Tests

/-- item 958's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P952.collect
  let state ← IO.mkRef ({ category := "P959" } : Tests.TestCollector)
  check state "P959 B `BareFacts .singleQuoted` and `BareRead .singleQuoted` on 4,320 directed inputs: 1,683 member steps, no failure of the facts, the node's stop, the key's blanks or the key saved" (row pop == expected)
  check state "P959 Q the `''` reading: the grammar stops in front of a `'` at 687 of 1,683 steps, the scanner at none; no such node has comments behind, no such key blanks then a `:`" (quoteRow pop == expectedQuote)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P959
