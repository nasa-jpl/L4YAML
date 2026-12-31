module

public import Tests.AdversarialInstantiation.PlainReadingClasses
public meta import Tests.AdversarialInstantiation.PlainReadingClasses
public import Tests.AdversarialInstantiation.PlainSideRows
public meta import Tests.AdversarialInstantiation.PlainSideRows
public import Tests.AdversarialInstantiation.ScalarPropCollect

/-!
# Item 1009 — the bare `plain` step by side: the rows of the build

`PlainReadingClasses`, `PlainBlankRows` and `PlainSideRows` on the inputs small enough for the build, pinned.  Searches
over the grammar's mirror, none proved against its `Prop`; the sweeps are read by `lake -d suite exe plainreadingsweep`
and `plainsidesweep`.  Kept apart from the rows so that the sweeps do not load the collector chain.

Predictions for the re-read on the base at `255268d7`, written before it ran.  L1: two passes of `blank` and of `sides`
are byte-identical.  L2: no number moves from the first reading, which predates item 977's text: a bare step reads
`BlockHead`'s other branch, and `hBl` reads comments only, so at most the sides behind a property could move.  L3: no
declaration instantiates `BareRead` at `.plain`.  L4: no pin moves, and the suite build has 119 warning lines.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1009
open Tests.AdversarialInstantiation.P970 (pinned)

/-- a side row's columns at one input, members and non-members added up over the four sides -/
def cell (i : String) (k : Nat) : Nat := ((P1009C.sideRow [i]).1.map (·.getD k 0)).sum

/-- **The key reading as first worded is false at `a:{`** (`KeyStop` with no condition on what is behind the `:`, which is
the key half of `NodeWalkPrice.BareRead .plain`): the scalar is `a:{`, and no blanks lead from its stop to the `:` behind
`a`.  Restated (`PlainSides.KeyStop`) it asks nothing there; at `a: {}` and `a:` both wordings hold and are asked. -/
def firstWordingFalse : Bool := cell "a:{" 0 == 1 && cell "a:{" 8 == 1

def restatedHolds : Bool :=
  cell "a:{" 14 == 0 && cell "a:{" 16 == 1 &&
    ["a: {}", "a:"].all fun i => cell i 8 == 0 && cell i 14 == 0 && cell i 16 + 1 == cell i 0
#guard firstWordingFalse
#guard restatedHolds

/-- part (a), members: 42 steps, 34 with a tail-completing reading, 8 without: 7 first keys, 1 next key -/
def rowClasses : Bool :=
  (classRow (pinned ++ ["a:", ":\n k: "])).1 == [[42, 34, 34, 8, 7, 1, 0, 0, 0, 0, 8, 0, 0], List.replicate 13 0]
#guard rowClasses

/-- part (b), the node sides and flow: the old `hBl` false (column 3) at 4 bare, 1 property and 3 flow steps, each with a
`#` at the scanner's stop (column 5 is 0); restated, and as `Done`, false at none (columns 6, 7) -/
def rowBlank : Bool :=
  let r := (P1009B.blankRow (pinned ++ ["a #", "a #c\n", "&x a #", "[a #\n]"])).1
  r.take 10 == [[36, 36, 6, 4, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], List.replicate 8 0,
    [8, 8, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], List.replicate 8 0, List.replicate 8 0,
    [20, 3, 3, 3, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0, 0]] && (r.drop 10).all (·.all (· == 0))
#guard rowBlank

/-- part (c), members by side: 36 node, 7 first key, 1 next key; column 2 (a reading below the floor's indentation ends
at the same place) at 16, `- a` one of them; column 8 (the first wording) at `a:{` only; 14 and 15 (`KeyStop`, `ValStart`)
at none -/
def rowSides : Bool :=
  let r := (P1009C.sideRow (pinned ++ ["a:{", "a:", ":\n k: ", "- a"])).1
  r.take 3 == [[36, 0, 16, 0, 0, 0, 0, 0, 1, 0, 35, 0, 0, 0, 0, 0, 36], 7 :: List.replicate 16 0, 1 :: List.replicate 16 0] &&
    (r.drop 3).all (·.all (· == 0))
#guard rowSides

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1013.collect
  let state ← IO.mkRef ({ category := "P1009" } : Tests.TestCollector)
  check state "P1009 A the bare plain steps no flow-node reading completes are implicit keys, first or next (directed inputs)" rowClasses
  check state "P1009 B the comments behind a plain scalar read as `Done` from the scanner's stop; the old `hBl` is false at `a #`" rowBlank
  check state "P1009 C the named hypotheses of the plain leaf's sides (`PlainSides`) by side: false at no step (directed inputs)" rowSides
  check state "P1009 K the key reading as first worded is false at `a:{`; restated it asks nothing there" (firstWordingFalse && restatedHolds)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1009
