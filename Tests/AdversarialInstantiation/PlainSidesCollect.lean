module

public import Tests.AdversarialInstantiation.PlainReadingClasses
public meta import Tests.AdversarialInstantiation.PlainReadingClasses
public import Tests.AdversarialInstantiation.PlainSideRows
public meta import Tests.AdversarialInstantiation.PlainSideRows
public import Tests.AdversarialInstantiation.StartAtStreamRows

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

end Tests.AdversarialInstantiation.P1009
