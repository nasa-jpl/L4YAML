module

public import Tests.AdversarialInstantiation.AheadRestNoColonCollect
public import Tests.AdversarialInstantiation.PlainKeySharedRows
public meta import Tests.AdversarialInstantiation.PlainKeySharedRows

/-!
# Item 1015 — the key-side and shared pieces of the bare `plain` step

The named hypotheses of `Tests/Guards/Proofs/PlainSidesSkeleton.lean` that item 1009 gave to this item: `KeyStop`
(restated), `ValStart`, `KeySaved`, and `LevelsCut`, `KeysKept`, `Behind`.  Each is rowed as it is to be proved before
any proof line; a sweep is a measurement, not a proof.

Predictions, written after reading the relation text and the skeleton and before any instrument or proof line.

* P1.  `ValStart` is FALSE as stated: it asks of every column, and at column 0 the zero-width start of line is a
  separation, so `Val 0 ⟨['#'], 0⟩` reads a comment that no blank, break or end starts.  No scanner step stands at
  column 0 behind a `:`, so every sweep reads 0.  Narrowest correction: ask it at `⟨r, col + 1⟩`.  No proof line.
* P2.  `KeySaved` is FALSE as stated at `a:b⏎c`: the grammar reads the key `a` in front of the `:`, the scanner's
  scalar runs to the second line, and the saved key is no longer on the scanner's line.  Narrowest correction:
  `KeyStop`'s condition, a blank, a break or the end behind the `:`.  No proof line.
* P3.  `KeyStop`, restated, is false at no row and does NOT close in its 24 lines: nothing proved says that the
  one-line plain the grammar reads in front of such a `:` ends where the scanner's scalar does.  Stopped.
* P4.  `LevelsCut`, `KeysKept` and `Behind` hold at every row and close together in 60 to 80 lines, under the stop
  of 98, on `bareFacts_singleQuoted`'s pattern.
* P5.  No population has a bare `plain` step from a state on the cursor twin at a non-member: the twin reads the
  whole input from the cursor.  The non-member side stays EMPTY.
* P6.  `cursor_plain_sides` (deleted by item 1049; `PlainSidesCorrected.cursor_plain_sidesR` since) asks `Hd CP` of the content character, which is false at a bare `plain` step whose
  scalar starts with `-`, `?` or `:` (`-a`): more than 0 such steps, none of them this item's to prove.
* P7.  No pin moves, `expectedLeaves` stays paid=49, and the suite build keeps 119 warning lines.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1015
open Tests.AdversarialInstantiation.P1015R (stepRow valRow directed)

/-- the step rows of this item's inputs, members: 17 node, 7 first key, 1 next key; non-members: 7, all off the twin.
`KeyStop` (column 3) and the shared three (6, 7, 8) are false at none, on or off the twin -/
def rowSteps : Bool :=
  (stepRow directed).1 == [[17, 6, 0, 0, 4, 0, 0, 0, 0, 3, 4, 0], [7, 7, 7, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], List.replicate 12 0, List.replicate 12 0, List.replicate 12 0,
    List.replicate 12 0, List.replicate 12 0, List.replicate 12 0, [7, 3, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0]]
#guard rowSteps

/-- **`KeySaved` as stated is false at `a:b⏎c`**: an implicit key `a` is read in front of the `:`, the scalar spans the
break and no key is saved on the scanner's line.  With a blank, a break or the end behind the `:` (column 5) it is false
at none. -/
def keySavedFalse : Bool :=
  let r := (stepRow ["a:b\nc"]).1
  r.head? == some [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] && ((stepRow directed).1.all fun x => x.getD 5 1 == 0)
#guard keySavedFalse

/-- **`ValStart` as stated is false at `b`**: at column 0 the start of the line is a separation, and `Val k` reads the
node `b`.  Right of column 0 (column 2 of the second and fourth rows), and behind a `:` (column 3), it is false at none. -/
def valStartFalse : Bool :=
  (valRow ["b"]).1.head? == some [2, 2, 2, 0] &&
    (valRow directed).1 == [[179, 179, 129, 0], [542, 278, 0, 0], [56, 56, 56, 0], [148, 79, 0, 0]]
#guard valStartFalse

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1012S.collect
  let state ← IO.mkRef ({ category := "P1015" } : Tests.TestCollector)
  check state "P1015 S `Behind`, `KeysKept`, `LevelsCut` and the restated `KeyStop` by side: false at no step, on or off the twin (directed inputs)" rowSteps
  check state "P1015 K `KeySaved` as stated is false at `a:b⏎c`; with a blank, a break or the end behind the `:`, at none" keySavedFalse
  check state "P1015 V `ValStart` as stated is false at `b` (column 0); right of column 0, at none" valStartFalse
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1015
