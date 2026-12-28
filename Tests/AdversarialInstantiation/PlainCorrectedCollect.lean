module

public import Tests.AdversarialInstantiation.PlainKeySharedCollect
public import Tests.AdversarialInstantiation.PlainCorrectedRows
public meta import Tests.AdversarialInstantiation.PlainCorrectedRows

/-!
# Item 1019 — the corrected key-side statements of the bare `plain` step, priced

Pricing only: no priced statement is proved, nothing is paid.  The two refutations of the statements as item 1009
wrote them are the only proofs (`Tests/Guards/Proofs/PlainSidesCorrected.lean`).

Predictions, written after reading the skeleton, the relation text and the rows of items 1009 and 1015, and before
any instrument ran or any line of this item was compiled.

* P1.  `¬ PlainSides.ValStart` compiles on the stated constant in 5 lines or fewer, at `⟨['b'], 0⟩`, through the
  comments alternative of `Val` (the start of a line is a separation and no comment line need follow), not through
  the node `b` item 1015 named.  Axioms: at most the standard three.
* P2.  `¬ PlainSides.KeySaved i s s'` compiles on the stated constant at `a:b⏎c`, `s` and `s'` the first step of
  `P930.steps`, in 40 lines or fewer and with no `native_decide`: the key reading in 15 lines or fewer, the scanner's
  side by kernel evaluation.
* P3.  Item 1009's own instrument (`P1009C.sideRow`) reads, at `b`: 1 step, column 15 (`ValStart`) 0; at `a:b⏎c`:
  1 step on the node side, column 9 (`KeySaved`) 1, column 15 0.  So the cause of the `KeySaved` 0 is the input sets
  and the cause of the `ValStart` 0 is the column's test; both of item 1015's inferences are CONFIRMED.
* P4.  `plainsidesweep sides w 3` reads the side counts 26,232 / 13,097 / 248 again and 0 in column 9 in every row:
  `w 3` holds no step where `KeySaved` as stated is false.
* P5.  The skeleton reassembles from `ValStart` asked at `⟨r, col + 1⟩` and `KeySaved` asked under
  `colonEnd r = true`, with no new hypothesis and 8 changed proof lines or fewer.
* P6.  The corrected statements are false at 0 rows: `ValStart` at 0 of the 2,573,356 readings right of column 0,
  `KeySaved` at 0 of the 4,497 steps where it is asked (item 1015's five input sets).  Only one direction of a tie
  between twin and constant compiles (the twin's conclusion gives the constant's instance); the other needs the
  grammar's mirror complete, which nothing proves.
* P7.  `KeyStop`'s two missing scanner facts are false at 0 rows each; their prices are 90 lines (the scalar stays
  on its line) and 70 lines (no plain step leaves the scanner's stop); item 1016's `RouteA` needs the second.
* P8.  The audit finds 19 or more instrument columns that read a Bool twin of a stated constant in items 1009, 1013,
  966, 1014 and 1015 together (9 in item 1009, 6 in item 1015, 2 in item 1014, 1 or more in each of items 1013 and
  966), and no compiled tie for any of them.
* P9.  The lemma that every state of `P930.steps i` satisfies `ScanPrefix i` is false at 0 rows and costs 45 lines;
  its seed agrees with `scanSeed` by unfolding.
* P10.  No pin moves, `expectedLeaves` stays paid=49, the suite build keeps 119 warning lines.
* P11.  The revised price of the `here × plain` leaf is between 500 and 650 lines, against 389.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1019
open Tests.AdversarialInstantiation.P1019R (stepRow prefixRow)

/-- this item's witnesses and their members beside them -/
def inputs : List String := ["b", "a:b\nc", "a:", "k: a", "k: v\nj: w", "a #", "a\n...", "a\nb", "a:{", "- a: b\n- c"]

/-- the rows that hold a step, in front of the empty ones -/
def top (r : List (List Nat) × List String) (k : Nat) : List (List Nat) × Bool :=
  (r.1.take k, (r.1.drop k).all fun x => x.all (· == 0))

/-- `P1019R.stepRow` on the ten inputs: `KeySaved` as stated false at 1 node step, corrected at none of 5 keys;
the two scanner facts as first stated false at 1 and 1 node step, at no key -/
def rowSteps : Bool :=
  top (stepRow inputs) 3 ==
    ([[11, 2, 0, 1, 0, 0, 0, 1, 1, 1, 2, 0, 0, 9], [4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
      [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]], true)
#guard rowSteps

/-- `a:b⏎c`: the one step reads a key at the `:` with no blank, break or end behind it; `KeySaved` false,
`KeySavedE` not asked -/
def keySavedAt : Bool := top (stepRow ["a:b\nc"]) 1 == ([[1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]], true)
#guard keySavedAt

/-- `a #`: an in-line entry leaves the scanner's stop (the `#`), none leaves the end of the content -/
def stopEntryAt : Bool := top (stepRow ["a #"]) 1 == ([[1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1]], true)
#guard stopEntryAt

/-- `a⏎...`: a next line leaves the scanner's stop, and it is a marker line -/
def stopLineAt : Bool := top (stepRow ["a\n..."]) 1 == ([[1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]], true)
#guard stopLineAt

/-- `k: v⏎j: w`: the second key's step moves the line from the state's in front of preprocessing (column 10) and
not from the preprocessed state's (column 6) -/
def lineAt : Bool :=
  top (stepRow ["k: v\nj: w"]) 3 ==
    ([[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]], true)
#guard lineAt

/-- every state of the sweeps' `P930.steps` is a `stepN` of `scanSeed`: 0 of 39 off it, members and non-members,
2 inputs the scanner rejects -/
def prefixStates : Bool :=
  (prefixRow (inputs ++ ["a\nb: c", "}", "["])).1 == [[10, 34, 0, 0, 10, 0, 0], [3, 5, 0, 0, 3, 2, 0]]
#guard prefixStates

/-- item 1009's own instrument on item 1015's two witnesses: 1 node step each, no key side, so its `ValStart`
and `KeySaved` columns are asked at neither -/
def oldInstrument : Bool :=
  top (P1009C.sideRow ["b"]) 1 == ([[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]], true) &&
    top (P1009C.sideRow ["a:b\nc"]) 1 == ([[1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1]], true)
#guard oldInstrument

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1015.collect
  let state ← IO.mkRef ({ category := "P1019" } : Tests.TestCollector)
  check state "P1019 S `KeySaved` as stated false at 1 node step of ten inputs, with a blank, a break or the end behind the `:` at none of 5 keys" rowSteps
  check state "P1019 K `a:b⏎c`: `KeySaved` false at the one step, the corrected statement not asked" keySavedAt
  check state "P1019 E `a #`: an in-line entry leaves the scanner's stop, none leaves the end of the content" stopEntryAt
  check state "P1019 L `a⏎...`: a next line leaves the scanner's stop, a marker line" stopLineAt
  check state "P1019 N `k: v⏎j: w`: the scalar's line is the preprocessed state's, not the state's in front of it" lineAt
  check state "P1019 P every state of `P930.steps` is a `stepN` of `scanSeed` (39 states, 13 inputs)" prefixStates
  check state "P1019 O item 1009's instrument on `b` and `a:b⏎c`: a node step each, no key side read" oldInstrument
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1019
