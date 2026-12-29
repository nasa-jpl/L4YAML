module

public import Tests.AdversarialInstantiation.StepsPrefixCollect
public meta import Tests.AdversarialInstantiation.StepsPrefixCollect
public import Tests.AdversarialInstantiation.KeyReplay
public import Tests.AdversarialInstantiation.KeyReplayRows
public meta import Tests.AdversarialInstantiation.KeyReplayRows
public import Tests.AdversarialInstantiation.KeyLine
public meta import Tests.AdversarialInstantiation.KeyLine

/-!
# Item 1026 — the saved key as a function of the tokens: PRICING ONLY

The candidate is a pair of library lemmas, in the shape of `indentReplay_of_prefix` and `flowReplay_of_prefix`:
`simpleKey.possible` and `simpleKey.pos` are a fold of the token array (with positions), at every state of a scan
and at every preprocessed state behind one.  Nothing of the candidate is proved here.

Predictions, written after reading `saveSimpleKey`, `scanValuePrepare`, `scanValueClearKey`, the four flow
dispatchers, `KeySlot.lean`, `IndentReplay`/`FlowReplay`'s statements, items 919, 1019, 1020 and the probe's
`CursorDependence.md`, and before any instrument line of this item was written, compiled or run.

* P1.  The fold (placeholder: saved at its position; `.key`, `.value`, `.flowEntry`, a document marker, a block
  scalar: none; a flow open pushes and clears; a flow close pops) gives `simpleKey.possible` at every state
  `P930.steps` reaches: 0 failures, members and non-members.
* P2.  The same fold gives `simpleKey.pos`, all three of `line`, `col`, `offset` (the probe did not read `offset`),
  with `default` where no key is possible: 0 failures.
* P3.  At the preprocessed states (`scanNextToken_preprocess` of a reached state): 0 failures of either.
* P4.  The four pairs.  `:`/`::` and `? : a`/`? ::`: the token arrays of the paired states differ, so the pair
  does not test a function of the tokens; the statement holds at every state of all four inputs.  `a⏎a`/`a a`
  and `a`/`a `: the same tokens at the last state, the same `possible` and `pos`, 0 failures; `keyOk` differs on
  the first of the two (it reads the cursor's line, which the candidate does not mention).
* P5.  `KeySlot`: it says nothing of `possible`, and of `pos` only through `tokenIndex`.  Among reached states with
  a possible key, the token at `tokenIndex` is a placeholder at `pos` in all of them, and `tokenIndex` is the fold's
  own index in all of them; `KeySlot`'s exception (`simpleKeyAllowed ∧ ¬ inFlow`) is taken, with `SlotOf` false, at
  0 reached states.
* P6.  (c): neither the skeleton's `example` nor what item 1017's piece 4 (`noColon_saved`) reads of the key
  compiles from the candidate alone; each compiles from the candidate at the preprocessed state and ONE more
  hypothesis on the tokens (the last token is a placeholder at the cursor).  Both are already given, with no
  candidate, by the landed `preprocess_saved_key_post` and `preprocess_saved_key_offset_post`.  `KeySavedE`'s
  scanner half: the candidate rewrites `simpleKey.pos.col` to the fold and gives nothing of `keyOk`.
* P7.  Analogues, proof lines of every lemma of the module by build: `IndentReplay` 700 within 100, `FlowReplay`
  560 within 100.  Price of the pair: 420 proof lines; stop 630.
* P8.  `lake -d suite build`: 3368 jobs within 2 (3350 and 18, item 1020's shape: three modules in the runner's
  library, one executable, one audit library); 119 warning lines.
* P9.  `adversarialinstantiation` 66104 / 66104 (+8 rows for `P1026`).
* P10.  No pin moves in any guard file; `expectedLeaves` stays paid=49 open=23; suiterunner 869 / 0 / 151;
  eventscore 347 / 358.
* P11.  Axioms of every new lemma: the standard three or fewer; no `native_decide` site, inherited or new.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1026
open Tests.AdversarialInstantiation.P1026R (row pair pairs)

/-- the counts of `P1026R.row` and whether the statement columns (2, 3, 4 at the reached states; 6, 7, 8 at the
preprocessed ones) and the budget column (18) are all zero -/
def read (rows : List String) : List (List Nat) × Bool :=
  let r := (row rows).1
  (r, r.all fun x => [2, 3, 4, 6, 7, 8, 18].all fun k => x.getD k 0 == 0)

/-- item 1019's ten inputs, all members: 34 reached and 24 preprocessed states, 18 with a possible key -/
def rowMembers : Bool :=
  read P1019.inputs == ([[10, 34, 0, 0, 0, 24, 0, 0, 0, 18, 0, 0, 1, 2, 19, 0, 0, 10, 0, 0, 16, 0],
    List.replicate 22 0], true)
#guard rowMembers

/-- four non-members: two with no step, three whose last state is one where the scanner errs -/
def rowNonMembers : Bool :=
  read ["a\nb: c", "}", "[", "\uFEFF\uFEFF"] == ([List.replicate 22 0,
    [4, 6, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0, 1, 4, 0, 3, 1, 0, 2, 5, 0]], true)
#guard rowNonMembers

/-- the empty input: the seed alone, no key possible, `pos` is `default`, no preprocessed state -/
def rowEmpty : Bool :=
  read [""] == ([[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0], List.replicate 22 0], true)
#guard rowEmpty

/-- `}`, rejected at the seed: no step follows; the preprocessed state behind the seed is read too -/
def rowRejected : Bool :=
  read ["}"] == ([List.replicate 22 0, [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0]], true)
#guard rowRejected

/-- flow collections, nested, as keys and as values: the fold's push and pop -/
def rowFlow : Bool :=
  read ["[a, b]: c", "{a: [b, c], d: e}", "[a, {b: c}]", "? [a]\n: b", "[a: b, c]", "[[a]]: b"] ==
    ([[6, 55, 0, 0, 0, 49, 0, 0, 0, 27, 0, 0, 0, 0, 11, 0, 0, 6, 0, 0, 28, 0], List.replicate 22 0], true)
#guard rowFlow

/-- block scalars and document markers: the tokens that leave no key -/
def rowClears : Bool :=
  read ["|\n a\nb: c", "a: |\n b\nc: d", "--- a\n...\nb: c", "a\n---\nb"] ==
    ([[3, 18, 0, 0, 0, 15, 0, 0, 0, 8, 0, 0, 0, 0, 12, 0, 0, 3, 0, 0, 10, 0],
      [1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0]], true)
#guard rowClears

/-- `:`/`::` and `? : a`/`? ::`: the last states' tokens differ, so the pair is no test of a function of the tokens;
the states that do share their tokens (1, 2) share the key, and the candidate holds at every state of the four -/
def pairsApart : Bool := [pair ":" "::", pair "? : a" "? ::"] == [[1, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0]]
#guard pairsApart

/-- `a⏎a`/`a a` and `a`/`a `: the same tokens at the last states and the same key; on the first pair the cursor's
line differs at one pair of states, and with it `possible && pos.line == line`, which the candidate does not state -/
def pairsSame : Bool := [pair "a\na" "a a", pair "a" "a "] == [[2, 0, 1, 1, 0, 0, 1], [2, 0, 0, 0, 0, 0, 1]]
#guard pairsSame

/-! the addition: wording (A), `P1026L.SavedAt` and `P1026L.KeptAt` by `decide` -/

/-- item 1019's ten members: 24 steps, 19 from a save, `SavedAt` and `KeptAt` false at 0; a key still possible
behind 18, off the cursor's line at 2; of the 5 other steps `SavedAt` is false at all 5 (the hypothesis is used) -/
def lineMembers : Bool :=
  (P1026L.row P1019.inputs).1 == [[10, 24, 19, 0, 18, 0, 2, 2, 1, 0, 0, 5, 5, 0], List.replicate 14 0]
#guard lineMembers

/-- four non-members: 2 steps, both from a save; 2 last states with a key allowed where no step follows -/
def lineNonMembers : Bool :=
  (P1026L.row ["a\nb: c", "}", "[", "\uFEFF\uFEFF"]).1 ==
    [List.replicate 14 0, [4, 2, 2, 0, 1, 0, 1, 1, 1, 2, 0, 0, 0, 0]]
#guard lineNonMembers

/-- the empty input (no step, no preprocessed state) and `}` (rejected at the seed, a key allowed behind its
preprocessing, `SavedAt` holds there) -/
def lineEdges : Bool :=
  (P1026L.row ["", "}"]).1 == [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
#guard lineEdges

/-- the four pairs, per input: steps from a save; `SavedAt` false; a key possible behind; `KeptAt` false; the line
moved; `possible && pos.line == line` false.  `a⏎a` against `a a`: the same saved key, the line moved on the first -/
def linePairs : Bool :=
  (pairs.map fun (i, j) => (P1026L.one i, P1026L.one j)) ==
    [([1, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0]), ([1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 0, 0]),
      ([1, 0, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0]), ([3, 0, 1, 0, 0, 0], [2, 0, 1, 0, 0, 0])]
#guard linePairs

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1020.collect
  let state ← IO.mkRef ({ category := "P1026" } : Tests.TestCollector)
  check state "P1026 M ten members: `KeyReplay` at 34 reached and 24 preprocessed states, 0 off" rowMembers
  check state "P1026 N four non-members: 0 of 6 reached and 0 of 5 preprocessed states off" rowNonMembers
  check state "P1026 E the empty input: the seed, no key possible, `pos` is `default`" rowEmpty
  check state "P1026 R `}`: rejected at the seed, the fold holds at it and behind its preprocessing" rowRejected
  check state "P1026 F flow collections: the saved key set aside at an open and taken back at a close, 0 of 104 off" rowFlow
  check state "P1026 C block scalars and document markers: 0 of 37 off" rowClears
  check state "P1026 P1 `:`/`::`, `? : a`/`? ::`: the tokens differ; states with the same tokens have the same key" pairsApart
  check state "P1026 P2 `a⏎a`/`a a`, `a`/`a `: the same tokens, the same key; the line differs, the key does not" pairsSame
  check state "P1026 LM ten members: the saved key is the cursor at 19 steps from a save, kept behind 18, 0 off" lineMembers
  check state "P1026 LN four non-members: 2 steps and 2 last states with a key allowed, 0 off" lineNonMembers
  check state "P1026 LE the empty input and `}`: no step; the key allowed behind `}` is saved at the cursor" lineEdges
  check state "P1026 LP the four pairs: `a⏎a` moves the line and `a a` does not; the saved key is the same" linePairs
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1026
