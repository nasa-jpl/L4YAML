module

public import Tests.AdversarialInstantiation.PlainCorrectedCollect
public meta import Tests.AdversarialInstantiation.PlainCorrectedCollect
public import Tests.AdversarialInstantiation.StepsPrefix
public import Tests.AdversarialInstantiation.StepsPrefixRows
public meta import Tests.AdversarialInstantiation.StepsPrefixRows

/-!
# Item 1020 — the sweeps' states are scan prefixes

One lemma, as item 1019 priced it:
`∀ i, (∀ p ∈ (P930.steps i).1, ScanPrefix i p.1 ∧ scanNextToken p.1 = .ok (some p.2)) ∧ ScanPrefix i (P930.steps i).2`.

Predictions, written after reading `P930.steps`, `ScanPrefix`, `scanSeed`, `stepN_prefix` and item 1019's entry, and
before any instrument ran or any line of this item was compiled.

* P1.  The statement is false at 0 rows: members, non-members, rejected inputs, the empty input, and the last state
  of every input (where no step follows).  No witness, no stop.
* P2.  The proof is 35 lines or fewer (item 1019's price: 55; stop: 82), with no added hypothesis: the seed equals
  `scanSeed` in 4 lines or fewer, the loop's invariant in 25 or fewer, the assembly in 6 or fewer.  It goes through
  `ScanPrefix.step` on the loop's own variables and does not need the loop to be `stepN`.
* P3.  Axioms of every new lemma: `propext`, `Classical.choice`, `Quot.sound` or fewer; no `native_decide` site,
  inherited or new.
* P4.  `lake -d suite build`: 3336 jobs (3332 and 4: three modules and one library), within 2; 119 warning lines.
* P5.  `adversarialinstantiation` 66096 / 66096 (+5 rows for `P1020` over 66091).
* P6.  The tie covers, by build, the row functions of 30 landed modules of `Tests/AdversarialInstantiation/`, within
  3: those whose definition reaches `P930.steps`.  It does not cover 8 or more landed modules that take scanner
  states from a loop of their own (`P….steps`, `stepsOf`, `stepsPrefix`, `stepsAll`, the guards' private `stepN`s);
  none of those is shown equal to `P930.steps` in this item.
* P7.  No pin moves in any guard file; `expectedLeaves` stays paid=49 open=23; `dead-census --check` stays green
  without a re-pin.
* P8.  suiterunner 869 / 0 / 151, eventscore 347 / 358, unmoved.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1020
open Tests.AdversarialInstantiation.P1020R (row)

/-- the counts of `P1020R.row` and whether a statement column (2, 3, 4, 9) and the budget column (8) are all zero -/
def read (rows : List String) : List (List Nat) × Bool :=
  let r := (row rows).1
  (r, r.all fun x => [2, 3, 4, 8, 9].all fun k => x.getD k 0 == 0)

/-- item 1019's ten inputs, all members: 24 pairs, each last state one where the scan ends -/
def rowMembers : Bool :=
  read P1019.inputs == ([[10, 24, 0, 0, 0, 0, 0, 10, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true)
#guard rowMembers

/-- four non-members: two with no pair, three whose last state is one where `scanNextToken` errs, one (`[`) where
the scan ends -/
def rowNonMembers : Bool :=
  read ["a\nb: c", "}", "[", "\uFEFF\uFEFF"] ==
    ([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 2, 0, 0, 0, 2, 3, 1, 0, 0]], true)
#guard rowNonMembers

/-- the empty input, a member: no pair, and the seed is a state where the scan ends -/
def rowEmpty : Bool := read [""] == ([[1, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true)
#guard rowEmpty

/-- `}`, rejected at the seed: no pair, no step follows, and the seed is the state the statement speaks of -/
def rowRejected : Bool := read ["}"] == ([[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 1, 0, 0, 0]], true)
#guard rowRejected

/-- a leading byte-order mark, alone and in front of `a`: the loop's seed has consumed it as `scanSeed` has -/
def rowBom : Bool :=
  read ["\uFEFF", "\uFEFFa"] == ([[2, 1, 0, 0, 0, 1, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true)
#guard rowBom

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1019.collect
  let state ← IO.mkRef ({ category := "P1020" } : Tests.TestCollector)
  check state "P1020 M ten members: 24 pairs of `P930.steps`, each a step from a `stepN` of `scanSeed`, the last states too" rowMembers
  check state "P1020 N four non-members: 0 of 2 pairs and 0 of 4 last states off, 3 last states where the scanner errs" rowNonMembers
  check state "P1020 E the empty input: no pair, the seed is the last state and the scan ends there" rowEmpty
  check state "P1020 R `}`: rejected at the seed, no pair, no step follows" rowRejected
  check state "P1020 B a leading byte-order mark: the loop starts where `scanSeed` does, 0 off" rowBom
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1020
