module

public import Tests.AdversarialInstantiation.PlainCorrectedCollect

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
  states from a loop of their own (`P…​.steps`, `stepsOf`, `stepsPrefix`, `stepsAll`, the guards' private `stepN`s);
  none of those is shown equal to `P930.steps` in this item.
* P7.  No pin moves in any guard file; `expectedLeaves` stays paid=49 open=23; `dead-census --check` stays green
  without a re-pin.
* P8.  suiterunner 869 / 0 / 151, eventscore 347 / 358, unmoved.
-/
