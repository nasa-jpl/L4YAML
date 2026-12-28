module

public import Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck

@[expose] public section

/-!
# Item 1012 — `aheadRest` under a successful scan: what the premise adds, and the refusal of the `:`

Predictions, written before any build of this file.  `scan input = .ok tokens` gives that no state of the scan steps to an
error (the coordinator's `step_ok_of_scan`).

* C1: the premise adds nothing at the refused rows: `ColonKey` reads the `:`'s dispatch as a hypothesis, so a dispatch that
  errors gives `ColonKey` with no fact of the scan, and the proof that it errors is owed with the premise or without it.
* C2: the refusal is one lemma at the state behind the scalar, over four facts of it (the value's line, the `---`'s line, the
  sequence's column, a tab before the key), with no premise on where the key was saved; at most 45 lines.
* C3: `PropAheadFree` holds at `Prop` level at the first witness of each refusal, by evaluation and C1, no scan premise.
* C4 (written after C2 was built, before its rows were read): the four facts hold of the state behind the scalar at every
  refused row, 495, 576 and 372.  They hold of the state behind the property at every asked row no premise of `PropAheadFree`
  clears; not at every asked row (a run that ends its line is cleared by `PropOwed`), so the induction along the run carries
  them only on the property's own line.
-/

namespace Tests.AdversarialInstantiation.P1012S
end Tests.AdversarialInstantiation.P1012S
