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
-/

namespace Tests.AdversarialInstantiation.P1012S
end Tests.AdversarialInstantiation.P1012S
