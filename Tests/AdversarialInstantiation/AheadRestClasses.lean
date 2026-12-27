module

public import Tests.AdversarialInstantiation.TraceSidePrice
public meta import Tests.AdversarialInstantiation.TraceSidePrice

@[expose] public section

/-!
# Item 1003 — `aheadRest`: the stops of item 957's walk by class, and the flip of `PropFull` to the key's own run

Predictions, written before any instrument ran and before the base build finished:

* P0: the base (`35b6acd3`) builds, exit 0, 118 lines beginning `warning:`.
* P1: item 957's counts repeat on this tree: 1170 stops on `P926.pop`, 688 on `P957.two`.
* P2: one class only.  Every stop stands behind a clear run (the walk's flag is set), and
  `PropRunOwed` holds there by its `PropFull` disjunct alone, with key reservations between the two
  properties (the first one is the previous node's).  Members 1170 and 688, non-members 0 and 0.
* P3: every stop is at an accepted input.
* P4: the flip (the `PropFull` disjunct of `PropRunOwed` and of `keyProps_of_props`' conclusion read
  on the key's own run: the last two tokens both properties, nothing between) breaks at most 6
  library declarations, restates 2 (`PropRunOwed`, `keyProps_of_props`), and gives no caller a premise.
* P5: on the flipped mirror the walk reads 0 stops on both populations.
* P6: the side does not close within 150 proof lines: at least 3 facts stay open behind the flip.
* P7: no pin moves but the test mirrors of `PropRunOwed`.
-/

namespace Tests.AdversarialInstantiation.P1003

end Tests.AdversarialInstantiation.P1003
