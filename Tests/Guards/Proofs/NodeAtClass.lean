/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# `TBlockNode` at a character class, from one statement (trial; the originals stay)

The shape: `NodeAt C R`, a block node whose separations end at the class `C` is empty or reads `R`.

## Predictions (written after reading the six copies and `node_shape`, before anything here compiled)

- P1 — the library already holds the class-free statement, `node_shape`; the parametric lemma is its restatement
  with the property-led alternative closed by "`C` is no property": 12 lines or fewer.
- P2 — of the six conclusions, three are instances as written (`node_pct`, `node_land`, `node_opens`); `node_ind`
  and `node_peel` are instances only after their left disjunct is weakened (they drop `e = []`), and `node_peel`
  stands at `PropP`, where the hypothesis on `C` is false; `node_bar` is NOT an instance: it has no `n ≤ a.col`
  premise and its `BarAt` reads the scalar's stop, which `NodeShape` does not keep.
- P3 — `node_pct` from the parametric lemma: the lemma and the discharge together are no shorter than the copy
  (24 lines), because the copy already is `node_shape` and a discharge.
- P4 — `node_bar` with its exact proposition is not derivable from the parametric lemma.
- P5 — an `Opener` instance needs a discharge of the three `Body` alternatives, 6 lines or fewer, and keeps the
  flow node; a fresh copy would be the same lines plus the 4 of the `node_shape` split.
- P6 — axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
