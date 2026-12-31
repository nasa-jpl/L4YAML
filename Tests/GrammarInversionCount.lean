/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Inversions of a production at its first character, counted (reading only; nothing proved)

An *inversion* here is a lemma under `Tests/` whose statement takes a derivation of a grammar relation
(`TBlockNode`, `TBlockIndented`, `TFlowNode`, `Node`, `Head`, `Tails`, `Rest`, ...) and a fact about the first
character behind the separation (`Hd C`), and names no scanner step.  Its pair is (relation, class `C`).

## Predictions (written before any reading)

- P1 — the pin `expectedLeaves` on this tree: 72 leaves, 50 paid, 22 open, `here` 5/18.
- P2 — inversions in the proof closure of the five paid `here` leaves: 5 lemmas or fewer, 80 lines or fewer,
  5% or less of that closure's `Tests/` lines: the paid leaves (markers, `,`, directive, block scalar) walk no node.
- P3 — inversions in all of `Tests/Guards/Proofs`, paid or not: 25 to 45 lemmas, 500 to 900 lines, 10 to 16
  distinct pairs over 3 to 5 classes.
- P4 — the 13 open `here` arms need about 45 pairs (8 relations by 9 classes, not all meeting); the lemmas on the
  tree cover 12 or fewer of them, all in the content class.
- P5 — of the 933 open lines of the plain leaf (item 1035), 25 to 40% (230 to 370) are inversions.
- P6 — the build of this module's targets exits 0.
-/
