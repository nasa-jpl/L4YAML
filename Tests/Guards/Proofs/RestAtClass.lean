/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# `Rest` at a character class, stated once (trial; the originals stay)

The stem `rest` stands at four classes with one conclusion, `skipSep b = skipSep a`: `rest_pct`, `rest_bar`,
`rest_land` (`CP`), `rest_prop`.  The trial: one lemma parametric in the class `C`, the excluded production heads
an explicit hypothesis on `C`, and the copies re-derived from it.

## Predictions (written before the hypothesis was instantiated or anything compiled)

- P1 — the hypothesis on `C` is "no document marker stands where `C` holds" (`∀ q, Hd C q → ¬ SCForbidden q`):
  the two heads `Rest` can read are `...` and `---`.
- P2 — it holds at 8 of 9 classes: `Pct`, `BarP`, `CP`, `PropP`, `Q`, `IndP (ic d)`, opener (`[`, `{`), closer
  (`]`, `}`); it is FALSE at `PlainP`, witnesses `...` and `---`.
- P3 — the parametric lemma and its class-free core: 35 lines or fewer together; the four copies it reproduces
  sum to 135 lines.
- P4 — `rest_pct` and `rest_bar` are one-line corollaries with the originals' statements; so are `rest_prop` and
  `rest_land`, the last with its marker premise unused by the corollary... or used alone: `rest_land` does not
  need `Hd CP`.
- P5 — each class instance of the hypothesis costs 6 lines or fewer; all eight 45 lines or fewer.
- P6 — the `PlainP` instance costs 0 lines of class hypothesis: the class-free core takes the marker premise the
  plain leaf already carries; of the flip's 93 lines it replaces the `rest` share only, 10 lines or fewer.
- P7 — axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
- P8 — the whole file is under the 150-line stop.
-/
