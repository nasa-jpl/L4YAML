module

public import Tests.AdversarialInstantiation.PlainKeySharedCollect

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
end Tests.AdversarialInstantiation.P1019
