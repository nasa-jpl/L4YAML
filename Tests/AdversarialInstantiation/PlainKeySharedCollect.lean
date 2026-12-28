module

public import Tests.AdversarialInstantiation.PlainSidesCollect

/-!
# Item 1015 — the key-side and shared pieces of the bare `plain` step

The named hypotheses of `Tests/Guards/Proofs/PlainSidesSkeleton.lean` that item 1009 gave to this item: `KeyStop`
(restated), `ValStart`, `KeySaved`, and `LevelsCut`, `KeysKept`, `Behind`.  Each is rowed as it is to be proved before
any proof line; a sweep is a measurement, not a proof.

Predictions, written after reading the relation text and the skeleton and before any instrument or proof line.

* P1.  `ValStart` is FALSE as stated: it asks of every column, and at column 0 the zero-width start of line is a
  separation, so `Val 0 ⟨['#'], 0⟩` reads a comment that no blank, break or end starts.  No scanner step stands at
  column 0 behind a `:`, so every sweep reads 0.  Narrowest correction: ask it at `⟨r, col + 1⟩`.  No proof line.
* P2.  `KeySaved` is FALSE as stated at `a:b⏎c`: the grammar reads the key `a` in front of the `:`, the scanner's
  scalar runs to the second line, and the saved key is no longer on the scanner's line.  Narrowest correction:
  `KeyStop`'s condition, a blank, a break or the end behind the `:`.  No proof line.
* P3.  `KeyStop`, restated, is false at no row and does NOT close in its 24 lines: nothing proved says that the
  one-line plain the grammar reads in front of such a `:` ends where the scanner's scalar does.  Stopped.
* P4.  `LevelsCut`, `KeysKept` and `Behind` hold at every row and close together in 60 to 80 lines, under the stop
  of 98, on `bareFacts_singleQuoted`'s pattern.
* P5.  No population has a bare `plain` step from a state on the cursor twin at a non-member: the twin reads the
  whole input from the cursor.  The non-member side stays EMPTY.
* P6.  `cursor_plain_sides` asks `Hd CP` of the content character, which is false at a bare `plain` step whose
  scalar starts with `-`, `?` or `:` (`-a`): more than 0 such steps, none of them this item's to prove.
* P7.  No pin moves, `expectedLeaves` stays paid=49, and the suite build keeps 119 warning lines.
-/
