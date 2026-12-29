module

/-!
# Item 1026, addition — the saved key against the cursor's line, over the scanner state: PRICING ONLY

Wording (B), the fold of the tokens (`KeyReplay`), is shelved at its recorded price (700, stop 1050), not bought.
This file holds wording (A): the saved key over the scanner state along `ScanPrefix`, from the two landed lemmas
`preprocess_saved_key_post` and `preprocess_saved_key_offset_post`, stated against the cursor's line (what `keyOk`
reads).  Two statements: `AtSave`, at the preprocessed state behind a scan prefix with a key allowed outside flow
(possible, and `pos` is the cursor: line, col, offset); `Across`, at the state behind the step from it (if a key is
still possible there, its `pos` is the one saved).

Predictions for the addition, written after reading `noColon_saved` on the integration branch (not merged here),
`KeySavedE`, `StaysOnLine`, `SideKey` and the skeleton's `example`, and before any instrument line of the addition
was written, compiled or run.

* Q1.  `AtSave` is false at 0 preprocessed states with a key allowed outside flow (989,795 summed over the six
  populations), and it is PROVED by the two landed lemmas in 6 lines or fewer: 0 new library lines.
* Q2.  `Across` is false at 0 steps.
* Q3.  Behind a step from such a state a key is still possible at 55% of the steps, within 15 points.
* Q4.  Of those, the cursor's line is no longer the saved line at more than 0 and at most 5%; `keyOk` is false at
  exactly those.
* Q5.  The four pairs, per input: steps from a save; `AtSave` false; key possible behind; `Across` false; line
  moved; `keyOk` false.  `:` 1,0,0,0,0,0; `::` 1,0,1,0,0,0; `a⏎a` 1,0,1,0,1,1; `a a` 1,0,1,0,0,0; `a` and `a `
  1,0,1,0,0,0 each; `? : a` 3,0,1,0,0,0; `? ::` 2,0,1,0,0,0.
* Q6.  Callers.  (1) What `noColon_saved` reads of the key (`pos.offset` and `pos.col` at the preprocessed state)
  compiles from `AtSave`, and from the two landed lemmas with no candidate.  (2) The skeleton's `example` is
  already the landed lemmas; `KeySavedE` compiles from `Across` and THREE more hypotheses: a key is still possible
  behind the step, the cursor's line is the preprocessed one (`StaysOnLine`, item 1022), and the preprocessed
  column is the surface column the statement names.  (3) The `key` side: no statement of a preservation exists to
  compile against; `SideKey` is the open side itself.
* Q7.  Price of `Across`: 120 proof lines against `CursorReplay` (91 lemmas, 338 lines), stop 180; narrowed to a
  plain scalar's step, which is all `KeySavedE` asks: 25, stop 40.
* Q8.  `lake -d suite build`: 3374 jobs within 4; 119 warning lines.
* Q9.  `adversarialinstantiation` 66108 / 66108 (+4).
* Q10.  No pin moves; suiterunner 869 / 0 / 151; eventscore 347 / 358.
* Q11.  Axioms of every new lemma: the standard three or fewer; no `native_decide` site.
* Q12.  Recommendation: no library item is bought; two of the three callers follow from the two landed lemmas in a
  few lines each.
-/
