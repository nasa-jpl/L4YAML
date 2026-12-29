module

/-!
# Item 1026 — the saved key as a function of the tokens: PRICING ONLY

The candidate is a pair of library lemmas, in the shape of `indentReplay_of_prefix` and `flowReplay_of_prefix`:
`simpleKey.possible` and `simpleKey.pos` are a fold of the token array (with positions), at every state of a scan
and at every preprocessed state behind one.  Nothing of the candidate is proved here.

Predictions, written after reading `saveSimpleKey`, `scanValuePrepare`, `scanValueClearKey`, the four flow
dispatchers, `KeySlot.lean`, `IndentReplay`/`FlowReplay`'s statements, items 919, 1019, 1020 and the probe's
`CursorDependence.md`, and before any instrument line of this item was written, compiled or run.

* P1.  The fold (placeholder: saved at its position; `.key`, `.value`, `.flowEntry`, a document marker, a block
  scalar: none; a flow open pushes and clears; a flow close pops) gives `simpleKey.possible` at every state
  `P930.steps` reaches: 0 failures, members and non-members.
* P2.  The same fold gives `simpleKey.pos`, all three of `line`, `col`, `offset` (the probe did not read `offset`),
  with `default` where no key is possible: 0 failures.
* P3.  At the preprocessed states (`scanNextToken_preprocess` of a reached state): 0 failures of either.
* P4.  The four pairs.  `:`/`::` and `? : a`/`? ::`: the token arrays of the paired states differ, so the pair
  does not test a function of the tokens; the statement holds at every state of all four inputs.  `a⏎a`/`a a`
  and `a`/`a `: the same tokens at the last state, the same `possible` and `pos`, 0 failures; `keyOk` differs on
  the first of the two (it reads the cursor's line, which the candidate does not mention).
* P5.  `KeySlot`: it says nothing of `possible`, and of `pos` only through `tokenIndex`.  Among reached states with
  a possible key, the token at `tokenIndex` is a placeholder at `pos` in all of them, and `tokenIndex` is the fold's
  own index in all of them; `KeySlot`'s exception (`simpleKeyAllowed ∧ ¬ inFlow`) is taken, with `SlotOf` false, at
  0 reached states.
* P6.  (c): neither the skeleton's `example` nor what item 1017's piece 4 (`noColon_saved`) reads of the key
  compiles from the candidate alone; each compiles from the candidate at the preprocessed state and ONE more
  hypothesis on the tokens (the last token is a placeholder at the cursor).  Both are already given, with no
  candidate, by the landed `preprocess_saved_key_post` and `preprocess_saved_key_offset_post`.  `KeySavedE`'s
  scanner half: the candidate rewrites `simpleKey.pos.col` to the fold and gives nothing of `keyOk`.
* P7.  Analogues, proof lines of every lemma of the module by build: `IndentReplay` 700 within 100, `FlowReplay`
  560 within 100.  Price of the pair: 420 proof lines; stop 630.
* P8.  `lake -d suite build`: 3368 jobs within 2 (3350 and 18, item 1020's shape: three modules in the runner's
  library, one executable, one audit library); 119 warning lines.
* P9.  `adversarialinstantiation` 66104 / 66104 (+8 rows for `P1026`).
* P10.  No pin moves in any guard file; `expectedLeaves` stays paid=49 open=23; suiterunner 869 / 0 / 151;
  eventscore 347 / 358.
* P11.  Axioms of every new lemma: the standard three or fewer; no `native_decide` site, inherited or new.
-/
