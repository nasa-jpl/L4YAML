module

public import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.AheadRestNoColon

@[expose] public section

/-!
# Item 1017 — `SideAheadRest`: the search for an asked step without `NoColon`, on the library's constant

Predictions, written before any build or reading on the integration base 04d8e184 (item 1012 in the library).  A draft of the
proof exists over a test-tree `NoColon` of the same text (383 lines); these are predictions of its repeat on the constant.

* M1: the search, deciding `StreamBridge.NoColon` itself, repeats the earlier reading: 324,170 asked steps on the exhaustive
  sets, 173,070 of them with the key saved at the property, none without `NoColon`; none on the nested levels.  Read twice,
  byte-identical.
* M2: the draft builds over the library's `NoColon`, `prop_step`, `noColon_prop` and `aheadFree_of_noColon` with no change to its
  proof text beyond names: 383 lines, over the stop of 150.  How it lands is a ruling, not taken here.
* M3: `sideAheadRest : ∀ input, SideAheadRest input` with the statement as the library has it, no hypothesis; its axioms are
  `sideAheadSeq`'s, no `native_decide` written.
* M4: nothing feeds `TraceSides` from the test tree: 25 / 21 / 4 stays, no library file changes, no pin moves.
-/
