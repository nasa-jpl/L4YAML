module

public import Tests.AdversarialInstantiation.OnePropertyKey
import all Tests.AdversarialInstantiation.OnePropertyKey
import all Tests.AdversarialInstantiation.SpKeyRows
import all Tests.AdversarialInstantiation.SlotTokenRows
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.OnePropertyKey

/-!
# Item 991, step (1) — item 988's candidate row on a property whose suffix reads as a property, as a key

Tests only; no library edit.  Predictions, committed before the row is read:
* Z1: `!!t &a : b` is accepted and has one asked step (at `&a`), not a landing, with ONE candidate: offset 1
  (`!t` reads up to the cursor).  The same on `- !!t &a : b`.  So the row offers a candidate where B′ speaks.
* Z2: `&a!t x: y` and `!t&a x: y` have no asked step (one property token, then a scalar).
* Z3: no candidate at the saved key's column, none in front of the saved key; every candidate is behind it on
  its line.
* Z4: the full `TKeyFramesOn true` witness with `sp_key` at the candidate is NOT built: it stops at the entry
  conjunct (`TBlockMapEntry k sp_key … → TResumeFrames (TFreeStream sp_start sp_key) …`), whose `TFreeStream`
  would have to read a stream ending inside the tag.
-/

namespace Tests.AdversarialInstantiation.P991
open Tests.AdversarialInstantiation.P975 Tests.AdversarialInstantiation.P983 Tests.AdversarialInstantiation.P988

end Tests.AdversarialInstantiation.P991
