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

/-- Keys behind a property whose suffix reads as a property: openers × runs × keys, block, flow, later line. -/
def popSuf : List String :=
  ["", "- ", "a: ", "? ", "a:\n  ", "[", "{", "- - "].flatMap fun o =>
  ["!!t &a", "!!t", "&a!t", "!t&a", "!!t &a!u", "&a !!t", "!!t\n&a", "!!t &a\n", "&a!t !u", "!a!b &c", "&a&b !t"].flatMap fun r =>
  [" : b", " x: y", " x", " [x]: y", "", " x: y]", " x: y}"].map fun k => o ++ r ++ k
def expectedSuf : List (String × Nat) :=
  [("acc key cand=0 col=0 gram", 37), ("acc key cand=1 col=0 L", 22), ("acc key cand=1 col=0 gram", 184),
   ("ref key cand=0 col=0 gram", 5), ("ref key cand=1 col=0 L", 20), ("ref key cand=1 col=0 gram", 68)]
#guard popSuf.length == 616 && (popSuf.filter (accOf · == "acc")).length == 372
#guard candRows "!!t &a" == ["acc | 1 | key cand=1 col=0 gram"] && candRows "- !!t &a : b" == ["acc | 2 | key cand=1 col=0 gram"]
#guard candRows "!!t\n&a : b" == ["acc | 1 | key cand=1 col=0 L"]
#guard ["&a!t x: y", "!t&a x: y", "[!!t &a : b]"].all fun i => accOf i == "acc" && candRows i == []

public def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P988.collect
  let state ← IO.mkRef ({ category := "P991" } : Tests.TestCollector)
  check state "P991 `sp_key` candidates behind a property whose suffix reads as one (616 inputs)" (candTally popSuf == expectedSuf)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P991
