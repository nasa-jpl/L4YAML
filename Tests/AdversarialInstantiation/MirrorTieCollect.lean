module

public import Tests.AdversarialInstantiation.OwedSideCollect
public import Tests.AdversarialInstantiation.KeyReplayCollect
public meta import Tests.AdversarialInstantiation.OwedSideCollect
public import Tests.AdversarialInstantiation.MirrorTieRows
public meta import Tests.AdversarialInstantiation.MirrorTieRows

/-! Item 1025: the pricing rows on small inputs, pinned.  The predictions are in the item's entry of `DOCS.md`,
committed before this file. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1025
open Tests.AdversarialInstantiation.P1025R

/-- inputs with no trace, each refused by `scan` -/
def others : List String := ["a: b: c", "- a\nb", "a\n: b", "&a *b", "a: [", "\"a", "a:\n\tb", "a: 'b"]

/-- from the start of the eight pair inputs and the empty input, the ends the mirror lists as `(characters left,
column, events)`: 8 in all, none on `:`, `? : a`, `? ::` and the empty input -/
def rowListed : Bool := inputs.map listed ==
  [[], [(1, 1, 0)], [(2, 1, 0)], [(2, 1, 0), (1, 2, 0), (0, 3, 0)], [(0, 1, 0)], [(1, 1, 0), (0, 2, 0)], [], [], []]
#guard rowListed
/-- each of the 8 has a compiled derivation (`key_colon`, `key_a`, `key_a_blank`, `key_a_a`) and is listed; a
position that is no end of a key is not -/
def rowHeld : Bool := held == List.replicate 8 true && !lists ⟨"a".toList, 0⟩ ⟨"a".toList, 0⟩ []
#guard rowHeld
/-- the pairs: 7 plain steps, `KeySavedE`'s column false at 1 (`a⏎a`) and no key listed there; a key in front of a
`:` with the end behind it listed at 2, the scanner's stop in front of each -/
def rowPairs : Bool := row P1021.pairs == ([[7, 1, 1, 0, 5, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]], ["", "a\na", "a\na", "", "a", "", "", ""])
#guard rowPairs
/-- item 1019's ten members: the column false at 2 of 16 steps, no key listed at either -/
def rowMembers : Bool := (row P1019.inputs).1 == [[16, 2, 2, 0, 11, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
#guard rowMembers
/-- item 1021's inputs on the content arms: 3 plain steps, the column true at each -/
def rowArms : Bool := (row P1021.arms).1 == [[3, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]
#guard rowArms
/-- eight inputs with no trace: 8 plain steps, the column true at each, a key listed at 5 with the stop in front -/
def rowOthers : Bool := (others.all fun i => (Tests.TraceEnum.traces i).isEmpty && (L4YAML.Scanner.scan i).toOption.isNone) &&
  (row others).1 == [[0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 3, 0, 0, 0]]
#guard rowOthers

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1026.collect
  let state ← IO.mkRef ({ category := "P1025" } : Tests.TestCollector)
  check state "P1025 L the pairs and the empty input from their start: the mirror lists 0, 1, 1, 3, 1, 2, 0, 0, 0 keys" rowListed
  check state "P1025 H 8 compiled `TImplicitKey` derivations, each in the mirror's list; a non-end is not" rowHeld
  check state "P1025 P the pairs: `KeySavedE`'s column false at 1 of 7 plain steps, no key listed there" rowPairs
  check state "P1025 M ten members: the column false at 2 of 16 plain steps, no key listed at either" rowMembers
  check state "P1025 A the content arms' inputs: 3 plain steps, the column true at each" rowArms
  check state "P1025 O eight inputs with no trace: 8 plain steps, the column true at each" rowOthers
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1025
