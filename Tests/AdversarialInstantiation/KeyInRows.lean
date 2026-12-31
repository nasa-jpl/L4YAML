module

public import Tests.AdversarialInstantiation.OpensFrameRows
public meta import Tests.AdversarialInstantiation.OpensFrameRows

/-!
# Item 1069 — the negative control of the `KeyIn` twin

Rows only, on every state of every input.  The control mutates the state (the live key set possible at slot 0) and
weakens the predicate (a stacked key walked one level too shallow); the twin `P1061.keyInB` must read false on both.
The sweeps are read by `lake -d suite exe startrestsweep keyctl POP`.
-/

@[expose] public section

open L4YAML L4YAML.Scanner

namespace Tests.AdversarialInstantiation.P1069
open P1061 (walk realFrom keyInB directed)
open P930 (steps)

/-- The state with its live key set possible at slot 0. -/
def atZero (s : ScannerState) : ScannerState := { s with simpleKey := { s.simpleKey with possible := true, tokenIndex := 0 } }

/-- `keyInB` with each stacked key walked at depth `j + 1`, one too shallow. -/
def shallowB (s : ScannerState) : Bool :=
  (!s.simpleKey.possible || (walk (realFrom s s.simpleKey.tokenIndex) 1).isSome) &&
  (s.simpleKeyStack.toList.reverse.zipIdx.all fun (k, j) => !k.possible || (walk (realFrom s k.tokenIndex) (j + 1)).isSome)

/-- states; in flow; in flow with a live key; with a possible stacked key; `keyInB` false; the mutated state false
in flow, outside; the shallow twin false with a possible stacked key, without -/
def ctlRow (rows : List String) : List Nat := Id.run do
  let mut n := Array.replicate 9 0
  for i in rows do
    for (s, _) in (steps i).1 do
      let fl := s.flowStack.size != 0
      let st := s.simpleKeyStack.toList.any (·.possible)
      n := (((n.modify 0 (· + 1)).modify 1 (· + fl.toNat)).modify 2 (· + (fl && s.simpleKey.possible).toNat)).modify 3 (· + st.toNat)
      n := ((n.modify 4 (· + (!keyInB s).toNat)).modify 5 (· + (fl && !keyInB (atZero s)).toNat)).modify 6 (· + (!fl && !keyInB (atZero s)).toNat)
      n := (n.modify 7 (· + (st && !shallowB s).toNat)).modify 8 (· + (!st && !shallowB s).toNat)
  return n.toList

/-! **N1, N2, N3 HELD** (predicted before the reading): of 310 states 124 are in flow, 54 of them with a live key, 124 with
a possible stacked key; `keyInB` is false at 0, on the mutated state at all 124 in flow and at 0 outside, and the
shallow twin is false at all 124 with a possible stacked key and at 0 without. -/
#guard ctlRow directed == [310, 124, 54, 124, 0, 124, 0, 124, 0]

/-- The twin of a bracket token. -/
def brB (t : L4YAML.Tests.Guards.PositionalStepFacts.PT) : Bool :=
  t.val == .flowSequenceStart || t.val == .flowSequenceEnd || t.val == .flowMappingStart || t.val == .flowMappingEnd

/-- steps that are no bracket; false there: the size, a bracket of `s'` not in `s` at its slot, the live key neither
kept nor fresh, the stacked keys, the kept front, a bracket of `s` moved, the flow; steps; `keyInB` false behind
preprocessing -/
def sideRow (rows : List String) : List Nat := Id.run do
  let mut n := Array.replicate 10 0
  for i in rows do
    for (s, s') in (steps i).1 do
      if let .ok (some (p, _)) := scanNextToken_preprocess s then
        n := (n.modify 8 (· + 1)).modify 9 (· + (!keyInB p).toNat)
      if P1061.cls s == some 2 then
        let A := s.tokens.toList; let B := s'.tokens.toList
        let brk := B.zipIdx.all fun (t, j) => !brB t || (A[j]?.map (·.val)) == some t.val
        let key := !s'.simpleKey.possible || (s.simpleKey.possible && s'.simpleKey.tokenIndex == s.simpleKey.tokenIndex) ||
          decide (A.length ≤ s'.simpleKey.tokenIndex)
        let front := B.take A.length == A || (s.simpleKey.possible && B.take s.simpleKey.tokenIndex == A.take s.simpleKey.tokenIndex)
        let keep := A.zipIdx.all fun (t, j) => !brB t || B[j]? == some t
        n := (((n.modify 0 (· + 1)).modify 1 (· + (decide (B.length < A.length)).toNat)).modify 2 (· + (!brk).toNat)).modify 3 (· + (!key).toNat)
        n := ((n.modify 4 (· + (s'.simpleKeyStack != s.simpleKeyStack).toNat)).modify 5 (· + (!front).toNat)).modify 6 (· + (!keep).toNat)
        n := n.modify 7 (· + (s'.flowStack != s.flowStack || s'.flowLevel != s.flowLevel).toNat)
  return n.toList

/-! **S HELD** (predicted 0 before the reading): at 218 steps that are no bracket each side is false at 0, and behind
preprocessing `keyInB` is false at 0 of 310. -/
#guard sideRow directed == [218, 0, 0, 0, 0, 0, 0, 0, 310, 0]

/-!
**The sweeps, read twice, identical** (`lake -d suite exe startrestsweep keyctl|sides f2|a2`):
`keyctl f2 [19977, 7193, 2992, 7193, 0, 7193, 0, 7193, 0]`, `keyctl a2 [22582, 5810, 3158, 5810, 0, 5810, 0, 5810, 0]`,
`sides f2 [15080, 0, 0, 0, 0, 0, 0, 0, 19977, 0]`, `sides a2 [19555, 0, 0, 0, 0, 0, 0, 0, 22582, 0]`.
-/

end Tests.AdversarialInstantiation.P1069
