module

public import Tests.AdversarialInstantiation.KeyStopDetInputs
public meta import Tests.AdversarialInstantiation.KeyStopDetInputs
public import Tests.AdversarialInstantiation.PhasePairRowsCollect
public meta import Tests.AdversarialInstantiation.PhasePairRowsCollect

/-! Item 1100: the rows of `KeyStopDetInputs` pinned and put on the runner, chained behind `P1081.collect`.  What a
twin says of the determinism statement and of `KeyStop` is proved, both ways, in `KeyStopDetRows.lean` (`det_iff`,
`keyStop_iff`).  Measurements, not proofs: the statement `PlainEndDet` is proved nowhere. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1100

/-- `detRow` over the 280 inputs: `[instances, a context inside flow, no plain on a side, asked and true, asked and
FALSE, inside flow with a false conclusion]` -/
def expectedDet : List Nat := [68724, 38180, 18528, 12016, 0, 1488]
/-- no false reading outside flow; the shortest false conclusion across flow -/
def expectedDetWitness : List (String × Nat) := [("", 0), ("[a]", 1)]
/-- `detOut` per input of `named`: `(position, length left behind the one end the four contexts outside flow agree on)` -/
def expectedNamed : List (List (Nat × Nat)) :=
  [[(0, 0), (2, 0)], [(0, 0), (3, 0)], [(0, 0), (2, 0)], [(0, 3), (3, 0)], [(0, 4), (4, 0)], [(0, 3), (3, 0)],
   [(0, 0), (1, 0), (2, 0)], [(0, 0), (2, 0), (3, 0)], [(0, 4), (4, 0)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 2)],
   [(0, 2)], [(0, 2)], [(0, 2), (2, 2)], [(0, 2), (2, 2)], [(0, 0), (2, 0)], [(0, 0), (2, 0)], [(0, 0), (2, 0)],
   [(0, 0), (2, 0)], [(0, 0), (2, 0)], [(0, 0), (1, 0)], [(0, 0), (1, 0)], [(0, 0), (1, 0)], [(0, 2), (2, 0)],
   [(0, 3), (3, 0)], [(0, 0)], [], [(0, 1)], [(0, 2), (2, 0)], [(0, 3), (3, 0)], [(0, 3)], [(0, 2)], [(2, 3), (5,
   0)], [(2, 0)], [(0, 8), (5, 3), (8, 0)], [(0, 15), (5, 10), (12, 3), (15, 0)], [(1, 3), (4, 0)], [(4, 3), (7,
   0)], [(3, 13), (8, 3), (11, 3), (13, 3), (16, 0)], [(3, 12), (8, 0), (11, 0), (13, 0), (14, 0), (15, 0)]]
/-- the same per input of `hard` -/
def expectedHard : List (List (Nat × Nat)) :=
  [[(0, 0), (2, 0)], [(0, 2)], [(0, 0), (3, 0)], [(0, 0), (3, 0)], [(0, 0), (1, 0)], [(0, 4), (4, 0)], [(0, 0),
   (1, 0), (2, 0), (3, 0)], [(0, 3), (1, 3), (4, 0)], [(0, 1), (2, 1)], [(0, 0), (2, 0), (3, 0)], [(0, 3), (1,
   3), (2, 3), (5, 0)], [(0, 3), (2, 3), (5, 0)], [(0, 5), (5, 0)], [(0, 4), (4, 0)], [(0, 6), (6, 0)], [(0, 3),
   (3, 0)], [(0, 2), (2, 0)], [(1, 0)], [(0, 2), (2, 0)], [(0, 0), (1, 0), (3, 0)], [(0, 3), (4, 0)], [(0, 6),
   (3, 3), (6, 0)], [(0, 3), (2, 3), (5, 0)], [(0, 6), (3, 3), (6, 0)], [], [], [], [], [(2, 0)], [(0, 3)], [(0,
   3), (1, 3), (4, 0)], [(0, 3), (1, 3), (4, 0)], [(0, 6), (6, 0)]]
/-- `detAt` per input of `inFlow`: the two contexts inside flow (the last two) end elsewhere than the four outside -/
def expectedInFlow : List (List (Nat × List (List Nat))) :=
  [[(1, [[0], [0], [0], [0], [1], [1]]), (3, [[0], [0], [0], [0], [1], [1]])], [(1, [[4], [4], [4], [4], [4],
   [4]]), (3, [[4], [4], [4], [4], [4], [4]]), (6, [[0], [0], [0], [0], [1], [1]])], [(1, [[0], [0], [0], [0],
   [1], [1]]), (2, [[0], [0], [0], [0], [1], [1]])], [(1, [[0], [0], [0], [0], [3], [3]]), (3, [[0], [0], [0],
   [0], [1], [1]])], [(1, [[4], [4], [4], [4], [4], [4]]), (4, [[0], [0], [0], [0], [1], [1]])], [(1, [[4], [4],
   [4], [4], [4], [4]]), (4, [[0], [0], [0], [0], [1], [1]])]]
/-- `detAt` at `a,b`, `a]b`, `a[b`, `a{b`, `a}b`: outside flow one end, the line's; inside flow another -/
def expectedIndicators : List (List (Nat × List (List Nat))) :=
  [[(0, [[0], [0], [0], [0], [2], [2]]), (2, [[0], [0], [0], [0], [0], [0]])], [(0, [[0], [0], [0], [0], [2],
   [2]]), (2, [[0], [0], [0], [0], [0], [0]])], [(0, [[0], [0], [0], [0], [2], [2]]), (2, [[0], [0], [0], [0],
   [0], [0]])], [(0, [[0], [0], [0], [0], [2], [2]]), (2, [[0], [0], [0], [0], [0], [0]])], [(0, [[0], [0], [0],
   [0], [2], [2]]), (2, [[0], [0], [0], [0], [0], [0]])]]
/-- `keyRow` over item 1050's 224 inputs, per class: `[steps, a key asks, yes, NO, yes asking nothing, the stop is
the `:`, blanks between]`.  264 steps; a key asks at 107, all yes. -/
def expectedKeyOld : List (List Nat) × List (String × Nat) :=
  ([[39, 23, 23, 0, 16, 23, 0], [174, 63, 63, 0, 111, 63, 0], [3, 1, 1, 0, 2, 1, 0], [16, 3, 3, 0, 13, 3, 0],
    [4, 3, 3, 0, 1, 3, 0], [27, 14, 14, 0, 13, 14, 0], [0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0]], [])
/-- the same over the 280 inputs: 330 steps; a key asks at 132, all yes -/
def expectedKeyAll : List (List Nat) × List (String × Nat) :=
  ([[39, 23, 23, 0, 16, 23, 0], [234, 84, 84, 0, 150, 84, 0], [3, 1, 1, 0, 2, 1, 0], [16, 3, 3, 0, 13, 3, 0],
    [4, 3, 3, 0, 1, 3, 0], [33, 18, 18, 0, 15, 18, 0], [0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0]], [])
/-- `keyAtStep` per input of `named`, the character dropped: `(step, the `:` asked, the stop, KeyStop)` -/
def expectedKeyNamed : List (List (Nat × List Nat × Nat × Bool)) :=
  [[(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 2, true)], [(0, [], 3, true)], [(0, [3],
   3, true), (2, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [3], 3, true), (2, [], 0, true)],
   [(0, [1], 1, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [2], 2, true)], [(0,
   [2], 2, true)], [(0, [], 0, true)], [(0, [2], 2, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0,
   true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)],
   [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [], [(0, [], 1, true)], [(0, [], 0, true)], [(0,
   [], 0, true)], [(0, [3], 3, true)], [(0, [2], 2, true)], [(1, [3], 3, true), (3, [], 0, true)], [(1, [], 0,
   true)], [(0, [8], 8, true), (2, [3], 3, true), (4, [], 0, true)], [(0, [15], 15, true), (2, [10], 10, true),
   (4, [3], 3, true), (6, [], 0, true)], [(0, [3], 3, true), (2, [], 0, true)], [(2, [3], 3, true), (4, [], 0,
   true)], [(4, [3], 3, true), (6, [], 0, true)], [(4, [], 0, true)]]
/-- the same per input of `hard` -/
def expectedKeyHard : List (List (Nat × List Nat × Nat × Bool)) :=
  [[(0, [], 0, true)], [(0, [], 1, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [], 0, true)], [(0, [4],
   4, true)], [(0, [], 0, true)], [(0, [3], 3, true), (2, [], 0, true)], [(0, [1], 1, true)], [(0, [], 0, true)],
   [(0, [3], 3, true), (2, [], 0, true)], [(0, [3], 3, true), (2, [], 0, true)], [(0, [3], 3, true), (2, [], 0,
   true)], [(0, [3], 3, true), (2, [], 0, true)], [(0, [3], 3, true), (2, [], 0, true)], [(0, [3], 3, true), (2,
   [], 0, true)], [(0, [], 2, true)], [], [(0, [], 2, true)], [(0, [], 0, true)], [(0, [3], 3, true), (2, [], 0,
   true)], [(0, [6], 6, true), (2, [3], 3, true)], [(0, [3], 3, true), (2, [], 0, true)], [(0, [6], 6, true), (2,
   [3], 3, true)], [], [], [], [], [(1, [], 0, true)], [(0, [3], 3, true)], [(0, [3], 3, true), (2, [], 0,
   true)], [(0, [3], 3, true), (2, [], 0, true)], [(0, [5], 5, true)]]
/-- per input of `inFlow`: `(plain steps outside flow, plain steps inside flow)` -/
def expectedKeyInFlow : List (Nat × Nat) := [(0, 1), (0, 2), (0, 1), (0, 2), (0, 2), (0, 2)]

def keyShort (i : String) : List (Nat × List Nat × Nat × Bool) := (keyAtStep i).map fun (n, _, k, e, b) => (n, k, e, b)

def rowA : Bool := detRow all == expectedDet && detWitness all == expectedDetWitness
def rowB : Bool := named.map detOut == expectedNamed && hard.map detOut == expectedHard &&
  ["a,b", "a]b", "a[b", "a{b", "a}b"].map detAt == expectedIndicators
def rowC : Bool := inFlow.map detAt == expectedInFlow &&
  inFlow.map (fun i => ((keyAtStep i).length, flowSteps i)) == expectedKeyInFlow
def rowD : Bool := keyRow oldAll == expectedKeyOld && oldAll.length == 224
def rowE : Bool := keyRow all == expectedKeyAll && all.length == 280
def rowF : Bool := named.map keyShort == expectedKeyNamed && hard.map keyShort == expectedKeyHard

def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1100 row A: the determinism statement `PlainEndDet` at every position of 280 inputs and the 36 pairs of contexts (68,724 instances): asked and true 12,016, asked and FALSE 0; not asked 38,180 (a context inside flow, 1,488 of them with a false conclusion) and 18,528 (no plain on a side)" rowA
  check state "P1100 row B: the 42 named inputs and the 33 hard ones: at each position where a plain starts the four contexts outside flow have ONE end no entry leaves; at `a,b` `a]b` `a[b` `a{b` `a}b` the two contexts inside flow end elsewhere" rowB
  check state "P1100 row C: inside flow (`[a b]`, `{a b: c}`, `[:a]`, ...): the statement is not asked, its conclusion fails across the contexts, and the scanner's plain steps there are not `KeyStop`'s" rowC
  check state "P1100 row D: `KeyStop` re-read with the twin tied both ways at the 264 plain steps outside flow of item 1050's 224 inputs: a key asks at 107, YES 107, NO 0; 157 ask nothing" rowD
  check state "P1100 row E: the same at the 330 steps of the 280 inputs: a key asks at 132, YES 132, NO 0, the stop being the `:` itself at all 132" rowE
  check state "P1100 row F: `KeyStop` per step of the named and hard inputs: the `:` asked, the stop, the reading" rowF

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1081.collect
  let state ← IO.mkRef ({ category := "P1100" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1100
