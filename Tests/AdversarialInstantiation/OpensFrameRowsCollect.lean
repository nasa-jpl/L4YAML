module

public import Tests.AdversarialInstantiation.OpensFrameRows
public meta import Tests.AdversarialInstantiation.OpensFrameRows
public import Tests.AdversarialInstantiation.PhaseEndRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseEndRowsCollect

/-! Item 1061: the rows of the frames of `Opens` and of the walk, on the runner, chained behind `P1065.collect`.
The same rows the `#guard`s of `OpensFrameRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1061
open L4YAML.Tests.Guards.OwedStatement (afterNode)

def rowFrame : Bool := frameRow directed == [310, 0, 51, 41, 218, 0, 0, 0]
def rowWalk : Bool :=
  (walkRow directed).take 2 == [310, 0] && (walkRow directed)[2]! > 0 && (walkRow directed).drop 3 == [0, 0, 0]
def rowPlain : Bool := walk [plainTok] 0 == some 0 &&
  (afterNode ([plainTok] ++ [plainTok, plainTok]) 0).length == 2 && (afterNode [plainTok, plainTok] 0).length == 1

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1065.collect
  let state ← IO.mkRef ({ category := "P1061" } : Tests.TestCollector)
  check state "P1061 F 310 states of 52 inputs: the KeyIn twin false at 0; frame violated at 0 of 51 opener, 41 closer, 218 other steps" rowFrame
  check state "P1061 W target_closed false at 0; afterNode_walk false at d = 0 at some split, at d = 1, 2, 3 at 0" rowWalk
  check state "P1061 R a single plain token in front refutes afterNode_walk at d = 0" rowPlain
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1061
