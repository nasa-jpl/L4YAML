module

public import Tests.AdversarialInstantiation.KeyInRows
public meta import Tests.AdversarialInstantiation.KeyInRows
public import Tests.AdversarialInstantiation.OpensFrameRowsCollect
public meta import Tests.AdversarialInstantiation.OpensFrameRowsCollect

/-! Item 1069: the negative control of the `KeyIn` twin and the sides of `KeepTokens`, on the runner, chained
behind `P1061.collect`.  The same rows the `#guard`s of `KeyInRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1069

def rowCtl : Bool := ctlRow P1061.directed == [310, 124, 54, 124, 0, 124, 0, 124, 0]
def rowSides : Bool := sideRow P1061.directed == [218, 0, 0, 0, 0, 0, 0, 0, 310, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1061.collect
  let state ← IO.mkRef ({ category := "P1069" } : Tests.TestCollector)
  check state "P1069 C the KeyIn twin reads false on the mutated state at 124 of 124 states in flow and at 0 outside, on the shallow walk at 124 of 124 with a stacked key and at 0 without" rowCtl
  check state "P1069 S at 218 steps that are no bracket each side of KeepTokens is false at 0; behind preprocessing the KeyIn twin is false at 0 of 310" rowSides
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1069
