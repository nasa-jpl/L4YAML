module

public import Tests.AdversarialInstantiation.PhasePairRows
public meta import Tests.AdversarialInstantiation.PhasePairRows
public import Tests.AdversarialInstantiation.PhaseOuterRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseOuterRowsCollect

/-! Item 1081: the rows of `PhasePairRows` on the runner, chained behind `P1080.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1081

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1080.collect
  let state ← IO.mkRef ({ category := "P1081" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1081
