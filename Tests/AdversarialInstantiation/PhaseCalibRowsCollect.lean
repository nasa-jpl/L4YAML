module

public import Tests.AdversarialInstantiation.PhaseCalibRows
public meta import Tests.AdversarialInstantiation.PhaseCalibRows
public import Tests.AdversarialInstantiation.KeyInRowsCollect
public meta import Tests.AdversarialInstantiation.KeyInRowsCollect

/-! Item 1084: the rows of `PhaseCalibRows` on the runner, chained behind `P1069.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1084

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1069.collect
  let state ← IO.mkRef ({ category := "P1084" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1084
