module

public import Tests.AdversarialInstantiation.PhaseStepRows
public meta import Tests.AdversarialInstantiation.PhaseStepRows
public import Tests.AdversarialInstantiation.PhaseRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseRowsCollect

/-! Item 1060: rows G to K of `PhaseStepRows` on the runner, chained behind `P1059.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1060

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1059.collect
  let state ← IO.mkRef ({ category := "P1060" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1060
