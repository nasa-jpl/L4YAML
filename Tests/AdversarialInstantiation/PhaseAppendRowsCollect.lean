module

public import Tests.AdversarialInstantiation.PhaseAppendRows
public meta import Tests.AdversarialInstantiation.PhaseAppendRows
public import Tests.AdversarialInstantiation.PhaseStepRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseStepRowsCollect

/-! Item 1062: rows A to K of `PhaseAppendRows` on the runner, chained behind `P1060.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1062

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1060.collect
  let state ← IO.mkRef ({ category := "P1062" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1062
