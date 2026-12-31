module

public import Tests.AdversarialInstantiation.PhaseOuterRows
public meta import Tests.AdversarialInstantiation.PhaseOuterRows
public import Tests.AdversarialInstantiation.IndicatorRestRowsCollect
public meta import Tests.AdversarialInstantiation.IndicatorRestRowsCollect

/-! Item 1080: the rows of `PhaseOuterRows` on the runner, chained behind `P1067.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1080

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1067.collect
  let state ← IO.mkRef ({ category := "P1080" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1080
