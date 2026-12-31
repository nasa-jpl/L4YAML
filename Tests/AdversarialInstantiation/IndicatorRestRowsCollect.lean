module

public import Tests.AdversarialInstantiation.IndicatorRestRows
public meta import Tests.AdversarialInstantiation.IndicatorRestRows
public import Tests.AdversarialInstantiation.OpensFrameRowsCollect
public meta import Tests.AdversarialInstantiation.OpensFrameRowsCollect

/-! Item 1067: rows A to D of `IndicatorRestRows` on the runner, chained behind `P1061.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1067

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1061.collect
  let state ← IO.mkRef ({ category := "P1067" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1067
