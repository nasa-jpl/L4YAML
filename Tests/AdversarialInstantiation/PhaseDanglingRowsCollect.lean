module

public import Tests.AdversarialInstantiation.PhaseDanglingRows
public meta import Tests.AdversarialInstantiation.PhaseDanglingRows
public import Tests.AdversarialInstantiation.OpensFrameRowsCollect
public meta import Tests.AdversarialInstantiation.OpensFrameRowsCollect

/-! Item 1066: the rows of `PhaseDanglingRows` on the runner, chained behind `P1061.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1066

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1061.collect
  let state ← IO.mkRef ({ category := "P1066" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1066
