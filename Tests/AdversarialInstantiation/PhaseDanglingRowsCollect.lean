module

public import Tests.AdversarialInstantiation.PhaseDanglingRows
public meta import Tests.AdversarialInstantiation.PhaseDanglingRows
public import Tests.AdversarialInstantiation.PhaseEndRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseEndRowsCollect

/-! Item 1066: the rows of `PhaseDanglingRows` on the runner, chained behind `P1065.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1066

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1065.collect
  let state ← IO.mkRef ({ category := "P1066" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1066
