module

public import Tests.AdversarialInstantiation.PhaseSpineRows
public meta import Tests.AdversarialInstantiation.PhaseSpineRows
public import Tests.AdversarialInstantiation.PhasePairRowsCollect
public meta import Tests.AdversarialInstantiation.PhasePairRowsCollect

/-! Item 1082: the rows of `PhaseSpineRows` on the runner, chained behind `P1081.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1082

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1081.collect
  let state ← IO.mkRef ({ category := "P1082" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1082
