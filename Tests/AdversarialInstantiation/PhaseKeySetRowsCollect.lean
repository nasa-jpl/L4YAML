module

public import Tests.AdversarialInstantiation.PhaseKeySetRows
public meta import Tests.AdversarialInstantiation.PhaseKeySetRows
public import Tests.AdversarialInstantiation.PhaseDanglingRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseDanglingRowsCollect

/-! Item 1071: the rows of `PhaseKeySetRows` on the runner, chained behind `P1066.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1071

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1066.collect
  let state ← IO.mkRef ({ category := "P1071" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1071
