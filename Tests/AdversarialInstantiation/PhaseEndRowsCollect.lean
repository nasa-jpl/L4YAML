module

public import Tests.AdversarialInstantiation.PhaseEndRows
public meta import Tests.AdversarialInstantiation.PhaseEndRows
public import Tests.AdversarialInstantiation.PhaseFinalRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseFinalRowsCollect

/-! Item 1065: rows A to C of `PhaseEndRows` on the runner, chained behind `P1064.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1065

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1064.collect
  let state ← IO.mkRef ({ category := "P1065" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1065
