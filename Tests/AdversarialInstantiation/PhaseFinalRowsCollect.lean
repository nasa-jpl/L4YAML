module

public import Tests.AdversarialInstantiation.PhaseFinalRows
public meta import Tests.AdversarialInstantiation.PhaseFinalRows
public import Tests.AdversarialInstantiation.PhaseAppendRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseAppendRowsCollect

/-! Item 1064: rows A to D of `PhaseFinalRows` on the runner, chained behind `P1062.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1064

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1062.collect
  let state ← IO.mkRef ({ category := "P1064" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1064
