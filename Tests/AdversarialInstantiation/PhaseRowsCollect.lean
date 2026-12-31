module

public import Tests.AdversarialInstantiation.PhaseRows
public meta import Tests.AdversarialInstantiation.PhaseRows
public import Tests.AdversarialInstantiation.AliasRowsCollect
public meta import Tests.AdversarialInstantiation.AliasRowsCollect

/-! Item 1059: rows A to F of `PhaseRows` on the runner, chained behind `P1046.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1059

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1046.collect
  let state ← IO.mkRef ({ category := "P1059" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1059
