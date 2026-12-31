module

public import Tests.AdversarialInstantiation.Level0Rows
public meta import Tests.AdversarialInstantiation.Level0Rows
public import Tests.AdversarialInstantiation.PhaseSpineRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseSpineRowsCollect

/-! Item 1083: the rows of `Level0Rows` on the runner, chained behind `P1082.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1083

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1082.collect
  let state ← IO.mkRef ({ category := "P1083" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1083
