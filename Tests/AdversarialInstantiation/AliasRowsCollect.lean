module

public import Tests.AdversarialInstantiation.AliasRows
public meta import Tests.AdversarialInstantiation.AliasRows
public import Tests.AdversarialInstantiation.StartBehindColonRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindColonRowsCollect

/-! Item 1046: rows J to O of `AliasRows` on the runner, chained behind `P1051.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1046

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1051.collect
  let state ← IO.mkRef ({ category := "P1046" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1046
