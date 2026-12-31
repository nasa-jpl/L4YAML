module

public import Tests.AdversarialInstantiation.PhaseStepRows
public meta import Tests.AdversarialInstantiation.PhaseStepRows
public import Tests.AdversarialInstantiation.PlainFlipCollect
public meta import Tests.AdversarialInstantiation.PlainFlipCollect

/-! Item 1060: rows G to R of `PhaseStepRows` on the runner, chained behind `P1048.collect`. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1060

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1048.collect
  let state ← IO.mkRef ({ category := "P1060" } : Tests.TestCollector)
  checks state
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1060
