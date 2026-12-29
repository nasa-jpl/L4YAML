module

public import Tests.AdversarialInstantiation.ScalarPropRows
public meta import Tests.AdversarialInstantiation.ScalarPropRows
public import Tests.AdversarialInstantiation.ContentAllowedRows

/-!
# Item 1013 — the collector's row of the property statements of `ScalarRead`

Kept apart from `ScalarPropRows` so that the sweep executable does not load the collector chain.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1013

def expectedSample : List Nat := [252, 179, 22, 179, 0, 0, 0, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P966.collect
  let state ← IO.mkRef ({ category := "P1013" } : Tests.TestCollector)
  check state "P1013 behind a property no row of `PropBar`, `PropCut`, `IndentBar false` is false (sample of 439 inputs)"
    (reading sample == expectedSample)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1013
