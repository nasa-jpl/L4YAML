module

public import Tests.AdversarialInstantiation.ScalarBareRows
public meta import Tests.AdversarialInstantiation.ScalarBareRows
public import Tests.AdversarialInstantiation.QuotedPropRows

/-!
# Item 1008 — the collector's row of `SepsBar` at an arbitrary position

Kept apart from `ScalarBareRows` so that the sweep executable does not load the collector chain.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1008

def expectedSample : List Nat := [1451, 10172, 9680, 1246, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P965.collect
  let state ← IO.mkRef ({ category := "P1008" } : Tests.TestCollector)
  check state "P1008 `SepsBar` at an arbitrary position, no reading reaches the end (297 inputs)" (tally sample == expectedSample)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1008
