module

public import Tests.AdversarialInstantiation.StartBehindPlainRows
public meta import Tests.AdversarialInstantiation.StartBehindPlainRows
public import Tests.AdversarialInstantiation.StartBehindHashRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindHashRowsCollect

/-! Item 1057: the rows of what stands behind a plain scalar, on the runner.  The same rows the `#guard`s of
`StartBehindPlainRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1057
open P1056 (gRow)

def rowIn : Bool := gRow true plainRows == [8, 0, 6, 1, 0, 0, 0, 0, 6, 0, 0, 0]
def rowOut : Bool := gRow false plainRows == [50, 0, 35, 0, 0, 0, 0, 0, 38, 0, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1056.collect
  let state ← IO.mkRef ({ category := "P1057" } : Tests.TestCollector)
  check state "P1057 M members, 8 states: a plain scalar last at 6, off column 0 with a byte order mark behind at 0" rowIn
  check state "P1057 O the others, 50 states: a plain scalar last at 38, off column 0 with a byte order mark behind at 0" rowOut
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1057
