module

public import Tests.AdversarialInstantiation.StartBehindLineRows
public meta import Tests.AdversarialInstantiation.StartBehindLineRows
public import Tests.AdversarialInstantiation.UnsavedReadsCollect
public meta import Tests.AdversarialInstantiation.UnsavedReadsCollect

/-! Item 1052: the rows of the line behind a scalar or an alias, on the runner.  The same rows the `#guard`s of
`StartBehindLineRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1052

def rowIn : Bool := gRow true lineRows == [73, 0, 9, 67, 22, 14, 3, 0, 0]
def rowOut : Bool := gRow false lineRows == [29, 0, 2, 27, 12, 6, 2, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1044.collect
  let state ← IO.mkRef ({ category := "P1052" } : Tests.TestCollector)
  check state "P1052 M members, 73 states with a scalar or an alias last outside flow: the carried fact false at none, a content step on the state's line only behind a block scalar and never at `:`" rowIn
  check state "P1052 O the others, 29 such states: the same readings" rowOut
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1052
