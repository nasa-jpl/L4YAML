module

public import Tests.AdversarialInstantiation.StartBehindColonRows
public meta import Tests.AdversarialInstantiation.StartBehindColonRows
public import Tests.AdversarialInstantiation.StartBehindScanRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindScanRowsCollect

/-! Item 1051: the rows of the key's `:` behind a finished node, on the runner.  The same rows the `#guard`s of
`StartBehindColonRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1051

def rowIn : Bool := colonRow true colonRows == [27, 1, 26, 0, 27, 20, 1, 0, 0, 1, 19, 19, 0, 1, 0, 0, 1, 3]
def rowOut : Bool := colonRow false colonRows == [11, 0, 11, 0, 11, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 3]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1042.collect
  let state ← IO.mkRef ({ category := "P1051" } : Tests.TestCollector)
  check state "P1051 M members, 27 states behind a finished node outside flow: a key saved on the line never with a key allowed, preprocessing then pushes nothing, no plain scalar at the saved key's `:`" rowIn
  check state "P1051 O the others, 11 such states: the same readings" rowOut
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1051
