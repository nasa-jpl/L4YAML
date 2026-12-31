module

public import Tests.AdversarialInstantiation.StartBehindGapRows
public meta import Tests.AdversarialInstantiation.StartBehindGapRows
public import Tests.AdversarialInstantiation.StartCursorRowsCollect
public meta import Tests.AdversarialInstantiation.StartCursorRowsCollect

/-! Item 1053: the rows of `CommentBlank` over every state of a scan, on the runner.  The same rows the `#guard`s
of `StartBehindGapRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1053

def rowIn : Bool := hRow true (hashRows ++ extra ++ more) == [164, 95, 6, 6, 0, 0, 0]
def rowOut : Bool := hRow false (hashRows ++ extra ++ more) == [91, 53, 19, 10, 0, 9, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1055.collect
  let state ← IO.mkRef ({ category := "P1053" } : Tests.TestCollector)
  check state "P1053 M members, 164 states: a scalar or an alias last outside flow at `#` off column 0 at 6, the gate open at 6, no blank behind at 0" rowIn
  check state "P1053 O the others, 91 states: at `#` off column 0 at 19, the gate open at 10 and no blank behind at 0, the gate closed at 9" rowOut
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1053
