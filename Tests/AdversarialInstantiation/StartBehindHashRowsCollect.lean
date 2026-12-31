module

public import Tests.AdversarialInstantiation.StartBehindHashRows
public meta import Tests.AdversarialInstantiation.StartBehindHashRows
public import Tests.AdversarialInstantiation.StartBehindGapRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindGapRowsCollect

/-! Item 1056: the rows of what stands behind the cursor, on the runner.  The same rows the `#guard`s of
`StartBehindHashRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1056
open P1053 (hashRows extra more)

def rowIn : Bool := gRow true (hashRows ++ extra ++ more ++ bomRows) == [179, 6, 105, 7, 0, 5, 18, 0, 71, 0, 7, 0]
def rowOut : Bool := gRow false (hashRows ++ extra ++ more ++ bomRows) == [123, 2, 68, 19, 0, 0, 10, 0, 60, 0, 0, 0]
def rowWit : Bool := gRow true ["| #\uFEFF"] == [1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] &&
  gRow false ["%\uFEFF"] == [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1053.collect
  let state ← IO.mkRef ({ category := "P1056" } : Tests.TestCollector)
  check state "P1056 M members, 179 states: a byte order mark behind off column 0 at 6, at `#` behind a body at 0, behind a quote at 0 of 18, behind a plain scalar at 0 of 71, behind an alias at 0 of 7" rowIn
  check state "P1056 O the others, 123 states: the mark behind off column 0 at 2, at `#` behind a body at 0, quoted 0 of 10, plain 0 of 60, no alias last" rowOut
  check state "P1056 W the two witnesses of a mark behind off column 0: `| #<BOM>` at the end of input (a member) and `%<BOM>` (no member)" rowWit
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1056
