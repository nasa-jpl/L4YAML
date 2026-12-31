module

public import Tests.AdversarialInstantiation.StartBehindScanRows
public meta import Tests.AdversarialInstantiation.StartBehindScanRows
public import Tests.AdversarialInstantiation.StartBehindRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindRowsCollect

/-! Item 1042: the rows of the scanner's refusals in `StartBehindNode`, on the runner.  The same rows the
`#guard`s of `StartBehindScanRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1042

def rowIn : Bool := scanRow true scanRows == [113, 1, 0, 0, 0, 3, 48, 10, 0, 0, 0, 0, 0, 4]
def rowOut : Bool := scanRow false scanRows == [21, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1041.collect
  let state ← IO.mkRef ({ category := "P1042" } : Tests.TestCollector)
  check state "P1042 M members, 48 content steps: none at a value's `:`, a blank, a break, `#` or a flow indicator, none behind a directive, a placeholder or the stream's end" rowIn
  check state "P1042 O the others, 10 content steps: the same readings, all 0" rowOut
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1042
