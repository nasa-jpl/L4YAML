module

public import Tests.AdversarialInstantiation.OpenStartRows
public meta import Tests.AdversarialInstantiation.OpenStartRows
public import Tests.AdversarialInstantiation.PhaseCalibRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseCalibRowsCollect

/-! Item 1072: the opener's start by the token in front, on the runner, chained behind `P1084.collect`.  The same
rows the `#guard`s of `OpenStartRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1072

def rowMembers : Bool := openRow true false directed == [61, 0, 11, 0, 33, 0, 17, 0] &&
  openRow true true directed == [61, 0, 11, 0, 33, 0, 17, 0]
def rowOthers : Bool := openRow false false directed == [21, 0, 0, 0, 9, 0, 12, 21] &&
  openRow false true directed == [0, 0, 0, 0, 0, 0, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1084.collect
  let state ← IO.mkRef ({ category := "P1072" } : Tests.TestCollector)
  check state "P1072 O at 61 opener steps of members the closed state stands over the state in front; behind a property (11) and an indicator (33) the start is as stated; the cursor twin is false at 0" rowMembers
  check state "P1072 N at 21 opener steps of the others none is from a state on Owed's twin and the cursor twin is false at 21" rowOthers
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1072
