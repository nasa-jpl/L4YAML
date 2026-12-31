module

public import Tests.AdversarialInstantiation.StartBehindRows
public meta import Tests.AdversarialInstantiation.StartBehindRows
public import Tests.AdversarialInstantiation.OwedStartPriceCollect
public meta import Tests.AdversarialInstantiation.OwedStartPriceCollect

/-! Item 1041: the rows of the front of `StartBehindNode`, on the runner.  The same rows the `#guard`s of
`StartBehindRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1041
open Tests.AdversarialInstantiation.P1040 (skelRow behindMembers closeMembers)

def rowKey : Bool := keyRow (behindMembers ++ closeMembers ++ colonMembers) == [11, 11, 2, 0]
def rowColon : Bool := colonMembers.all isMember && colonOthers.all isRefused &&
  (skelRow true colonMembers).getLast? == some [2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0] &&
  (skelRow false colonOthers).getLast? == some [2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0]
def rowFive : Bool := seqEndFive.all isRefused

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1040.collect
  let state ← IO.mkRef ({ category := "P1041" } : Tests.TestCollector)
  check state "P1041 K behind a flow closer the saved key is live at all 11 states and the cursor is one byte behind the closer" rowKey
  check state "P1041 C a plain scalar at `:` behind a finished node: three members, seven refused inputs; the split false at no member step" rowColon
  check state "P1041 F item 1040's five `seqEnd` witnesses: no trace and refused by the parser, each" rowFive
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1041
