module

public import Tests.AdversarialInstantiation.StartCursorRows
public meta import Tests.AdversarialInstantiation.StartCursorRows
public import Tests.AdversarialInstantiation.StartBehindLineRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindLineRowsCollect

/-! Item 1055: the rows of the replayed column of a line's start, on the runner.  The same rows the `#guard`s of
`StartCursorRows` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1055

def rowIn : Bool := cRow true colRows == [296, 118, 0, 178, 2]
def rowOut : Bool := cRow false colRows == [135, 74, 0, 61, 8]
def rowRefuted : Bool := refuted == [(0, 0, 0, 0), (2, 2, 1, 1)] && (Tests.TraceEnum.traces "é: \"é\" x").isEmpty

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1052.collect
  let state ← IO.mkRef ({ category := "P1055" } : Tests.TestCollector)
  check state "P1055 M members, 296 landings: behind blanks only (118) the byte `offset - col` replays to column 0 at every one; elsewhere (178) at all but 2" rowIn
  check state "P1055 O the others, 135 landings: behind blanks only (74) column 0 at every one; elsewhere (61) at all but 8" rowOut
  check state "P1055 R `é: \"é\" x`, no member, the state at `:`: byte 1 replays to column 1, so the fact without the blanks is false" rowRefuted
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1055
