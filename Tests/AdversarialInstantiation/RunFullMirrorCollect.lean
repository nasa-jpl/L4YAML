module

public import Tests.AdversarialInstantiation.RunFullMirror
public meta import Tests.AdversarialInstantiation.RunFullMirror
public import Tests.AdversarialInstantiation.StartBehindScanRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindScanRowsCollect

/-! Item 1043: the two readings of the run's mirror at the witnesses, on the runner.  The same rows the
`#guard`s of `RunFullMirror` and `TraceSidePrice` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1043

def rowWitness : Bool :=
  [w1, w2].map (fun r => ((P957.arms r staleRunB).any P957.isStop, (P957.arms r).any P957.isStop)) ==
    [(true, false), (true, false)]
def rowAhead : Bool := P957.aheadCleared.all fun r => P869.cls r == 0 && !(P957.arms r).any P957.isStop

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1042.collect
  let state ← IO.mkRef ({ category := "P1043" } : Tests.TestCollector)
  check state "P1043 W three properties, the first across a break: a stop under `PropFull`, none under `PropRunFull`" rowWitness
  check state "P1043 A the four inputs `aheadRest` stopped at under `PropFull`: accepted, no stop" rowAhead
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1043
