module

public import Tests.AdversarialInstantiation.PlainFlipInputs
public meta import Tests.AdversarialInstantiation.PlainFlipInputs
public import Tests.AdversarialInstantiation.StartBehindLineRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindLineRowsCollect

/-! Item 1048: the rows of `PlainFlipInputs` on the runner, chained behind `P1052.collect`; readings, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1048

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1052.collect
  let state ← IO.mkRef ({ category := "P1048" } : Tests.TestCollector)
  check state "P1048 S 14 inputs: `PlainP` heads at 8, 3 of them `CP` heads, document markers at 2 (`...`, `---`)" rowSingles
  check state "P1048 P the four pairs: `::` is a `PlainP` head and no `CP` head, `:`, `? : a` and `? ::` are neither" rowPairs
  check state "P1048 O every position of 29 inputs: a `PlainP` head stands at a document marker at 2 only" rowOver
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1048
