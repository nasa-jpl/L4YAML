module

public import Tests.AdversarialInstantiation.ValStartInputs
public meta import Tests.AdversarialInstantiation.ValStartInputs
public import Tests.AdversarialInstantiation.StartBehindRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindRowsCollect

/-! Item 1047: the counts of the rows of `ValStartR`, on the runner.  The rows themselves are compiled in
`ValStartRows` (`P1047.rows`, on the exact constant); the runner cannot link the guards and reads only how many
positions they cover.  Measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1047

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1041.collect
  let state ← IO.mkRef ({ category := "P1047" } : Tests.TestCollector)
  check state "P1047 I the directed inputs of `ValStartR`: 41" (inputs.length == 41)
  check state "P1047 R right of column 0: 299 suffixes compiled on the constant, 176 of them at no blank, break or end, where no `Val` is read" (rowCount == (299, 176))
  check state "P1047 Z column 0: 57 line starts, the unrestricted `ValStart` REFUTED at the 47 that are at no blank, break or end" (col0Count == (57, 47))
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1047
