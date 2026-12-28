module

public import Tests.AdversarialInstantiation.IndentOpenRows
public meta import Tests.AdversarialInstantiation.IndentOpenRows
public import Tests.AdversarialInstantiation.PropRunFullCollect

/-!
# Item 1014 — the collector's row of `IndOpen` and `PreInd`

Kept apart from `IndentOpenRows` so that the sweep executable does not load the collector chain.  A measurement: the
proofs are `ind_open` and `pre_ind` of `Tests.Guards.Proofs.IndentBarFalse`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1014

/-- `table sample`: column 2 of every row (the statement false) is 0; rows 4 and 5 are the states where preprocessing
succeeds and no step is taken, rows 6 and 7 the unreached ones. -/
def expectedSample : List (List Nat) :=
  [[927, 506, 0, 421, 323, 6, 1], [320, 158, 0, 162, 99, 0, 0], [826, 345, 0, 481, 7, 0], [264, 135, 0, 129, 2, 0],
   [171, 121, 0, 50, 8, 0], [1, 1, 0, 0, 0, 0], [5740, 4105, 0, 1635, 90, 0], [1520, 1126, 0, 394, 14, 0]]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1010.collect
  let state ← IO.mkRef ({ category := "P1014" } : Tests.TestCollector)
  check state "P1014 no row of `IndOpen` or `PreInd` is false, with a step, without one, and at unreached states (sample of 284 inputs)"
    (table sample == expectedSample)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1014
