module

public import Tests.AdversarialInstantiation.UnsavedReads
public meta import Tests.AdversarialInstantiation.UnsavedReads
public import Tests.AdversarialInstantiation.StartBehindColonRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindColonRowsCollect

/-! Item 1044: `UnsavedReads`' rows and `propOpen`'s rows, on the runner.  The same rows the `#guard`s
of `UnsavedReads` pin; measurements on Boolean mirrors, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1044

/-- Every asked row reads the marker or `SeqKey`, and no `SeqKey` row is at an accepted input. -/
def rowReads : Bool :=
  [P1043.aim, aimed, pops].all fun rs => (rH rs).all fun (l, ok, _) =>
    l.startsWith "marker=true seqKey=false" || (l.startsWith "marker=false seqKey=true" && ok == 0)
/-- Every base open behind a property on its line reads `propOpen`'s facts. -/
def rowOpen : Bool :=
  [P1043.aim, aimed, pops].all fun rs => (lH rs).all fun (l, _, _) =>
    l == "sameLine=true holds=true col0=false offEq=false" || l.startsWith "sameLine=false"

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1051.collect
  let state ← IO.mkRef ({ category := "P1044" } : Tests.TestCollector)
  check state "P1044 R an open that saved no key behind a possible key on its line: the marker, or a key at the sequence's column at no accepted input" rowReads
  check state "P1044 L a base open behind a property on its line: off column 0, past the property, key and stack kept" rowOpen
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1044
