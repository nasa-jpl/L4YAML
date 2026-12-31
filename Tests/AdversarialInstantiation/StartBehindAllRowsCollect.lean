module

public import Tests.AdversarialInstantiation.StartBehindAllRows
public meta import Tests.AdversarialInstantiation.StartBehindAllRows

/-! Item 1054: the payment of the seven content cases of `start`, read off `payment`, on the runner.  The instances
of `StartBehindAllRows` are terms of `Prop`s and have no row here. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1054

def rowPaid : Bool := paidNow == L4YAML.Tests.Guards.OwedStart.content
def rowOpen : Bool := openNow == [.seqEnd, .mapEnd]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1057.collect
  let state ← IO.mkRef ({ category := "P1054" } : Tests.TestCollector)
  check state "P1054 P the `start` cases marked `behindNode` off `payment`: the seven content arms" rowPaid
  check state "P1054 O the `start` cases open off `payment`: the two close arms" rowOpen
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1054
