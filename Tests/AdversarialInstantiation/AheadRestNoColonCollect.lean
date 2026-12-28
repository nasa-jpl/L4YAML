module

public import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.AheadRestNoColon
public import Tests.AdversarialInstantiation.PropRunFullCollect

/-!
# Item 1012 — the collector's rows of `NoColon` at `aheadRest`'s asked steps

Boolean mirrors on the 28 pinned inputs: a search, not a proof.  Kept apart from `AheadRestNoColon` so that the sweep
executable does not load the collector chain.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1012S

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1010.collect
  let state ← IO.mkRef ({ category := "P1012" } : Tests.TestCollector)
  let refused := P1012.refusedByCls P1012.pinned
  check state "P1012 the refused `:` is at 15 refused inputs, all scan errors, and at no accepted one"
    ((refused.map (·.no)).sum == 15 && refused.all fun c => c.yes == 0 && c.key.startsWith "cls 2")
  check state "P1012 `NoColon` holds behind the property at every asked row, and behind the scalar at every refused `:`"
    ((four P1012.pinned).all fun c =>
      c.key == "property true, scalar true | the `:` refused" || c.key == "property true | other")
  check state "P1012 the asked rows are 7 at accepted inputs and 21 at refused ones"
    (((four P1012.pinned).map (·.yes)).sum == 7 && ((four P1012.pinned).map (·.no)).sum == 21)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1012S
