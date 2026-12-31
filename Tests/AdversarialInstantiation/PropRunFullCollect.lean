module

public import Tests.AdversarialInstantiation.AheadRestClasses
public meta import Tests.AdversarialInstantiation.AheadRestClasses
public import Tests.AdversarialInstantiation.PlainSidesCollect

/-!
# Item 1010 — the collector's rows of the `PropRunFull` narrowing

On the pinned population (`P957.shapes ++ P957.opens ++ P957.named`) the walk of item 957 stopped at `aheadRest`
4 times under the broad reading (`PropFull`: two properties with reservations between them) and never under
the narrowed one (`PropRunFull`: the last two tokens).  Item 1043 made the narrowed reading the walk's default
(`P287.propRunClearB`), so both readings agree here now.  Boolean mirrors: a search, not a proof.  Kept apart
from `AheadRestClasses` so that the sweep executable does not load the collector chain.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1010

def pinned : List String := P957.shapes ++ P957.opens ++ P957.named

def aheadStops (flip : Bool) : List (String × Nat × Nat) :=
  (P1003.stopRows flip pinned).filter fun x => P957.sideOf x.1 == "aheadRest"

/-- "not asked: the run's `PropRunOwed` refuted" on `P957.shapes`, as (accepted, refused). -/
def notAsked (flip : Bool) : List (Nat × Nat) :=
  ((P1003.hist flip false P957.shapes).filter fun x =>
    x.1 == "aheadRest | not asked: the run's `PropRunOwed` refuted").map fun x => (x.2.1, x.2.2.1)

-- Item 1043: the default walk reads `PropRunFull` too; it was (4, 5).
#guard notAsked false == [(8, 5)]
#guard notAsked true == [(8, 5)]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1009.collect
  let state ← IO.mkRef ({ category := "P1010" } : Tests.TestCollector)
  check state "P1010 default reading (`PropRunFull` since item 1043; 4 stops under `PropFull`): no stop of `aheadRest`" (aheadStops false == [])
  check state "P1010 narrowed reading: no stop of `aheadRest`" (aheadStops true == [])
  check state "P1010 narrowed reading: no stop of any side is gained"
    ((P1003.stopRows true pinned).map (·.1) == ((P1003.stopRows false pinned).map (·.1)).filter fun l => P957.sideOf l != "aheadRest")
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1010
