module

public import Tests.AdversarialInstantiation.AheadRestSideRows
public meta import Tests.AdversarialInstantiation.AheadRestSideRows
public import Tests.AdversarialInstantiation.AheadRestNoColonCollect
public import L4YAML.Proofs.Serialization.TraceOf.ContentTransports

/-!
# Item 1017 — the collector's rows of `SideAheadRest`

`NoColon` is the library's constant, by `decide`; which steps are asked is read on Boolean mirrors: a search, not a proof.
The side itself is the library's `sideAheadRest`, at every input.  Kept apart from `AheadRestSideRows` so that the sweep
executable does not load the collector chain.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1017
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The field, fed at every input: the other sides give `TraceSides` with no `aheadRest` left to ask. -/
lemma feeds {input : String} (S : SideAheadRest input → TraceSides input) : TraceSides input :=
  S (ContentTransports.sideAheadRest input)

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1012S.collect
  let state ← IO.mkRef ({ category := "P1017" } : Tests.TestCollector)
  let short := exhaust wide 2 0 1
  let deepRows := tallyOf steps nested
  check state "P1017 no asked step without `NoColon` on the strings of two pieces and on the nested levels"
    (clean short && clean deepRows)
  check state "P1017 the nested levels ask at 616 steps, 309 of them with the key saved at the property"
    (let asked := deepRows.filter fun x => (x.1.splitOn "ASKED").length > 1
     (asked.map (·.2.1)).sum == 616 &&
      ((asked.filter fun x => (x.1.splitOn "key saved").length > 1).map (·.2.1)).sum == 309)
  check state "P1017 no asked step at the 20 targets, one per side of `KeyOwed` no row shows"
    (targets.length == 20 && targets.all fun r => (steps r).all fun l => (l.splitOn "| ASKED").length == 1)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1017
