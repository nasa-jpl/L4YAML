module

public import Tests.AdversarialInstantiation.HereBlockRows
public meta import Tests.AdversarialInstantiation.HereBlockRows

/-!
# Item 1005 — `ScalarRead` rowed by park and by a property in front, before any proof

Rows only.  Each block-scalar step outside flow is filed by the park in front (`parkOf`, nine) and by whether a
property stands in front (`propsOf`).  `Cursor` is read by `P868B.cursorB`, a trace's existence by
`Tests.TraceEnum.traces`: searches over the grammar's mirror, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1005
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.Serialization.TraceOf (skipSep)
open Tests.AdversarialInstantiation.P930 (steps)

def parks : List Park := [.streamStart, .documentStart, .documentEnd, .directive, .value, .blockEntry, .key, .finished, .other]

/-- Per park and property (cell `2 * park + (a property in front ? 1 : 0)`): 0 member steps from a state on the cursor
twin; 1 the cursor twin false behind; 2 the levels cut by the scalar's column differ from the levels in front; 3 the
scanner's facts (`P1001.facts`) false; 4 non-member steps from a state on the cursor twin; 5 the twin false behind;
6 member steps from a state off the cursor twin; 7 non-member steps from a state off the cursor twin. -/
def table (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 18 (Array.replicate 8 0)
  for i in rows do
    let mem := !(Tests.TraceEnum.traces i).isEmpty
    for (s, s') in (steps i).1 do
      if armOf s == some .blockScalar && s.flowLevel == 0 then
        let c := 2 * (parks.idxOf (parkOf s)) + (if (propsOf s).isEmpty then 0 else 1)
        let q := skipSep (surf i s)
        if P868B.cursorB i s then
          let lost := (!P868B.cursorB i s').toNat
          t := t.modify c fun r =>
            if mem then (((r.modify 0 (· + 1)).modify 1 (· + lost)).modify 2
              (· + (cutLevels q.col (levelsOf s) != levelsOf s).toNat)).modify 3 (· + (!P1001.facts i .blockScalar s s').toNat)
            else (r.modify 4 (· + 1)).modify 5 (· + lost)
        else t := t.modify c fun r => r.modify (if mem then 6 else 7) (· + 1)
  return t.toList.map (·.toList)

/-- Directed at non-members holding a block scalar: a second root node, a scalar behind a finished node, a body left
of its level, content behind the scalar at a wrong column, a scalar as an implicit key, behind an alias. -/
def directedNon : List String :=
  ["|", ">", "|-", ">2"].flatMap fun h => ["\n a\n", "\n", "\n  a\n\n"].flatMap fun b =>
    ["", "- ", "k: ", "? ", "&x ", "- &x ", "k: &x\n  ", "--- ", "k:\n  "].flatMap fun f =>
      [f ++ h ++ b ++ "k", f ++ h ++ b ++ " k: v\n  j", f ++ h ++ b ++ "]", f ++ h ++ b ++ "- a\nb", f ++ h ++ b ++ "*", "a\n" ++ f ++ h ++ b,
       "a " ++ f ++ h ++ b, "\"a\" " ++ h ++ b, "*x " ++ h ++ b, f ++ h ++ b ++ h ++ b ++ "@", f ++ h ++ b ++ ": v\n", f ++ "&y " ++ h ++ b ++ "&z",
       f ++ h ++ b ++ "%D\n", "k: v\n  " ++ h ++ b, "- a\n " ++ h ++ b, f ++ h ++ b ++ "\tk: [\n"]

end Tests.AdversarialInstantiation.P1005
