import Lean
import L4YAML.Proofs.GrammarEquivalence.TraceSidesCensus

/-! The census half of `TraceSidesCensus`: the pins and the commands that check them.
The statements and proofs are in `L4YAML/Proofs/GrammarEquivalence/TraceSidesCensus.lean`. -/

namespace L4YAML.Tests.Guards.TraceSidesCensus
open Lean Elab Command Meta
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus

/-- `(side, the declaration whose type is `SideAll` of the side's statement)`. -/
def sidePayers : List (String × Name) := [("closeLine", ``closeLine_all), ("directive", ``directive_all),
  ("closeAhead", ``closeAhead_all), ("closeKeyValue", ``closeKeyValue_all), ("flowOpenProp", ``flowOpenProp_all),
  ("flowOpenNode", ``flowOpenNode_all), ("contentNode", ``contentNode_all),
  ("indicatorNode", ``indicatorNode_all), ("colonNodeBreak", ``colonNodeBreak_all),
  ("colonKeySide", ``colonKeySide_all), ("colonExplicit", ``colonExplicit_all),
  ("colonLine", ``colonLine_all), ("colonNoKey", ``colonNoKey_all), ("colonRest", ``colonRest_all),
  ("keyStay", ``keyStay_all), ("aheadValue", ``aheadValue_all), ("aheadSeq", ``aheadSeq_all), ("closeKeySeq", ``closeKeySeq_all),
  ("flowOpenReal", ``flowOpenReal_all), ("flowOpenRest", ``flowOpenRest_all),
  ("contentRest", ``contentRest_all), ("aheadRest", ``aheadRest_all), ("key", ``key_all),
  ("closeKeyRest", ``closeKeyRest_all)]

def expectedSides : String :=
  "sides=25 paid=24 open=1 \
[directive,contentNode,contentRest,indicatorNode,indicatorRest,colonNodeBreak,colonKeySide,colonExplicit,colonLine,colonNoKey,colonRest,key,keyStay,aheadValue,aheadSeq,aheadRest,flowOpenProp,flowOpenNode,flowOpenReal,flowOpenRest,closeLine,closeKeyValue,closeKeySeq,closeKeyRest,closeAhead]"

run_cmd do
  let env ← getEnv
  let fields := (getStructureFields env ``TraceSides).toList
  -- each field's statement: the head constant of its projection's result
  let sides : List (String × Name) ← fields.mapM fun f => do
    let some ci := env.find? (``TraceSides ++ f) | throwError "TraceSidesCensus: no projection `{f}`"
    let head ← liftTermElabM <| forallTelescope ci.type fun _ body => pure body.getAppFn
    let .const n _ := head | throwError "TraceSidesCensus: field `{f}` is not a named side"
    pure (toString f, n)
  for (l, d) in sidePayers do
    let some (_, s) := sides.find? (·.1 == l) | throwError "TraceSidesCensus: `{l}` is not a side"
    let some ci := env.find? d | throwError "TraceSidesCensus: payer `{d}` of `{l}` is not declared"
    unless ← liftTermElabM (isDefEq ci.type (mkApp (mkConst ``SideAll) (mkConst s))) do
      throwError "TraceSidesCensus: payer `{d}` does not state `{l}`"
    if (← liftCoreM (collectAxioms d)).contains ``sorryAx then
      throwError "TraceSidesCensus: payer `{d}` of `{l}` depends on `sorryAx`"
  let paid := (sides.filter fun (l, _) => sidePayers.any (·.1 == l)).length
  let got := s!"sides={sides.length} paid={paid} open={sides.length - paid} [{",".intercalate (sides.map (·.1))}]"
  if got != expectedSides then
    throwError "TraceSidesCensus sides moved.\nexpected: {expectedSides}\ngot:      {got}"

/-- The axioms of `closeKeyRest`'s payer and of the library lemma behind it (item 1058): the standard
three, and `native_decide` call sites by the lemma that holds each. -/
def expectedCloseKeyRestAxioms : String :=
  "closeKeyRest_all: std=3 native=20 other=0 hosts=[canStart_not_linebreak, canStart_not_whitespace, consumeNewline_line_succ, getLast_append_space, head_space, isFlowIndicator_implies_isIndicator, isPlainSafe_not_newline, noColonSpaceProp_space, noFlowIndicatorsProp_space, noSpaceHashProp_space] | sideCloseKeyRest: std=3 native=20 other=0 hosts=[canStart_not_linebreak, canStart_not_whitespace, consumeNewline_line_succ, getLast_append_space, head_space, isFlowIndicator_implies_isIndicator, isPlainSafe_not_newline, noColonSpaceProp_space, noFlowIndicatorsProp_space, noSpaceHashProp_space]"

run_cmd do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let rows ← [``closeKeyRest_all, ``CloseKeySide.sideCloseKeyRest].mapM fun n => do
    let ax := (← liftCoreM (collectAxioms n)).toList
    let nat := ax.filter fun a => (a.toString.splitOn "._native.").length > 1
    let other := ax.filter fun a => !std.contains a && !nat.contains a
    let hosts := (nat.map fun a => ((a.toString.splitOn "._native.").head!.splitOn ".").getLast!).eraseDups
    let hosts := (hosts.toArray.qsort (· < ·)).toList
    pure s!"{n.componentsRev.head!}: std={(ax.filter std.contains).length} native={nat.length} other={other.length} hosts={hosts}"
  let got := " | ".intercalate rows
  if got != expectedCloseKeyRestAxioms then
    throwError "TraceSidesCensus closeKeyRest axioms moved.\nexpected: {expectedCloseKeyRestAxioms}\ngot:      {got}"


end L4YAML.Tests.Guards.TraceSidesCensus
