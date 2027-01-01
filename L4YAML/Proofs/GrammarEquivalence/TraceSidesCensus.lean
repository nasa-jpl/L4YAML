module
public import Lean
public import L4YAML.Proofs.GrammarEquivalence.TraceColonRest
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus
public import L4YAML.Proofs.Serialization.TraceOf.ContentTransports
public import L4YAML.Proofs.Serialization.TraceOf.KeySide
public import L4YAML.Proofs.Serialization.TraceOf.CloseKeySide

@[expose] public section

/-!
# The sides of the `trace` leaf (item 790)

`IffGapCensus`'s `trace` leaf (`TraceAll`) is one statement, so nothing short of all of it moves the
dashboard's first line.  This census cuts it: `TraceSides` (StreamBridge) is a structure with one
field per side `FramesColonGap` still asks of an input, and `framesColonGap_of_sides` closes the
list (the sides give `FramesColonGap`, hence `ScanTraceGap`, at that input).

A side is PAID when `sidePayers` names a declaration whose type is `SideAll S` for that side's
statement `S`: the side at every scanned input that parses or is in the language.  The guard reads
the sides off the structure's fields, checks each payer's type by `isDefEq` and its axioms for
`sorryAx`.  `traceAll_of_sides`: every side paid gives `TraceAll`.

The list is closed but not final.  A side is split by a fact of its own step in the item that pays
the first part (item 803: `closeKey` by the open's landing; items 810, 812: `flowOpen` by the
token behind it; items 814, 816: `content` and `indicator` likewise; item 818: `colon` by that
token and the `:`'s line; items 820, 822, 827, 829: `colonRest` by `ColonOwed`'s sides on the key's state
on a pending `?`, on a line start and on no key), so `sides` grows; the split is proved
inside `framesColonGap_of_sides`, which stays the closing lemma.  Item 831 pays `keyStay` whole, with no
split: `open` 8 → 7.

A side's text may narrow with no payer (items 838, 902, 903).  Item 903: `key` is asked of a `&` / `!`
step behind a clear property run only on `PropRunOwed`; `! &x : b` parses and refuted the text without
it.  Item 1032 pays `key` (`KeySide.sideKey`); item 1058 pays `closeKeyRest`
(`CloseKeySide.sideCloseKeyRest`).  `indicatorRest` stays open: its text is refuted at accepted inputs
(item 1036), so it is restated before it is paid.
-/

namespace L4YAML.Tests.Guards.TraceSidesCensus

open Lean Elab Command Meta
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus

/-- A side at every input `TraceAll` asks about. -/
def SideAll (S : String → Prop) : Prop :=
  ∀ input tokens, scan input = .ok tokens →
    ((∃ docs, parseYaml input = .ok docs) ∨ (ExactSurfaceLanguage input ∧ TraceWellFormed input)) →
    S input

/-- **The list is closed**: every side at every such input gives the `trace` leaf. -/
lemma traceAll_of_sides
    (directive : SideAll SideDirective) (contentNode : SideAll SideContentNode)
    (contentRest : SideAll SideContentRest)
    (indicatorNode : SideAll SideIndicatorNode) (indicatorRest : SideAll SideIndicatorRest)
    (colonNodeBreak : SideAll SideColonNodeBreak) (colonKeySide : SideAll SideColonKeySide)
    (colonExplicit : SideAll SideColonExplicit)
    (colonLine : SideAll SideColonLine)
    (colonNoKey : SideAll SideColonNoKey)
    (colonRest : SideAll SideColonRest)
    (key : SideAll SideKey)
    (keyStay : SideAll SideKeyStay) (aheadValue : SideAll SideAheadValue) (aheadSeq : SideAll SideAheadSeq) (aheadRest : SideAll SideAheadRest) (flowOpenProp : SideAll SideOpenProp) (flowOpenNode : SideAll SideOpenNode)
    (flowOpenReal : SideAll SideOpenReal) (flowOpenRest : SideAll SideOpenRest)
    (closeLine : SideAll SideCloseLine) (closeKeyValue : SideAll SideCloseKeyValue)
    (closeKeySeq : SideAll SideCloseKeySeq)
    (closeKeyRest : SideAll SideCloseKeyRest) (closeAhead : SideAll SideCloseAhead) : TraceAll :=
  fun input tokens h hq => scanTraceGap_of_sides
    ⟨directive input tokens h hq, contentNode input tokens h hq, contentRest input tokens h hq, indicatorNode input tokens h hq, indicatorRest input tokens h hq,
      colonNodeBreak input tokens h hq, colonKeySide input tokens h hq, colonExplicit input tokens h hq, colonLine input tokens h hq, colonNoKey input tokens h hq, colonRest input tokens h hq, key input tokens h hq, keyStay input tokens h hq,
      aheadValue input tokens h hq, aheadSeq input tokens h hq, aheadRest input tokens h hq, flowOpenProp input tokens h hq, flowOpenNode input tokens h hq, flowOpenReal input tokens h hq, flowOpenRest input tokens h hq, closeLine input tokens h hq,
      closeKeyValue input tokens h hq, closeKeySeq input tokens h hq, closeKeyRest input tokens h hq, closeAhead input tokens h hq⟩

/-- `SideCloseLine` at every input (item 793): the base close lands one column right of its `]` / `}`. -/
lemma closeLine_all : SideAll SideCloseLine := fun input _ _ _ => sideCloseLine input

/-- `SideDirective` at every input (item 797): the `%` step lands right of column 0. -/
lemma directive_all : SideAll SideDirective := fun input _ _ _ => sideDirective input

/-- `SideCloseAhead` at every input (item 798): the base close's last token is no property. -/
lemma closeAhead_all : SideAll SideCloseAhead := fun input _ _ _ => sideCloseAhead input

/-- `SideCloseKeyValue` at every input (item 803): no second block `:` on an implicit value's line. -/
lemma closeKeyValue_all : SideAll SideCloseKeyValue := fun input _ _ _ => sideCloseKeyValue input

/-- `SideOpenProp` at every input (item 810): the base open behind a dangling property is a key only. -/
lemma flowOpenProp_all : SideAll SideOpenProp := fun input _ _ _ => sideOpenProp input

/-- `SideOpenNode` at every input (item 812): the base open behind a node's last token is a key only. -/
lemma flowOpenNode_all : SideAll SideOpenNode := fun input _ _ _ => sideOpenNode input

/-- `SideContentNode` at every input (item 814): the content step behind a node's last token is owed nothing. -/
lemma contentNode_all : SideAll SideContentNode := fun input _ _ _ => sideContentNode input

/-- `SideIndicatorNode` at every input (item 816): the `-` / `?` behind a node's last token stays at the top level. -/
lemma indicatorNode_all : SideAll SideIndicatorNode := fun input _ _ _ => sideIndicatorNode input

/-- `SideColonNodeBreak` at every input (item 818): the `:` behind a node's last token, off its line, is at a mapping entry. -/
lemma colonNodeBreak_all : SideAll SideColonNodeBreak := fun input _ _ _ => sideColonNodeBreak input

/-- `SideColonKeySide` at every input (item 820): the key's state is on its side of the key's column at the key's `:`. -/
lemma colonKeySide_all : SideAll SideColonKeySide := fun input _ _ _ => sideColonKeySide input

/-- `SideColonExplicit` at every input (item 822): no `:` reads a key under a `?` pending on another line. -/
lemma colonExplicit_all : SideAll SideColonExplicit := fun input _ _ _ => sideColonExplicit input

/-- `SideColonLine` at every input (item 827): the `:` first on its line has its key saved at it. -/
lemma colonLine_all : SideAll SideColonLine := fun input _ _ _ => sideColonLine input

/-- `SideColonNoKey` at every input (item 829): every block `:` has a key possible. -/
lemma colonNoKey_all : SideAll SideColonNoKey := fun input _ _ _ => sideColonNoKey input

/-- The remaining colon obligation at every input. -/
lemma colonRest_all : SideAll SideColonRest := fun input _ _ _ =>
  L4YAML.Tests.Guards.TraceColonRest.sideColonRest_complete input

/-- `SideKeyStay` at every input (item 831): a base step that is no content's and leaves the key flag down is a `%` step. -/
lemma keyStay_all : SideAll SideKeyStay := fun input _ _ _ => sideKeyStay input

/-- `SideAheadValue` at every input (item 848): no second block `:` behind a property's scalar on an implicit value's line. -/
lemma aheadValue_all : SideAll SideAheadValue := fun input _ _ _ => sideAheadValue input

/-- `SideAheadSeq` at every input (item 849): no `:` reads a key saved at a sequence level's own column behind a property. -/
lemma aheadSeq_all : SideAll SideAheadSeq := fun input _ _ _ => sideAheadSeq input

/-- `SideCloseKeySeq` at every input (item 850): no `:` reads a key saved at a sequence level's own column behind a flow close. -/
lemma closeKeySeq_all : SideAll SideCloseKeySeq := fun input _ _ _ => sideCloseKeySeq input

/-- `SideOpenReal` at every input (item 864): the base open under its park's floor behind an indicator or a marker is a key only. -/
lemma flowOpenReal_all : SideAll SideOpenReal := fun input _ _ _ => sideOpenReal input

/-- `SideOpenRest` at every input (item 866): the base open under its park's floor behind a property is a key only. -/
lemma flowOpenRest_all : SideAll SideOpenRest := fun input _ _ _ => sideOpenRest input

/-- `SideContentRest` at every input (item 951): the content step behind no node is owed nothing. -/
lemma contentRest_all : SideAll SideContentRest := fun input _ _ _ => ContentTransports.sideContentRest input

/-- `SideAheadRest` at every input (item 1017): behind any other property's step the side asks about, no `:` confirms an earlier key. -/
lemma aheadRest_all : SideAll SideAheadRest := fun input _ _ _ => ContentTransports.sideAheadRest input

/-- `SideKey` at every input. -/
lemma key_all : SideAll SideKey := fun input _ _ _ => KeySide.sideKey input

/-- `SideCloseKeyRest` at every input (item 1058): a close that restores a key off its line is refused. -/
lemma closeKeyRest_all : SideAll SideCloseKeyRest := fun input _ _ _ => CloseKeySide.sideCloseKeyRest input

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
