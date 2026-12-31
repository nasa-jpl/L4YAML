/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.ProducerDerivation

/-!
# What a dispatch equation buys (DOCS item 242)

Item 241 refuted derivability at the park's producer: a `ScannerSurfCorr` is a
statement about a POINT and the datum `SLYamlStream sp_start sp_scan'` is a
statement about a PATH, and the library turns one into the other at the stream's
seed and nowhere else.  Its recorded NEXT named the four consumers as holding
what the producer does not — a dispatch equation and a second correspondence,
at the position BEFORE the step — and called that pair the first thing in the
chain that could turn a point into a path.

**Three of those four hold no dispatch equation.**
`block_dispatch_deferred_inline`, `…_stamp_nopack` and `…_stamp_offcol` carry
branch evidence — `_h_src`, `_h_indent`, `_h_ne`, `_h_park`, `_h_res` — and pass
the producer's own five arguments straight through.  `accum_content_pending` is
the one that holds `scanNextToken_dispatchContent … = .ok s'`, and its second
correspondence is its CONCLUSION rather than a hypothesis.  So the census below
is taken over the whole population instead of over that ring.

## The answer: availability is 299 and derivation is 1

§2 reads every authored statement for a scanner step equation `f … = .ok …`
and for a grammar path landing on the position the step's output names.

| rung | what it asks | count |
|---|---|---|
| `dispHolders` | a `scanNextToken_dispatch*` equation is held | ~~299~~ ~~300~~ **303** |
| `dispTwoCorr` | …with two correspondences beside it | **28** |
| `edge` | a production LANDS on the step's output position | **4** |
| `chain` | a production path RUNS from a known point to it | **1** |

The one is `indentedValue_reads_at_any_indent`, and per FUNCTION the reading is
sharper still: of **72** distinct scanner step functions appearing in step
equations, **one** carries a numbered spec production across it and **two**
carry any Surface relation at all — `scanNextToken_preprocess` (6 of its 186
holders) and `scanNextToken_dispatchContent` (1 of its 129).  The step that
consumes SEPARATION is grammar-visible and routine; the step that consumes
CONTENT is grammar-visible once.  **A census that counts equations measures
availability, and the two numbers are 299 and 1.**

`indentedValue_reads_at_any_indent` is in neither item 238's transitive set nor
either repair thread, so the one worked precedent stands outside β.5's bill.

## And the escape's repaired form needs no arm at all

`SLYamlStream.scannerDrop` takes a stream to `s₁` and an `SSLComments` from an
unrelated `s₂`, which is what makes it hold of every string.  §1 proves that
**connecting the two halves makes the arm redundant**: given `SLYamlStream a b`
and `SSLComments b c`, `SLYamlStream a c` follows from `implicitContinue`,
`SLDocumentPrefix.comments` and the fact that an `s-b-comment` is an
`l-comment`.  `connected_drop_nd` proves the same in item 239's post-β.5 model,
where the arm is gone, so the derivation is not circular — and the pin below
checks that neither proof mentions `SLYamlStream.scannerDrop`.

**So the grammar side of β.5 is three lines, and the whole bill is the
connection.**  What items 240 and 241 priced — nineteen statements threading a
premise through `close_with_ssl`, or eighteen through the producer — is not the
cost of proving the step; it is the cost of establishing that the production
starts where the stream ends.

**The derivation spends `[66]`'s start-of-line arm.**  `s-separate-in-line` is
`s-white+ | <start-of-line>`, and `SSeparateInLine.startOfLine` holds exactly at
column 0 (`L4YAML/Surface/Basic.lean`).  `ssb_to_slcomment`'s `noSep` branch
spends it, so the escape is available only where the comment run begins at
column 0 — the `hcol` premise below — and the pin records the dependency rather
than leaving it to a reader.
-/

namespace Tests.Guards.DispatchPrice

open Lean Lean.Meta Lean.Elab
open L4YAML.Surface
open L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge
open L4YAML (getYamlSpecRefs)
open Tests.Guards.DropFalsity (StreamND)
open Tests.Guards.DropDependents (usesAll census modOf sorted)
open Tests.Guards.RepairChoice (revEdges thread producer supplier)

/-! ## §1 The connected escape -/

lemma ssb_to_slcomment {a b : SurfPos} (h : SSBComment a b) (hcol : a.col = 0) :
    SLComment a b := by
  cases h
  case withSep =>
    rename_i s₁ s₂ hsep hopt hb
    exact SLComment.mk _ s₁ s₂ _ hsep hopt hb
  case noSep =>
    rename_i hb
    exact SLComment.mk _ _ _ _ (SSeparateInLine.startOfLine_of_col0 hcol) (GOpt.none _) hb

lemma sslcomments_to_prefix {a b : SurfPos} (h : SSLComments a b) (hcol : a.col = 0) :
    SLDocumentPrefix a b := by
  cases h
  case withComment =>
    rename_i s₁ hsb hstar
    exact SLDocumentPrefix.comments _ _
      (GStar.cons _ s₁ _ (ssb_to_slcomment hsb hcol) hstar)
  case startOfLine =>
    rename_i chars hstar
    exact SLDocumentPrefix.comments _ _ hstar

lemma connected_drop {a b c : SurfPos}
    (h : SLYamlStream a b) (hc : SSLComments b c) (hcol : b.col = 0) : SLYamlStream a c :=
  SLYamlStream.implicitContinue a b c c c h
    (GStar.cons b c c (sslcomments_to_prefix hc hcol) (GStar.nil c))
    (GOpt.none c) (GStar.nil c)

lemma connected_drop_nd {a b c : SurfPos}
    (h : StreamND a b) (hc : SSLComments b c) (hcol : b.col = 0) : StreamND a c :=
  StreamND.implicitContinue a b c c c h
    (GStar.cons b c c (sslcomments_to_prefix hc hcol) (GStar.nil c))
    (GOpt.none c) (GStar.nil c)

/-! ## §2 The census -/

def isProd (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun xs concl => do
    unless concl == mkSort Level.zero do return false
    if xs.size < 2 then return false
    return (← inferType xs[xs.size-2]!).isConstOf ``SurfPos
      && (← inferType xs[xs.size-1]!).isConstOf ``SurfPos

partial def scanAux (prods : Std.HashSet Name) (e : Expr) :
    StateM (Std.HashSet Expr × Array (Name × Expr × Expr) × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a, b) => (s.insert e, a, b)
  if let .const n _ := e.getAppFn then
    if prods.contains n then
      let args := e.getAppArgs
      if args.size ≥ 2 then
        modify fun (s, a, b) => (s, a.push (n, args[args.size-2]!, args[args.size-1]!), b)
  if e.isAppOfArity ``ScannerSurfCorr 2 then
    modify fun (s, a, b) => (s, a, b.push e.appArg!)
  let _ ← e.foldlM (fun (_ : Unit) s => scanAux prods s) ()

def scanE (prods : Std.HashSet Name) (e : Expr) :
    Array (Name × Expr × Expr) × Array Expr :=
  let (_, a, b) := ((scanAux prods e).run ({}, #[], #[])).2
  (a, b)

def stepEqFn? (t : Expr) : Option Name := do
  guard (t.isAppOfArity ``Eq 3)
  let lhs := t.appFn!.appArg!
  guard (t.appArg!.isAppOf ``Except.ok)
  let .const f _ := lhs.getAppFn | none
  guard ((`L4YAML.Scanner).isPrefixOf f)
  some f

partial def fvarsAux (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a) => (s.insert e, a)
  if e.isFVar then modify fun (s, a) => (s, a.push e)
  let _ ← e.foldlM (fun (_ : Unit) s => fvarsAux s) ()

def okStates (t : Expr) : MetaM (Array Expr) := do
  let vs := ((fvarsAux t.appArg!).run ({}, #[])).2.2
  vs.filterM fun v => return (← inferType v).isConstOf ``ScannerState

structure R where
  fns      : Array Name := #[]
  edgeFns  : Array Name := #[]
  chainFns : Array Name := #[]
  twoCorr  : Bool := false
deriving Inhabited

def readDecl (prods : Std.HashSet Name) (n : Name) : MetaM R := do
  let some ci := (← getEnv).find? n | return {}
  forallTelescope ci.type fun xs concl => do
    let (pc, _) := scanE prods concl
    let mut fns : Array Name := #[]
    let mut posts : Array (Name × Expr) := #[]
    let mut corrHyps : Array Expr := #[]
    let mut corrAt : Array (Expr × Expr) := #[]
    let mut pAll := pc
    for x in xs do
      let t ← inferType x
      if let some f := stepEqFn? t then
        fns := fns.push f
        for st in ← okStates t do posts := posts.push (f, st)
      if t.isAppOfArity ``ScannerSurfCorr 2 then
        corrHyps := corrHyps.push t.appArg!
        corrAt := corrAt.push (t.appFn!.appArg!, t.appArg!)
      pAll := pAll ++ (scanE prods t).1
    let reach (src : Expr) : Std.HashSet Expr := Id.run do
      let mut seen : Std.HashSet Expr := {src}
      let mut todo : List Expr := [src]
      while !todo.isEmpty do
        let x := todo.head!
        todo := todo.tail!
        for (_, a, b) in pAll do
          if a == x && !seen.contains b then
            seen := seen.insert b
            todo := b :: todo
      return seen
    let mut edgeFns : Array Name := #[]
    let mut chainFns : Array Name := #[]
    for (f, st) in posts do
      for (s, p) in corrAt do
        if s == st then
          if pAll.any (fun (_, _, b) => b == p) then edgeFns := edgeFns.push f
          if corrHyps.any (fun q => q != p && (reach q).contains p) then
            chainFns := chainFns.push f
    return { fns := fns, edgeFns := edgeFns, chainFns := chainFns,
             twoCorr := corrHyps.size ≥ 2 }

/-! ## §3 The pins -/

/-- The grammar's alphabet over surface positions, three nested populations.
    `prodTyped` takes every relation whose last two arguments are `SurfPos` and
    so includes the proof layer's own composites (`PendingNode`, `BlockStack`,
    `ImplicitKeyHead`, `PropsRun`); `prodSurf` keeps the `L4YAML/Surface`
    modules, which are the spec transcription and its combinators; `prodSpec`
    keeps only what carries a NUMBERED `@[yaml_spec]` rule.  A combinator
    application like `GStar SSWhite` is headed by `GStar`, which carries no rule
    number of its own, which is why `prodSurf` and not `prodSpec` is the
    population the findings are read over. -/
-- 2026-10-23 ([162]): +2 on all three — `SCIndentationIndicator` and `SCChompingIndicator`, both `@[yaml_spec]`-cited.
-- 137 → 145 on 2026-10-23: the eight multi-line relations of the same module (`SBBreakOk`,
-- `SLEmptyOk`, `DQBreakOk`, `DQTextOk`, `SCDoubleQuotedMultiOk` and the single-quoted twins).
-- 145 → 149 on 2026-10-23: the four one-line plain relations of `Acceptance/Plain.lean`
-- (`PlainCharOk`, `PlainEntryOk`, `PlainFirstOk`, `PlainOneLineOk`; Stream E).
-- 150 → 151 on 2026-10-23: `PlainNextLineOk`, the multi-line plain relation of the same module.
-- 151 → 152 on 2026-10-23: `TagOk`, the narrowed `[97]` relation of `Acceptance/Properties.lean` (Stream E).
-- 152 → 159 on 2026-10-23: the seven block-scalar relations of `Acceptance/BlockScalar.lean`
-- (`BlockLineOk`, `BlockStopOk`, `ChompOk`, `IndentOk`, `HeaderIndicatorsOk`, `HeaderTailOk`,
-- `AutoIndentOk`; Stream E).
-- 2026-10-24 ([148]/[149] JSON-key adjacent value): `prodTyped` 160 → 162, `prodSurf` 94 → 96, `prodSpec` 56 → 58 —
-- `SCFlowJsonContent` [154] and `SCFlowJsonNode` [160] enter the surface alphabet.
-- 2026-10-24 (B3): prodTyped 162 → 164 — the explicit JSON-key adjacent-value twins in Surface/Node.lean.
-- 2026-10-25 (#99 review): prodTyped 164 → 163 — the dead `FlowLead` (a `FrameTail`-indexed duplicate of `leadFree`) is deleted.
-- 2026-10-25 (slice 2, `TraceOf/UniqueFlow.lean`): prodTyped 163 → 165 — the proof-layer relations `PStep`
-- (one plain-scalar step) and `Follow` (the flow follow-set on two end positions); not Surface, not `@[yaml_spec]`.
-- 2026-10-26 (item 367, `[82]`): `DigitRun`, `DirectiveStop`, `DirectiveTail`, `ScannedDirective` (StructureProduction) are typed over surface positions: prodTyped 165 → 169.
-- 2026-11-09 (item 469): three typed productions added by the arm witness (`GapRead`, `FlowArm`, `FlowStackKA`); surf/spec unmoved.
-- 2026-11-10 (item 469, review round 1): prodTyped 172 → 171 — `FlowStackKBody`/`FlowStackKA` deleted, `gapTail` added.
-- 2026-11-11 (item 484): prodTyped 171 → 172 — `StreamAccum.ContentArm`, the content step's arm (eight
-- constructors off the dispatcher's `c` split); surf/spec unchanged, its fields are the existing surface relations.
-- 2026-11-12 (item 487, the K caller): prodTyped 172 → 173 — `ContentLead` (ContentBridge §5), an inductive
-- over surface positions and the frame tail; its constructors are not productions (item 484's reading).
-- 2026-11-13 (item 489, the landing agreement): prodTyped 173 → 174 — `LastNonWhite` (ContentBridge §7, item 488's
-- `SurfPos → SurfPos → Prop` def) enters the alphabet now that §7–§9 sit in a `public section`; item 488 shipped
-- them module-private, so no census read them (a correction to item 488's "no pin moved").
-- 2026-11-14 (item 499): prodTyped 174 → 175 — KeyArm, the ?/: flow arms' typed production (StreamAccum).
-- 2026-12-06 (item 574): prodTyped 175 → 176 — `SForbiddenFree` (`Proofs/Serialization/TraceOf/ForbiddenFree.lean`), a relation over two surface positions.
-- 2026-12-13 (item 630): prodTyped 177 → 178 — `SInline` (`Proofs/Serialization/TraceOf/ForbiddenFree.lean`), a relation over two surface positions: no line break between them.
-- 2026-12-13 (item 645): prodTyped 178 → 179 — `ScanBase` (`Proofs/Serialization/TraceOf/ForbiddenFree.lean`): its last two arguments are surface positions (the cursor's and the document base's); it is a relation on a scanner state, not a production.
-- 2026-12-13 (item 646): prodTyped 179 → 180 — `BaseFree` (same file): its last two arguments are surface positions (the cursor's and the end); it is a premise on a scanner state, not a production.
-- 2026-12-13 (item 647): prodTyped 180 → 182 — `DocStream` (a stream under its `[206]` premise) and the abbreviation `PendingNode` beside the
-- now-parameterized `PendingNodeF` (StreamAccum); neither is a production.  prodSurf 96 → 97 — `SForbiddenFree` moved into
-- `L4YAML/Surface/Document.lean`, where `SLBareDocument.mk` reads it.
-- Item 673: prodTyped 182 → 183, prodSurf 97 → 98 — `TagHandleRun` (`[89]` on `SLDirective.tag`).
-- 2026-12-20 (item 791, `TraceOf/UniqueBlock.lean`): prodTyped 184 → 185 — the proof-layer relation `BlockEnd` (the canonical end of block content) is typed over two surface positions.
-- 2026-12-20 (item 800, `TraceOf/Leaves.lean`): prodTyped 185 → 186 — `BlockScalarEnd` (a block scalar read to a stop of the scanner's loop, then comments) is typed over two surface positions.
-- 2026-12-20 (item 807, `TraceOf/UniqueBlock.lean`): prodTyped 186 → 189 — the proof-layer relations `Prop1` (one property), `Ext` (a separator and a second property) and `ColLe` are typed over two surface positions.
-- 2026-12-20 (item 811, `TraceOf/Truncate.lean`, `TraceOf/UniqueDoc.lean`): prodTyped 190 → 192 — the proof-layer relations `LS` (line starts carried from a start to an end) and `Behind` (an end strictly behind a start) are typed over two surface positions.
-- item 823: prodTyped 192 → 193 — `KeyOneLine` (`TraceOf/Leaves.lean`), a relation over two surface positions.
def expectedAlphabet : String := "prodTyped=193 prodSurf=98 prodSpec=58"
-- 133 → 137 on 2026-10-23: the four narrowed relations of `Proofs.Production.Acceptance.Quoted`
-- (`DQCharOk`, `SQCharOk`, `SCDoubleQuotedOk`, `SCSingleQuotedOk`); not under `Surface`, no rule tag.

/-- The step population, which no choice of grammar moves: 1649 statements hold
    a scanner step equation, 299 of them a dispatch equation, and 28 of those
    hold it with two correspondences — the pair item 241's NEXT called the first
    thing that could turn a point into a path.  Of the 72 step functions, 26 are
    the indexed twin's.

    Item 267 adds the three that hold one: the carrier's source
    (`preprocess_landing_on_stack`), the dedent it reads it through
    (`preprocess_pops_of_below`) and the `skipToContent` wrapper their proof
    spends.  None is a dispatch and both functions were already among the 72, so
    only the first count moves.

    Item 269 adds one more, `preprocess_floor_eq`, which is where the step
    equation is spent for all three.  The fourth declaration of that source,
    `landing_on_stack_of_floor_eq`, holds NONE: it reads one state's own stack
    against one state's own column and names no scanner step, which is what
    makes it the cheap end of the chain.

    Item 272 adds one, `underRunEnd_landing_on_stack`, the composition that
    applies that source at an arm holding the `[63]` failure located: it hands
    the step equation on to `preprocess_landing_on_stack`, so it holds one.
    Item 271's `underRunEnd_col_le_currentIndent` holds none and moves nothing
    here — it reads the landing's column off the under-run and names no step,
    which is the same reason `landing_on_stack_of_floor_eq` sits outside the
    population.

    Moved to 1654 on 2026-10-02 by ONE holder and no new step:
    `parseStream_output_scannable_composed`, the hypothesis-free `Scannable`
    twin of `parseStream_output_grammable`, carries the same
    `Scanner.scanFiltered input = .ok tokens` premise and so names the same
    step its sibling does.  Its indexed twin takes `FlowAwarePSVIx` rather than
    `scanFilteredIx` and names none, which is why this is +1 and not +2 —
    `fns` holds at 72 and `fnsIx` at 26, so the step population itself is
    unmoved and only the holder count changed.

    Moved to 1674 / 299 on 2026-10-18 by item 284's token lemmas and no new
    step: twenty of its new declarations hold a step equation, five of those a
    dispatch equation — `dispatchBlock_dash_offerPred`,
    `dispatchBlock_colon_offerPred`, `dispatchBlock_question_offerPred`,
    `dispatchBlock_colon_or_question_offerPred` and `slotGateAt_spend`.  None
    holds two correspondences (`dispTwoCorr` stays 28), `fns` and `fnsIx` hold,
    and with the 49 declarations excluded the census reads 1654 / 294 again, so
    availability rose by what the slot face reads and derivation did not move.

    Moved to 1675 / 300 by DOCS item 287 and no new step:
    `block_dispatch_deferred_inline` reads its three premises off the dispatch
    now, so its statement holds the preprocessing and dispatch equations it
    did not hold before.  It holds one correspondence (`dispTwoCorr` stays 28),
    and `fns` and `fnsIx` hold.

    Moved to 1681 / 303 by DOCS item 293 and no new step: six of its new
    declarations hold a step equation — `preprocess_saved_key_possible_post`,
    `preprocess_possible_of_live0` and `close_poss_of_base` a preprocessing
    one, `live_of_dispatch`, `dispatchContent_blockScalar_ska` and
    `content_live0` a content dispatch (`content_live0` both).  None holds two
    correspondences, and `fns` and `fnsIx` hold.

    Moved to 1706 / 305 by DOCS item 299 and no new step: the `docStartLine`
    preservation family cloned from `implicitValueLine`'s holds a step
    equation at 25 of its lemmas, two of them a content dispatch
    (`dispatchContent_preserves_docStartLine` and `dispatchContent_docStartLine`); the rest state pure functions.  None holds two
    correspondences, and `fns` and `fnsIx` hold.

    Moved to 1707 / 305 by DOCS item 300 and no new step: `flowOpen_marker`,
    the stamp lemma's twin, holds preprocessing's equation and no path. -/
-- 2026-10-20 (item 309): three lemmas more mention the preprocess step (the sentinel transports and the refutation): `stepHolders` 1707 → 1710.
-- 2026-10-21 (item 313): `stepHolders` 1710 → 1712, `dispHolders` 305 → 307 — `ExplicitValueRefused.step_content` and
-- `PackAlt.step_content` state the preprocess and content-dispatch steps as hypotheses.
-- 2026-10-21 (item 314): `stepHolders` 1712 → 1714, `dispHolders` 307 → 309 — `ExplicitValueRefused.step_dispatch` and
-- `PackAlt.step_dispatch` hold the content dispatch.
-- 2026-10-21 (item 315): `dispHolders` 309 → 310, `dispTwoCorr` 28 → 29 — `entryPropsKeyPack_of_dispatch` takes the content
-- dispatch as a premise beside its two correspondences.
-- 2026-10-21 (item 318): `stepHolders` 1714 → 1716, `dispHolders` 310 → 314 — the block lane's two transports
-- (`ExplicitValueRefused.step_blockEntry`, `.step_value`) and their `PackAlt` wrappers hold the block dispatch, the two
-- predicate lemmas also the preprocess; item 309's three indent lemmas, deleted, held neither step.
-- 2026-10-21 (item 320): `stepHolders` 1716 → 1717 — `ExplicitKeyCoupling.scanDocumentEnd_explicitKeyLine` holds the `...`
-- scan's step (`scanDocumentEnd s = .ok s'`), the marker parks' dead-register fact; the dispatch holders stand.
-- 2026-10-21 (item 324): `stepHolders` 1717 → 1719 — `ExplicitValueRefused.step_preprocess` and its wrapper
-- `PackAlt.step_preprocess` (the family's preprocess transport) each hold the preprocess step equation; dispatch holders stand.
-- 2026-10-23 (Stream E): `stepHolders` 1817 → 1818, `fns` 72 → 73 — `scanValue_accepts` in
-- `Acceptance/BlockIndicators.lean` holds `scanValue`'s step equation; dispatch holders stand.
-- 2026-10-23 (Row 12, item 348): `stepHolders` 1818 → 1819 — `preprocess_col0_dead` in
-- `PendingKeySound.lean` holds `scanNextToken_preprocess`'s step equation; dispatch holders stand.
-- 2026-10-24 (Row 12, item 350): `stepHolders` 1821 → 1823, `dispHolders` 334 → 335 —
-- `scanValue_notQuestion` and `dispatchBlock_colon_notQuestion` hold the `:` step/dispatch equations.
-- 2026-10-24 (B3 [66] col-0 threading): re-read on the item-355 base.
-- 2026-10-29 (item 387): stepHolders 1894 → 1895, dispHolders 362 → 363 — `seqTop_refuted_at_indicator_le`
-- (item 378's refutation with the cursor bound as its premise) holds the dispatch over the directive-reset twin.
-- 2026-10-29 (item 389): stepHolders 1895 → 1902, dispHolders 363 → 368 — `pushedBirth_not_mapTop`, `noPushBirth_indents`, `contentLanding_indents_eq` and the `popStep`/unwind lemmas hold the `-`/content dispatch and the preprocess step as hypotheses.
-- 2026-10-29 (item 394, option B): +1 step holder — `preprocess_indents_subset` (the
-- preprocess only pops the indent stack; the cover's transport to the flow opener).
-- 2026-10-29 (item 396): flowOpen_floor_at_prep deleted — one scanNextToken_preprocess holder fewer.
-- 2026-10-30 (item 407, flow carrier `pendingKeys` conjunct): stepHolders 1942 → 1943 — `PendingKeysStable.preprocess_pendingKeys_of_inFlow` holds a preprocess step.
-- 2026-11-08 ((γ1)): stepHolders 2084 → 2101, dispHolders 399 → 403 — `Proofs.Scanner.StructDepth`'s
-- `DInv_dispatch*` / arm lemmas read the dispatchers.
-- 2026-11-11 (item 484): stepHolders 2107 → 2109, dispHolders 410 → 412 — `contentArm_of_dispatch` and the
-- `accum_step_content` wrapper each hold the `scanNextToken_dispatchContent` step equation.
-- 2026-11-17 (item 520, review round 2): stepHolders 2,105 → 2,103 — `flowOpen_stamp` / `flowOpen_marker` (holders of
-- `h_pre`) deleted with the base slot's stamp / marker conjuncts; preprocess decls 259 → 257 the same two.
-- 2026-11-17 (item 522): stepHolders 2,103 → 2,108, dispHolders 422 → 426 — `scanValue_km_transport`, `dispatchBlock_km_faces`,
-- `dispatchBlock_indents_of_inFlow`, `dispatchBlock_inFlow_cases` and `accum_step_key_pairK` hold the preprocess / block dispatcher; preprocess decls 257 → 261 (the four `h_pre` holders).
-- 2026-11-17 (item 524, the deletion): stepHolders 2108 → 2100, preprocess decls 261 → 259 (`ad_implicitValueLine` / `ad_docStartLine` held `h_pre`) — the 23 `implicitValueLine` / `docStartLine` preservation lemmas
-- (item 520's roster) deleted on the owner's ruling; eight of them held a scanner step as a premise.  dispHolders unmoved.
def expectedSteps : String :=
-- 2026-10-24 (B3 [66] col-0 threading): stepHolders 1819 → 1874, dispHolders 332 → 348, dispTwoCorr 29 → 31 —
-- the gate/JSON-key/reservation lemmas hold the preprocess and dispatch step equations (1878/351 on the
-- item-354 base).
-- 2026-10-25 (item 359): stepHolders 1887 → 1888 — `scanValue_refused_of_outer` (RegisterWitness) holds the
-- `scanValue s = .ok s'` step equation.
-- Item 372 (2026-10-27): `seqTopKey_refuted_at_colon` holds the `:` dispatch step (+1 step/disp holder).
-- 2026-11-05 (capstone 7.7 S3 (b), `DirectivesClosed`): stepHolders 1945 → 2006, dispHolders 376 → 384, fns 73 → 74 —
-- the `directivesPresent` preservation family (`ScannerDirectivesPresent`) and the `DirInv` loop invariant
-- (`DirectiveRuns`) hold the preprocess/dispatch/content step equations (and, through `DirInv_scanNextToken`,
-- the pending-directives check).
-- 2026-11-05 (capstone 7.7 S3 (c), streamEnd-last): stepHolders 2009 → 2012 — `scan_toks_streamEnd`,
-- `scanFiltered_toks_streamEnd`, `scanFiltered_streamEnd_last` (ScannerShape) hold the scan entry equations.
-- 2026-11-06 (capstone 7.7 S3 (c), review fix — `.streamEnd` adds no event): stepHolders 2012 → 2018 —
-- `scan_inv`, `DirInv_scanLoop_streamEnd`, `scan_streamEnd_unique` (DirectiveRuns) and
-- `scanFiltered_toks_streamEnd_unique`, `scanFiltered_streamEnd_index`,
-- `scanFiltered_parseStream_ok_checkFrom_full` (ScannerShape) hold the scan entry equations.
-- 2026-11-08 ((γ2α)): stepHolders 2101 → 2100 — `ScannerShape.LoopDead_scanFiltered` (a scan-entry
-- holder) deleted with the loop's no-progress exit.
  -- 2026-11-08 (item 459, S3 slice (1)): stepHolders 2100 → 2102 — `LeafBridge.scanAnchorOrAlias_trace` and
  -- `LeafBridge.scanTag_trace` hold a `scanAnchorOrAlias … = .ok s'` / `scanTag sc = .ok s'` step; dispatch rows unchanged.
  -- 2026-11-08 (item 459, review): stepHolders 2102 → 2105, dispHolders 403 → 406 — the twins' consumers
  -- `ScannerShape.dispatchContent_{anchor,alias,tag}_trace` hold a `scanNextToken_dispatchContent s c = .ok s''` step.
  -- 2026-11-08 (item 463, S3 slice (2)): stepHolders 2105 → 2112, dispHolders 406 → 409 — `DocBridge.scanDocumentStart_trace`,
  -- `scanDocumentEnd_trace`, `scanTagDirective_trace`, `scanDirective_trace` hold a scanner step; their consumers
  -- `ScannerShape.dispatchStructural_{documentStart,documentEnd,directive}_trace` hold a `scanNextToken_dispatchStructural s c = .ok (some s')` step.
  -- 2026-11-08 (item 464, S3 slice (3) first PR): stepHolders 2112 → 2122, dispHolders 409 → 416 — the
  -- `TraceOf/FlowBridge` lemmas (`indicatorTok`, five indicator twins, two quoted twins, `goOut_indicator`)
  -- and the seven `ScannerShape.dispatchFlowIndicators_*` / `dispatchContent_*Quoted_trace` consumers.
  -- 2026-11-08 (item 464, review): stepHolders 2122 → 2124 — the key-context twins `FlowBridge.scanDoubleQuoted_key_trace` /
  -- `scanSingleQuoted_key_trace` hold the quoted scanner step; the two `*_blockKey_to_key` relabels hold none.
-- 2026-11-12 (item 486, S3 slice (4) PR 1): stepHolders 2109 → 2114, dispHolders 412 → 417 — `TraceOf/ContentBridge`:
-- the three twins take `h_dispatch : scanNextToken_dispatchContent s_ad c = .ok s'`, the two `dispatchContent_*_tokens` helpers `hok`.
-- 2026-11-12 (item 487, the K caller): stepHolders 2114 → 2118 (`tailOf_preprocess_eq`, `contentLead_of_interior`,
-- `content_prop_tail_kept`, `accum_step_content_traceK`), dispHolders 417 → 420 (the last three read `h_dispatch`),
-- dispTwoCorr 31 → 32 (`contentLead_of_interior` reads the surface at `sc` and at `s_prep`).
-- 2026-11-15 (item 520): stepHolders 2103 → 2105, dispHolders 420 → 422 — `accum_step_flow_pairK` and
-- `dispatchFlow_km_faces` (ContentBridge §10) each hold `h_preprocess` + `h_dispatch` (the flow fold's two steps).
-- 2026-11-18 (item 526, α): stepHolders 2100 → 2102 — `TSLYamlStream.docEnd` / `directive` (DocBridge §α) hold
-- a step's `.ok` hypothesis (`scanDocumentEnd` / `scanDirective`), as the leaves they re-read do.
-- 2026-11-18 (item 527, β PR 1): stepHolders 2102 → 2104 — `TPendingNode.directive_step` / `docEnd_step` (StreamBridge)
-- hold a step's `.ok` hypothesis (`scanDirective` / `scanDocumentEnd`), as the leaves they re-read do.
-- 2026-11-22 (item 531, β PR 4): stepHolders 2106 → 2110, dispHolders 427 → 431, dispTwoCorr 33 → 37 —
-- `TPendingNode.content_step_routed` / `_docStart` / `_docEnd` / `_props` (StreamBridge) each hold the content dispatch's `.ok`
-- with both `ScannerSurfCorr` ends, as `content_step_noPending` does.
-- 2026-11-19 (item 529, β PR 3): stepHolders 2105 → 2106, dispHolders 426 → 427, dispTwoCorr 32 → 33 —
-- `TPendingNode.content_step_noPending` (StreamBridge) holds the content dispatch's `.ok` with both
-- `ScannerSurfCorr` ends (`hcorr` / `hcorr'`), as `content_dispatch_routed` does; P7 predicted stepHolders only.
-- 2026-11-19 (item 528, β PR 2): stepHolders 2104 → 2105 — `directive_step_noPending` / `_run` / `docEnd_step` (StreamBridge)
-- hold a step's `.ok` hypothesis (three, were two).
-- 2026-12-10 (item 603): stepHolders 2169 → 2172 — `levelsOf_open_colon_of_right`, `compactColon_of_block` (StreamBridge) hold the preprocess's `.ok`
-- and `scanValue_indents_eq` the `scanValue`'s; the ladder's TYPED and SURF edge / chain +1 each (`compactColon_of_block`).
-- 2026-12-10 (item 600): stepHolders 2167 → 2169 — `compactOpen_of_block` and `indicatorOpen_of_frames0` (StreamBridge) hold the preprocess's `.ok`;
-- the ladder's TYPED and SURF edge / chain +1 each (`compactOpen_of_block`).
-- 2026-11-24 (item 534, β PR 6): stepHolders 2111 → 2116, dispHolders 432 → 437, dispTwoCorr 37 → 42 — the fold step `content_sep_of_preprocess` / `content_step_park` and `content_step_at` /
-- `content_step_block` / `content_step_mapValue` (StreamBridge) hold the content dispatch's `.ok` with both `ScannerSurfCorr` ends.
-- 2026-11-23 (item 532, β PR 5): stepHolders 2110 → 2111, dispHolders 431 → 432 — `content_leaf_at` (ContentBridge) holds the
-- content dispatch's `.ok` with one `ScannerSurfCorr` end as a hypothesis (the other is its conclusion's).
-- 2026-11-24 (item 535): stepHolders 2116 → 2108, dispHolders 437 → 429 — the eight unreferenced dispatcher-arm corollaries of `ScannerShape`
-- (`dispatchStructural_*_trace` ×3, `dispatchFlowIndicators_*_trace` ×5) are deleted; each held a dispatcher's `.ok`.
-- 2026-11-25 (item 538, β PR 7): stepHolders 2108 → 2109, dispHolders 429 → 430 — `TPendingNode.question_step` (StreamBridge) holds the
-- block-indicator dispatch's `.ok` at `?`.
-- 2026-11-28 (item 546, Row 19): stepHolders 2113 → 2115 — `directive_step_docEnd` (StreamBridge), the `%` step behind a `...`, and `directive_step_park`, the one `%` step.
-- 2026-12-02 (item 548): stepHolders 2115 → 2122 — the five projections of `ScanTraceGap` (`block`, `flowOpen`, `flowStep`, `flowClose`,
-- `finish`: `scanNextToken`'s `.ok` is a direct premise of each), `scanLoop_trace_of_gap` (`scanLoop`'s `.ok`) and `scan_trace_of_gap` (`scan`'s).
-- The constructor is NOT a holder: its equations sit inside its fields' types.  Listed by `readDecl` on each name (review of the item).
-- 2026-12-02 (item 552): stepHolders 2124 → 2125, dispHolders 434 → 435 — `key_step_coupled` (StreamBridge) holds `h_preprocess` / `h_dispatch`, the in-flow key step's token side.
-- 2026-12-02 (item 551): stepHolders 2122 → 2124, dispHolders 433 → 434 — `goOut_preprocess_inFlow` (the in-flow preprocess is silent) and
-- `dispatchFlow_pushes` (a flow indicator pushes one silent real token), ContentBridge; named off their statements, not listed by `readDecl`.
-- 2026-12-03 (item 555): stepHolders 2125 → 2127 — `ScanBundle.step` and `flow_fold_step` (StreamBridge) each hold
-- one `scanNextToken` equation (named from their statements; the reader does not list holders).
-- 2026-12-03 (item 558): stepHolders 2128 → 2129 — `flow_open_step` (StreamBridge) holds one `scanNextToken`
-- equation (named from its statement; the reader does not list holders).
-- 2026-12-04 (§5.6 [39] `%` escapes): stepHolders 2129 → 2130, dispHolders 435 → 436, the content
-- dispatch's decls 197 → 198 — `propertyScanEscapesOk_of_dispatch` (StructureProduction) holds the `!` arm's dispatch equation.
-- 2026-12-05 (item 565): stepHolders 2131 → 2132, dispHolders 436 → 437, the content dispatch's decls 198 → 199 —
-- `TPendingNode.props_floor` (StreamBridge) holds the property arm's dispatch equation (named from its statement).
-- 2026-12-06 (item 568): stepHolders 2136 → 2137 — `docEnd_landing` (StreamBridge) holds the preprocess step.
-- 2026-12-07 (item 582): stepHolders 2152 → 2153 — `directive_of_depth0` (StreamBridge) holds the preprocess step.
-- 2026-12-07 (item 585): stepHolders 2153 → 2156, dispHolders 440 → 442 — `content_end_gate`, `flow_dispatch_gate` hold a dispatch, `marker_of_depth0` the preprocess step.
-- 2026-12-07 (item 586): stepHolders 2156 → 2159, dispHolders 442 → 444, dispTwoCorr 42 → 44 — `docEnd_landing_content`, `content_step_floor` hold the
-- content dispatch and two cursor ties; `content_of_depth0` holds the preprocess step (`ContentStep` holds the dispatch in a definition).
-- 2026-12-09 (item 594): stepHolders 2159 → 2161 — `content_of_park` and `content_of_frames0` hold the preprocess step.
-- 2026-12-09 (item 596): stepHolders 2161 → 2162, `scanNextToken_preprocess` decls 273 → 274 — `levelsOf_content_of_right` holds the preprocess step.
-- 2026-12-10 (item 598): stepHolders 2162 → 2166 (2167 with item 597), `scanNextToken_preprocess` decls 274 → 278 — `levelsOf_open_of_right`, `rootOpen_of_landing`, `rootOpen_of_frames0` and `rootOpen_of_docStart` hold the preprocess step.
  -- Item 604: +4 / +2 — the four `…_cover_at` lemmas hold a step, `dispatchBlockIndicators_cover_at` and `resume_cover_of_indicator` the dispatch.
  -- Item 609: +2 / 0, `scanNextToken_preprocess` decls 285 → 287 — `open_of_landing` and `nestedOpen_of_park` hold the preprocess step.
  -- Item 630: +1 — `scanBlockScalar_forbiddenFree` holds the block-scalar step.
  -- Item 629: +2 — `lineStart_of_indicator` and `lineStart_of_content` hold the preprocess step.
  -- Item 632: +5 — five of the item's declarations mention a step function (`skipToContent`, `scanDirective`); which five was not read off the census.
  -- Item 638: +15 / +5 — the whole-step `[206]` walk of `ForbiddenFree.lean` (the leaf `…_inline` lemmas, the four `dispatch…_forbiddenFree`, `scanNextToken_preprocess_forbiddenFree`, `scanNextToken_forbiddenFree`); which declarations was not read off the census.
  -- Item 645: +3 — the base lemmas of `ForbiddenFree.lean`; three of its new declarations state `scanNextToken` (`scanNextToken_scanBase`, `scanLoop_scanBase`, `scan_scanBase`), not read off the census.
  -- Item 648: +6 / +1 — the flow-key stack lemmas of `StreamBridge.lean`: every new lemma but `corr_suffix_of_offset_le` states a step function; `dispatchFlowIndicators_keyStack` holds the flow dispatch.
  -- Item 666: +8 — the `[206]` transports of `StreamBridge.lean` (`docFree_of_landing`, `docFree_read`, `docFree_back`, `TFrames0At.back_step`, …) state a step function; which eight was not read off the census.
  -- The block `?` lookahead proof holds the dispatch and both cursor ties.
  -- item 854: stepHolders +1 — `validateAliasClose_block` reads the alias close.
  -- item 929: stepHolders +1, dispHolders +1 — `stayProp_of_full` holds the content dispatch.
  -- item 931: stepHolders +2, dispHolders +1 — `noClose_of_aliasOnProp` holds the content dispatch, `contentPark_of_unclosable` the preprocess step.
  -- item 937: stepHolders +3 — `indents_eq_of_right` and the two transports of `Proofs/Serialization/TraceOf/ContentTransports.lean` hold the preprocess step.
  -- item 995: stepHolders +2 — the offset twins `preprocess_saved_key_offset_post`, `preprocess_saved_key_offset` hold the preprocess step.
  "stepHolders=2784 dispHolders=582 dispTwoCorr=48 fns=75 fnsIx=26"  -- item 1058: stepHolders +26, dispHolders +6 (`blockInd_doc`, `indicator_last`, `flowInd_doc`, `flow_flag`, `contentArm`, `content_flag`): `TraceOf/CloseKeySide`'s step lemmas, moved from the test tree; item 1017: stepHolders +5 (`land_of_prop`, `not_runOwed`, `noColon_saved`, `bare_of_prop`, `noColon_of_owed` (ContentTransports) hold the preprocess step); item 1012: stepHolders +3 (`noColon_content`, `prop_step`, `noColon_prop` hold the preprocess step; the dispatch is inside `ContentStep`); item 950: stepHolders +2, dispHolders +1 (`Proofs/Scanner/LineOpenGuard.lean`: the strict-right twins in, `scanTag_col_pos` out; `dispatchContent_props_col_lt` holds the content dispatch; population, the other names not read off the census); item 947: stepHolders +5 (the five lemmas of `Proofs/Serialization/TraceOf/ContentTransports.lean` that read the preprocess; population); item 921: stepHolders +5 (`Proofs/Scanner/KeySlot.lean`: the block-indicator arm and the `:` against the top level; population, the names not read off the census); item 919: stepHolders +5, dispHolders +1 (`Proofs/Scanner/KeySlot.lean`: the saved keys' slots through preprocessing, the directive, the unwind and one dispatch; population, the names not read off the census); item 911: +1/+1, `stayProp_of_crossed` holds the content dispatch; item 906: stepHolders +16, dispHolders +3 (`StepFacts.lean`: the step lemmas of the three facts state `scanNextToken`, its preprocessing or a dispatch; `quiet_directive`, `behind_step` and `atIndent_step` hold a dispatch; population, the names not read off the census); item 896: stepHolders +2, dispHolders +1 (`scanValue_stamps` states `scanValue`, `colon_step_stream` holds the block dispatch; population); item 897: stepHolders +32, dispHolders +4 (`Proofs/Scanner/CursorReplay.lean`: the `CursorInv` walk, one `…_cur` lemma per scanner function that returns `Except`; the four are `dispatchFlowIndicators_cur`, `dispatchBlockIndicators_cur`, `dispatchStructural_cur`, `dispatchContent_cur`); item 891: stepHolders +33, dispHolders +7 (`Proofs/Scanner/DirectiveReplay.lean`: the `seenYamlDirective` walk through the scalar, tag and indicator scanners and the fold's arms; `dispatchBlockIndicators_sy`, `dispatchFlowIndicators_sy`, `dispatchContent_sy`, `dispatchFlow_low`, `dispatchBlock_low`, `dispatchContent_low`, `Inv_dispatchStructural` hold a dispatch; which 33 was not read off the census).  2591 / 545 was item 892: stepHolders +35, dispHolders +7 (the frame and step walk of `Proofs.Scanner.AnchorReplay`: the lemmas that hold a step or dispatch equation; which 35 was not read off the census); item 879: stepHolders +14, dispHolders +1 (population: the pending-mark step lemmas of `PendingKeySound.lean` and the frame lemmas over `pendLevels`; `explicit_colon_step` holds the dispatch); which fourteen was not read off the census; item 877: stepHolders +21, dispHolders +5 (the step walk of `Proofs/Scanner/FlowReplay.lean`: `Keep_dispatchStructural`, `Keep_dispatchBlock`, `Keep_dispatchContent`, `dispatchContent_pushPlain`, `Good_dispatchFlow` hold a dispatch; which 21 was not read off the census); item 878: stepHolders +15, dispHolders +4 (the lemmas of `Proofs.Scanner.IndentReplay` that hold a step or dispatch equation); item 866: stepHolders +2, dispHolders +2 (`offerPred_dispatchBlock`, `level_of_nodeLast_step`); item 864: stepHolders +5, dispHolders +1 (`flow_dispatch_lastReal`; `lastReal_of_step`, `armed_of_step`, `underRun_crossed`, `slotStand_of_underRun`); item 853: stepHolders +2, dispHolders +2 (`dispatchContent_colon_start`, `NextIsSep.not_dispatch`); item 823: stepHolders +11, dispHolders +6 (the key-line lemmas over `scanValue`, `dispatchFlowIndicator` and the content step; which was not read off the census); item 827: stepHolders +2 (`preprocess_fresh_of_flag`, `lineStart_fresh`); item 822: stepHolders +1, dispHolders +1 (`colon_explicit_refused`); item 820: stepHolders +1 (`colon_keyCol`); item 818: stepHolders +1, dispHolders +1 (`topLanding_of_nodeLast`); item 819: stepHolders +20, dispHolders +5 (`BlockBalance`'s lemmas over `scanNextToken` and the dispatchers); item 817: stepHolders +3, dispHolders +1 (the lemmas of the column-0 marker case); item 815: stepHolders +2 (the new `shape` declarations that state `scanFiltered`; which two was not read off the census); item 816: stepHolders +3, dispHolders +1 (`block_step_bare`, `nodeArmed_of_step`, `stayTop_of_nodeLast_indicator`); item 814: stepHolders −1, dispHolders +1 (+2 / +2 `content_step_parts`, `level_of_nodeLast_content`; −3 / −1 the four `LineOpenGuard` lemmas deleted); item 813: stepHolders −1 (the projection `IffGap.verdict` is gone; `verdict_of_trace` states no step function); item 810: stepHolders +5, dispHolders +1 (`dispatchContent_prop_flags`, `anchorHeld_of_flow_step`, `anchorHeld_of_open`, `propOpen_of_stayProp`, `sideOpenProp`); item 806: stepHolders +4 (`flowKeyOpen_of_props`, `flowKeyOn_of_propKey`, `ScanPrefix.pred_unique`, `ScanPrefix.seed_no_pred`); item 803: stepHolders +8, dispHolders +2 (`flow_step_ivl`, `open_step_ivl`, the `…_ivl` field lemmas, `KeyOpenPathOn`'s lemmas, `sideCloseKeyValue`); item 800: stepHolders +3 (`scanBlockScalarBody_stop`, `scanBlockScalar_stop`, `dispatchContent_blockScalar_stop`), dispHolders +1 (the last); item 798: stepHolders +1 (`close_step_last`); item 795: each +1 (`blockExplicitValueAt_of_dispatch`, the explicit-value `:` bridge); item 793: stepHolders +1 (`close_step_col`); item 790: stepHolders +4, dispHolders +2 (`step_kind`, `structural_none_boundary`, `structural_of_directive`, `not_flow_of_block`, `IndicatorStep.char`; which four was not read); item 775: stepHolders +3 (`slotHeld_of_open`, `flowKeyOnly_open`, `flowKeyOnly_fold_step`); item 773: stepHolders +2 (`SlotHeld.preprocess`, `slotHeld_of_flow_step`); item 769: stepHolders +5, dispHolders +4 (`danglingPark_of_dispatch_stayRun`, `finishedLast_of_stayProp`, `contentPark_of_dangling`, `not_propLast_dispatchBlock`, `not_finishedLast_dispatchBlock`); item 765: stepHolders +2 (`preprocess_saved_key_col_post`, `colonKey_of_seqColumn`); item 761: stepHolders +3 (`colonKey_of_savedBody`, `colonKey_of_valueLine`, `colonKey_of_saved`); item 759: stepHolders +2, dispHolders +1 (`dispatchContent_key_pos`, `colonKey_of_multiline`); item 755: stepHolders +1 (`floor_of_right`); item 751: stepHolders, dispHolders +1 (`danglingPark_of_dispatch_crossed`); item 743: stepHolders +2 (`colon_of_landing`, `colonOpen_of_park`); item 737: stepHolders +1 (one of `not_propLast_docStart` / `not_propLast_scanValue`; which was not read); item 735: stepHolders +12, dispHolders +9 (`FlowKeyRight`: the four `_keysFrom`, `step_elim`, `structural_flow_right`, `preprocess`, `step`; `walkKept_of_flow_step` and its arms); item 733: stepHolders (`colonWalk_of_step`); item 731: stepHolders +1 (`keyStayAt_of_frames0`; `levelsOf_shut_keyColon` replaces `levelsOf_keep_keyColon`); item 729: stepHolders +2 (`seqAtOpen_of_park`, `seqAt_of_frames0`); item 727: stepHolders +5, dispHolders +2 (`levelsOf_open_of_right`, `levelsOf_stay`, `dispatchFlow_open_walk`, `levelsOf_dispatchContent`; the `WalkKept` premises); item 725: stepHolders +1, `propAhead_of_prop`; item 723: stepHolders +4, dispHolders +4, dispTwoCorr +1, `anchorLast_of_anchor`, `tagLast_of_tag`, `propFull_of_prop`, `props_step_props`; item 722: stepHolders +2, `directive_of_frames0`, `dirInv_of_prefix`; item 712: stepHolders +2, dispHolders +1, `danglingPark_of_dispatch_body`, `preprocess_realPrev`; item 709: stepHolders +1, `keyFrames0_of_right` holds the preprocess step; item 705: stepHolders +2, `contentStay_of_frames0` and `contentOwed_of_frames0` hold the preprocess step; item 702: stepHolders +4, dispHolders +1, `dangling_check_of_step`, `dangling_none_of_step`, `landing_ska_col0` and `not_nodeLast_dispatchBlock` state a step function, the last the block-indicator dispatch (which four was not read off the census); item 701: stepHolders +3, dispHolders +2, `scanValue_peek_ne_tab` holds a `scanValue` `.ok`, `dispatchContent_colon_peekAt` and `laterColonOk_of_scanValue` a dispatch `.ok`; item 698: +1 / +1, `propLast_of_prop` holds the content dispatch; item 692: stepHolders +2, `scanKey_peek_ne_tab` and `noTabAt_of_scanKey` hold a `scanKey` `.ok`; item 691: stepHolders +4, dispHolders +1, `not_nodeLast_of_prop` holds the content dispatch, `not_nodeLast_scanBlockEntry`, `not_nodeLast_scanKey`, `not_nodeLast_scanValue` a scan; item 689: stepHolders +1, `indicator_of_frames0` holds a preprocess `.ok`; item 685: stepHolders +2, dispHolders +1, `not_entryLast_of_content` holds the content dispatch and `not_entryLast_scanValue` the `:` scan; item 682: +1, `skipToContentWs_tab_stream_level` holds a `skipToContentWs` `.ok`; item 681: +3, `keyAt_of_content`, `colonKey_of_propKey`, `propColonKey_of_content` hold a preprocess `.ok`; item 678: +1, `not_keyOwed` holds a preprocess `.ok`; item 669: +2 / +2, `nodeLast_of_content` and `nodeLast_of_flowClose` hold a dispatcher's `.ok`; item 661: −2, the four `finish` projections of the gaps over the frames' state gone, `finish_of_frames0` and `preprocess_none_of_scan_none` in; item 658: +7, the five projections of `FramesColonGap` that hold `scanNextToken`'s `.ok` and two more of the item's declarations (which two was not read off the census);  -- item 656: +7, the five projections of `FramesKeyGap` that hold `scanNextToken`'s `.ok`, `flowKeyOn_open`, `flowKeyOn_fold_step`;  -- item 655: +5 / +4, `ValueTail.preprocess_walk` (preprocess), `content_walk` (content dispatch), `content_step`, `content_step_back`, `dash_open` (both)  -- item 654: +5, the projections of `FramesFlowGap` that hold `scanNextToken`'s `.ok`; item 652: +3, `levelsOf_flow_open`, `flowOpen_of_frames0`, `flowFrames_fold_step` state the step; item 651: +5, the projections of `FramesGap` that hold `scanNextToken`'s `.ok` (`block`, `flowOpen`, `flowStep`, `flowClose`, `finish`) they replace  -- item 635: +2 / +1, `keyScalar_of_dispatch` (content dispatch) and `keyContentOn_of_props` (preprocess)  -- item 633: +1 / +1, `dispatchContent_quoted_possible` holds the content dispatch  -- item 625: +6, `levelsOf_keep_keyColon`, `keyColon_of_keyFramesOn`, `keyColon_of_keyStay0`, `keyContentOn_of_landing`, `keyStay_of_finished`, `keyStay_of_frames0` hold the preprocess step  -- item 622: +2, `keyContent_of_park`, `keyContent_of_frames0` (the root lemma renamed `keyContent_of_root`) hold the preprocess step  -- item 619: +4, `levelsOf_open_keyColon`, `keyColon_of_keyFrames0`, `keyContent_of_landing`, `keyContent_of_frames0` hold the preprocess step  -- item 618: +3, `colonStay_of_landing`, `colonStay_of_finished`, `colonStay_of_frames0` hold the preprocess step  -- item 614: +4, `levelsOf_preprocess_suffix`, `stay_of_landing`, `resumeStay_of_finished`, `resumeStay_of_frames0` hold the preprocess step  -- item 612: +2, `marker_of_park` and `marker_of_frames0` hold the preprocess step  -- item 597: +1 / +1, `seqTop_refuted_at_colon_cleared` holds the `:` dispatch  -- item 574: +1 / +1, `dispatchStructural_of_boundary` (ForbiddenFree) holds the structural dispatch  -- item 566, review: +1 / +1, `content_offset_pos` holds a content dispatch (its decls 199 → 200)  -- item 566: +3, `preprocess_goOut`, `open_facts_of_depth0`, `flow_open_of_depth0` (the first two hold a preprocess: decls 263 → 265; cause inferred from the statements)  -- item 561: +1, `SDepth0.step` holds one `scanNextToken`; 2026-11-15 (item 517): +1/+1, `content_km_transport_any` (ContentBridge) holds `h_pre` / `hok`, the T mask's content-step transport; (item 512): +1/+1, `marks_step_content` holds `h_preprocess` / `h_dispatch`; 2026-11-14: `Proofs.Scanner.StructDepth` deleted (owner's ruling on items 446–452): its (γ1) `DInv` readers leave, stepHolders 2120 → 2103, dispHolders 422 → 418; `ScannerShape.scanFiltered_noComment` (item 451's holder) deleted with it: 2103 → 2102; `DocStartLiveInv.scanFiltered_liveF` too: 2102 → 2101  -- 2026-11-13 (item 489): +1/+1, `accum_step_content_pairB` holds `h_dispatch`; 2026-11-14 (item 490): +1/+1, `accum_step_content_pairK` holds it too
-- 2026-12-06 (item 569): stepHolders 2137 → 2140 — the biconditional's skeleton in `TraceOf/Converse.lean` (`IffGap`,
-- `IffGap.converse`, `parse_iff_grammar_of_gap` are the module's only new statements; the guard prints the count, not the names).
-- 2026-12-07 (item 573): stepHolders 2140 → 2143, dispHolders 438 → 439 — `flow_dispatch_bracket` holds the flow dispatch;
-- `open_step_bracket` and `open_no_residue` hold `scanNextToken` (cause inferred from the statements; the guard prints the count, not the names).

/-- **The ladder, at each population.**  `edge` is a production whose right
    endpoint is the step's output; `chain` requires a path to it from another
    correspondence's position, existential midpoints allowed — which is what
    `implicitKeyHead_of_dispatch` needs and a single edge misses.  The counts
    fall 299 → 28 → 18 → 6 → 1 as the question tightens from availability to
    derivation. -/
-- 2026-10-24 (B3 [66] col-0 threading): TYPED 20/7/3 → 22/4/4, SURF 18/6/2 → 20/3/3 — the parks now export
-- the grammar endpoint `sp_gram` directly, so three chain-only correspondences became edges and the
-- explicit JSON-key twins add two.
-- 2026-10-29 (item 389): TYPED edge 22 → 23, SURF edge 20 → 21 — `contentLanding_indents_eq` holds the content dispatch typed through `ScannerSurfCorr`.
-- 2026-10-29 (item 396): flowOpen_floor_at_prep deleted — one TYPED and one SURF holder fewer on the ladder.
-- 2026-11-12 (item 487, the K caller): TYPED edge 22 → 23 — `accum_step_content_traceK` holds the content dispatch
-- typed through `ScannerSurfCorr` (item 389's reading); SURF/SPEC unmoved.
-- 2026-11-22 (item 531, β PR 4): TYPED edge 24 → 28, chain 5 → 9 — the four content steps off the parks hold the dispatch typed at
-- the preprocessed state, as `content_step_noPending` does; `scanNextToken_dispatchContent` decls 187 → 191.
-- 2026-11-19 (item 529, β PR 3): TYPED edge 23 → 24, chain 4 → 5 — `TPendingNode.content_step_noPending` holds
-- `scanNextToken_dispatchContent … = .ok s'` typed at the preprocessed state, one more rung on the content dispatch's
-- ladder (the twin of `content_dispatch_routed`); the per-function reading `scanNextToken_dispatchContent` decls 186 → 187.
-- 2026-11-24 (item 534, β PR 6): TYPED edge 28 → 31, chain 9 → 12 — `content_step_at` / `_block` / `_mapValue` hold the dispatch
-- typed at the preprocessed state with its output correspondence a hypothesis; `scanNextToken_dispatchContent` decls 192 → 195.
-- 2026-11-23 (item 532, β PR 5): the ladder unmoved — `content_leaf_at` holds the content dispatch typed at the preprocessed
-- state but its output correspondence is a CONCLUSION, so it is no edge; the per-function reading's decls 191 → 192.
-- 2026-12-06 (item 568): TYPED edge 33 → 34, chain 14 → 15; SURF edge 21 → 22, chain 4 → 5 — `docEnd_landing` (StreamBridge)
-- holds the preprocess step with both correspondences as hypotheses and concludes the Surface landing behind `...`.
-- 2026-12-07 (item 586): TYPED edge 34 → 36, chain 15 → 17; SURF edge 22 → 23, chain 5 → 6 — `docEnd_landing_content` and
-- `content_step_floor` (StreamBridge) hold the preprocess step and the content dispatch with both correspondences; the first
-- concludes the Surface landing behind `...`.
-- 2026-12-10 (item 598): TYPED edge 36 → 37, SURF edge 23 → 24 — `rootOpen_of_landing` (StreamBridge) holds the preprocess
-- step with both correspondences as hypotheses.
-- 2026-12-10 (item 609): TYPED edge 40 → 41, SURF edge 27 → 28 — `open_of_landing` (StreamBridge) holds the preprocess
-- step with both correspondences as hypotheses, as `rootOpen_of_landing`, now its caller.
def expectedLadder : List String :=
  -- Item 614: TYPED edge 41 → 42, SURF edge 28 → 29 — `stay_of_landing` holds the preprocess step and both cursor ties.
  -- Item 618: TYPED edge 42 → 43, SURF edge 29 → 30 — `colonStay_of_landing` holds the preprocess step and both cursor ties.
  -- Item 666: TYPED edge 44 → 46, chain 19 → 20, SURF edge 31 → 33, chain 8 → 9 — the `[206]` transports of `StreamBridge.lean` hold a step with both cursor ties (the chain is `flow_route_park`; the two edges were not read off the census).
  -- Item 723: TYPED edge 47 → 48 — `props_step_props` holds the preprocess step with both cursor ties, as `content_step_floor`.
  -- `blockQuestionAt_of_dispatch` adds a literal edge and chain in TYPED and SURF.
  ["TYPED edge=54 chain=25 fnEdge=4 fnChain=3",  -- item 947: TYPED edge and chain +1 (`not_underRun_of_right` reads the preprocess and both correspondences); item 864: TYPED edge and chain +1 (`underRun_crossed` reads the preprocess and both correspondences); item 857: TYPED edge and chain +1 (`underRun_col` reads the preprocess and both correspondences); item 795: TYPED and SURF edge and chain +1 each (`blockExplicitValueAt_of_dispatch`); item 743: TYPED edge 48 → 49, SURF edge 33 → 34, `colonOpen_of_park` takes the preprocess step with both correspondences; item 642: TYPED edge 45 → 43, SURF edge 32 → 30, two key producers now take the entry (`KeyEntry`) instead of the preprocess step with both ties  -- item 625: TYPED edge 44 → 45, SURF edge 31 → 32, one of the six lemmas of item 625  -- item 619: TYPED edge 43 → 44, SURF edge 30 → 31, one of the four `key…` lemmas of item 619
   "SURF edge=36 chain=11 fnEdge=3 fnChain=3",  -- item 647: TYPED 43 → 44, SURF 30 → 31, one more step holder reads `SForbiddenFree`, now a Surface relation
   "SPEC edge=4 chain=1 fnEdge=2 fnChain=1"]

/-- The six that carry a Surface path across a scanner step.  Five are
    preprocessing's; the sixth holds both equations, which is why the per
    function counts (6 and 1) sum to more than the six declarations here. -/
-- 2026-10-24 (B3 [66] col-0 threading): `SSeparateLines_at_interior`, `keyctx_of_preprocess` and
-- `tab_refutes_dispatch` now read the park's `sp_gram` edge directly (no chain across the step); the
-- `_inline` twin still chains.
def expectedChainSurf : List Name :=
  -- item 534 (the fold step): `content_sep_of_preprocess` re-carries `indentedValue_reads_at_any_indent`'s separator across the step.
  -- item 568: `docEnd_landing` carries the landing behind `...` across the preprocess.
  [`L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.blockQuestionAt_of_dispatch,
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.content_sep_of_preprocess,
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.blockExplicitValueAt_of_dispatch,
   -- item 603: `compactColon_of_block`, the same for the `:` behind a `-`.
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.compactColon_of_block,
   -- item 600: `compactOpen_of_block` carries the `-` park's whitespace run across the preprocess (its `SIndent`).
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.compactOpen_of_block,
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.docEnd_landing,
   -- item 586: `docEnd_landing_content`, the same landing for a content character.
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.docEnd_landing_content,
   -- item 666: `flow_route_park` carries the `[206]` premise across the preprocess (both cursor ties).
   `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_route_park,
   `L4YAML.Proofs.StreamAccum.indentedValue_reads_at_any_indent,
   `L4YAML.Proofs.StreamAccum.preprocess_flow_thread,
   `L4YAML.Proofs.StreamAccum.tab_refutes_dispatch_inline]

/-- **And the one that carries a NUMBERED production across a content
    dispatch.**  Its conclusion pairs `SSeparateLines n sp_scan sp_prep` with a
    node reading from `sp_prep` to the dispatch's own output. -/
def expectedChainSpec : List Name :=
  [`L4YAML.Proofs.StreamAccum.indentedValue_reads_at_any_indent]

/-- The two functions, with how many of their holders carry the path.  Item 267
    adds two holders of preprocessing's equation — the carrier's source and the
    dedent it reads it through — and neither carries a path, so only the first
    number moves.  Item 269 adds the third, `preprocess_floor_eq`, which is
    where both of those now spend the equation; it carries no path either.
    Item 272 adds the fourth, `underRunEnd_landing_on_stack`, which hands the
    equation to the source rather than reading a position off it — so it is a
    holder and not a path, and the second number stays at six.  Item 284 adds
    eleven holders of preprocessing's equation and one of the content
    dispatch's, all of them the slot face's transport and gate lemmas —
    `slotFace_preprocess`, `slotRun_of_dn`, `slotRun_of_offer`,
    `preprocess_tokens_of_indents_eq`, `preprocess_pop_pred_nonprop`,
    `preprocess_indents_of_size_le_one`, `slotGateAt_of_pop`,
    `slotGateAt_of_offerPred`, `slotGateAt_of_propsPark`,
    `slotGateAt_of_parkSource`, `slotGateAt_of_noPending`, and
    `slotGateAt_spend` for the dispatch — and none carries a path, so both
    second numbers hold.  DOCS item 287 adds one holder of preprocessing's
    equation, `block_dispatch_deferred_inline`, with no path.  DOCS item 293
    adds four holders of preprocessing's (`preprocess_saved_key_possible_post`,
    `preprocess_possible_of_live0`, `close_poss_of_base`, `content_live0`) and
    three of the content dispatch's (`live_of_dispatch`,
    `dispatchContent_blockScalar_ska`, `content_live0`), none with a path.
    DOCS item 299 adds two holders of each, the `docStartLine` field's
    transport: `preprocess_preserves_docStartLine` and `ad_docStartLine` hold
    preprocessing's equation, `dispatchContent_preserves_docStartLine` and
    `dispatchContent_docStartLine` the content dispatch's, none with a path.
    DOCS item 300 adds one holder of preprocessing's, `flowOpen_marker`, with
    no path. -/
-- 2026-10-20 (item 309): `scanNextToken_preprocess` decls 209 → 212 (the sentinel transports and the refutation).
-- 2026-10-21 (item 313): both steps' declaration counts +2 — `ExplicitValueRefused.step_content` and
-- `PackAlt.step_content` hold the preprocess and the content dispatch as hypotheses.
-- 2026-10-21 (item 314): the dispatch rung +2 (the two `step_dispatch` declarations); the preprocess rung stands.
-- 2026-10-21 (item 315): the dispatch rung +1 — `entryPropsKeyPack_of_dispatch`.
-- 2026-10-21 (item 318): `preprocess decls` 214 → 216 — the block lane's two transports and their two wrappers hold the
-- preprocess (+4), item 309's `preprocess_currentIndent_neg` and `indent_neg_dis_of_park`, deleted, held it too (−2).
-- 2026-10-21 (item 324): `scanNextToken_preprocess decls` 216 → 218 — the two preprocess-transport lemmas of the alternative
-- family (`ExplicitValueRefused.step_preprocess`, `PackAlt.step_preprocess`) read the preprocess equation; the content dispatch stands.
-- 2026-10-23 (item 349): `stepHolders` 1819 → 1821, `dispHolders` 332 → 334 — `not_blockEntryCandidate_of_dispatch_none`
-- and `indicatorAt_false_of_dispatch_none` hold the block-indicator dispatch equation.
-- 2026-10-23 (item 348): `scanNextToken_preprocess decls` 223 → 224 — `preprocess_col0_dead` (the column-0 landing fact).
-- 2026-10-24 (B3 [66] col-0 threading): dispatchContent 146 → 157, preprocess 224 → 240 holders (gate / JSON-key
-- / reservation lemmas); preprocess chain 6 → 3 — three carriers now read the `sp_gram` edge directly.
-- 2026-10-29 (item 389): dispatchContent decls 159 → 160 (`contentLanding_indents_eq`), preprocess 243 → 246 (it plus `preprocess_currentIndent_le`, `preprocess_indents_eq_of_le`).
-- 2026-10-30 (item 407, flow carrier `pendingKeys` conjunct): per-function decls 248 → 249 — `preprocess_pendingKeys_of_inFlow` reads `scanNextToken_preprocess`.
-- 2026-11-05 (capstone 7.7 S3 (b), `DirectivesClosed`): dispatchContent decls 162 → 165
-- (`dispatchContent_preserves_directivesPresent`, `dispatchContent_shape`, `PostInv_dispatchContent`),
-- preprocess 251 → 253 (`preprocess_preserves_directivesPresent`, `DirInv_preprocess`).
-- 2026-11-07 (item 447): per-function decls `scanNextToken_preprocess` 253 → 255 (`preprocess_preserves_flowLevel`,
--   `FlowSync_preprocess`), `scanNextToken_dispatchContent` 165 → 166 (`FlowSync_dispatchContent`) — `Proofs/Scanner/FlowSync.lean` (S3 (β2a)).
-- 2026-11-07 (item 449): per-function decls `scanNextToken_dispatchContent` 166 → 168 (`dispatchContent_live`, `LiveInv_dispatchContent`), `scanNextToken_preprocess` 255 → 257 (`LiveInv_preprocess`, `StrongSlot_preprocess`) — S3 (β2b).
-- 2026-11-08 (item 450): per-function decls `scanNextToken_dispatchContent` 168 → 169 (`TagExt_dispatchContent`), `scanNextToken_preprocess` 257 → 258 (`TagExt_preprocess`) — S3 (a).
-- 2026-11-08 ((γ1)): dispatchContent 169 → 170, preprocess 258 → 259 — `StructDepth.DInv_dispatchContent`
-- / `DInv_preprocess` hold the step equations.
-- 2026-11-12 (item 487, the K caller): dispatchContent decls 180 → 183 — `contentLead_of_interior`,
-- `content_prop_tail_kept`, `accum_step_content_traceK` (ContentBridge §5–§6); preprocess decls 251 → 254 —
-- `tailOf_preprocess_eq`, `contentLead_of_interior`, `accum_step_content_traceK` read `h_preprocess`.
-- 2026-11-13 (item 489): dispatchContent 183 → 184, preprocess 254 → 255 — `accum_step_content_pairB` holds
-- `h_dispatch` / `h_preprocess`.
-- 2026-11-14 (item 490): dispatchContent 184 → 185, preprocess 255 → 256 — `accum_step_content_pairK` holds
-- `h_dispatch` / `h_preprocess`.
-- 2026-12-06 (item 568): `scanNextToken_preprocess` decls 265 → 266, chain 4 → 5 — `docEnd_landing`.
def expectedPerFn : List String :=
  -- 2026-11-08 (item 459, review): dispatchContent decls 170 → 173 — the three `ScannerShape.dispatchContent_*_trace` consumers.
  -- 2026-11-08 (item 464, S3 slice (3) first PR): dispatchContent decls 173 → 175 — `ScannerShape.dispatchContent_{doubleQuoted,singleQuoted}_trace`.
  -- 2026-11-11 (item 484, ContentArm): dispatchContent decls 173 → 175 (`contentArm_of_dispatch`, the `accum_step_content`
  -- wrapper), preprocess 250 → 251 (the wrapper holds the preprocess equation too).
  -- 2026-11-12 (item 486, S3 slice (4) PR 1): dispatchContent decls 175 → 180 — `TraceOf/ContentBridge`'s three twins and
  -- its two `dispatchContent_{plain,blockScalar}_tokens` helpers.
  -- 2026-11-14: `StructDepth.DInv_dispatchContent` / `DInv_preprocess` left with the module (owner's ruling, items 446–452); 2026-11-15 (item 512): +1 / +1, `marks_step_content`
  -- 2026-11-15 (item 517): +1 / +1, `content_km_transport_any` (`TraceOf/ContentBridge`) — the T mask's content-step transport.
  -- 2026-12-07 (item 586): dispatchContent 201 → 203, preprocess 268 → 271 (chain 5 → 6) — `docEnd_landing_content`, `content_step_floor`
  -- hold both; `content_of_depth0` holds the preprocess step.
  -- 2026-12-13 (item 633): dispatchContent 204 → 205 — `dispatchContent_quoted_possible` holds the content dispatch.
  ["scanNextToken_dispatchBlockIndicators decls=189 chain=2",  -- item 1058: +2, `blockInd_doc`, `indicator_last` (CloseKeySide); item 896: +1, `colon_step_stream`; item 897: +1, `dispatchBlockIndicators_cur`; item 891: +2, `dispatchBlockIndicators_sy`, `dispatchBlock_low`; item 892: +2, `dispatchBlockIndicators_da`, `dispatchBlock_ar`; item 879: +1, `explicit_colon_step` (population); item 877: +1, `Keep_dispatchBlock`; item 878: +1, `RepInv_dispatchBlock`; item 866: +2, `offerPred_dispatchBlock`, `level_of_nodeLast_step`; item 822: +1, `colon_explicit_refused`; item 821: +2, `PropsAdjacent`; item 819: +1, `BalInv_dispatchBlock`; item 814: +2, `content_step_parts`, `level_of_nodeLast_content`; item 803: +1, `dispatchBlock_ivl_flow`
   "scanNextToken_dispatchContent decls=256 chain=1",  -- item 1058: +2, `contentArm`, `content_flag` (CloseKeySide); item 950: +1, `dispatchContent_props_col_lt`; item 931: +1, `noClose_of_aliasOnProp`; item 929: +1, `stayProp_of_full`; item 911: +1, `stayProp_of_crossed`; item 906: +2, `levels_content_of_prefix`, `keySaved_alias`; item 897: +1, `dispatchContent_cur`; item 891: +2, `dispatchContent_sy`, `dispatchContent_low`; item 892: +3, `dispatchContent_amp`, `dispatchContent_da`, `dispatchContent_ar`; item 877: +2, `dispatchContent_pushPlain`, `Keep_dispatchContent`; item 878: +1, `RepInv_dispatchContent`; item 853: +2, `dispatchContent_colon_start`, `NextIsSep.not_dispatch`; item 837: +1, `stayProp_of_dup`; item 823: +3, the content step's key-line lemmas; item 821: +2, `PropsAdjacent`; item 819: +2, `dispatchContent_push`, `BalInv_dispatchContent`; item 814: −1, `dispatchContent_restNoOpen` deleted; item 810: +1, `dispatchContent_prop_flags`; item 800: +1, `dispatchContent_blockScalar_stop` (`dispatchContent_blockScalar_at` since item 808); item 769: +2, `danglingPark_of_dispatch_stayRun`, `finishedLast_of_stayProp`; item 759: +1, `dispatchContent_key_pos`; item 751: +1, `danglingPark_of_dispatch_crossed`; item 735: +1, `dispatchContent_keysFrom`; item 727: +1, `levelsOf_dispatchContent`; item 712: +1, `danglingPark_of_dispatch_body`; item 701: +1, `dispatchContent_colon_peekAt`; item 698: +1, `propLast_of_prop`; item 691: +1, `not_nodeLast_of_prop`; item 685: +1, `not_entryLast_of_content` holds the content dispatch; item 669: +1, `nodeLast_of_content` holds the content dispatch; item 655: +3 / +4, `ValueTail.content_walk`, `content_step`, `content_step_back` hold the content dispatch; `preprocess_walk`, `content_step`, `content_step_back`, `dash_open` the preprocess step
   -- 2026-12-02 (item 551): preprocess 261 → 262 — `goOut_preprocess_inFlow` (ContentBridge §10b) holds the preprocess step's `.ok`.
   -- 2026-12-02 (item 552): preprocess 262 → 263 — `key_step_coupled` (StreamBridge) holds the preprocess step's `.ok`.
   -- item 666: preprocess +8 / chain +1 — the `[206]` transports hold the preprocess step (the chain is `flow_route_park`; which eight was not read off the census).
   -- item 879: preprocess +8 (population) — the pending-mark and `pendLevels` step lemmas hold the preprocess step; which eight was not read off the census.
   "scanNextToken_preprocess decls=495 chain=9"]  -- item 1058: +14 (CloseKeySide), `allowed_of_line`, `contentArm`, `directiveArm`, `docEndArm`, `landing_floor`, `landing_free`, `nodeLineOpen`, `open_bracket`, `open_directives`, `open_doc`, `open_flow`, `open_line`, `propOpen`, `saved_at_landing`; item 1017: +5, `land_of_prop`, `not_runOwed`, `noColon_saved`, `bare_of_prop`, `noColon_of_owed` (ContentTransports); item 1012: +3, `noColon_content`, `prop_step`, `noColon_prop`; item 995: +2, `preprocess_saved_key_offset_post`, `preprocess_saved_key_offset` (read off a diff of the listing); item 947: +5, `propDup_of_last`, `propOpen_down_of_stayProp`, `not_underRun_of_right`, `right_of_directives`, `level_of_left` of `Proofs/Serialization/TraceOf/ContentTransports.lean`; item 937: +3, `indents_eq_of_right` and the two transports of `Proofs/Serialization/TraceOf/ContentTransports.lean`; item 931: +1, `contentPark_of_unclosable`; item 919: +2, `Kept.preprocess`, `content_offset`; item 906: +5, `quiet_directive`, `marker_outside_flow`, `levelsPre_step`, `levels_content_of_prefix`, `keySaved_alias`; item 897: +1, `preprocess_cur`; item 891: +5, `preprocess_allowed`, `preprocess_runs`, `Inv_scanDocumentEnd`, `Inv_scanDirective`, `Inv_dispatchStructural`; item 892: +1, `preprocess_da`; item 877: +1, `Keep_preprocess`; item 878: +1, `RepInv_preprocess`; item 866: +1, `level_of_nodeLast_step`; item 864: +2, `underRun_crossed`, `slotStand_of_underRun`; item 857: +3, `underRun_col`, `OpenUnderRun.col`, `PropUnderRun.col`; item 850: +1, `open_step_indents`; item 849: +2, `preprocess_of_line_eq`, `preprocess_saved_key_post`; item 848: +1, `preprocess_line_ge`; item 839: +3, `keyProps_of_props`, `propLanding_sides`, `propKey_of_propKey`; item 838: +1, `keyOnly_of_frames0`; item 823: +6, the key-line lemmas that hold the preprocess step; item 827: +2, `preprocess_fresh_of_flag`, `lineStart_fresh`; item 820: +1, `colon_keyCol`; item 821: +5, `PropsAdjacent`; item 819: +1, `BalInv_preprocess`; item 818: +1, `topLanding_of_nodeLast`; item 817: +2, `flow_open_not_boundary`, `preprocess_indents_or_boundary`; item 816: +2, `block_step_bare`, `stayTop_of_nodeLast_indicator`; item 814: +2, `content_step_parts`, `level_of_nodeLast_content`; item 812: +2, `open_step_parts`, `slotStand_of_nodeLast`; item 810: +3, `anchorHeld_of_flow_step`, `anchorHeld_of_open`, `propOpen_of_stayProp`; item 806: +2, `flowKeyOpen_of_props`, `flowKeyOn_of_propKey`; item 803: +1, `open_step_ivl`; item 775: +2, `slotHeld_of_open`, `flowKeyOnly_open`; item 773: +1, `SlotHeld.preprocess`; item 769: +1, `contentPark_of_dangling`; item 765: +2, the same two; item 761: +3, the same three; item 759: +1, `colonKey_of_multiline`; item 755: +1, `floor_of_right`; item 743: +2, `colon_of_landing`, `colonOpen_of_park`; item 735: +1, `FlowKeyRight.preprocess`; item 733: `colonWalk_of_step`; item 731: +1, `keyStayAt_of_frames0`; item 729: +2, `seqAtOpen_of_park`, `seqAt_of_frames0`; item 725: preprocess +1, `propAhead_of_prop`; item 723: dispatchContent +4, preprocess +2, `anchorLast_of_anchor`, `tagLast_of_tag`, `propFull_of_prop`, `props_step_props`; item 722: +2, `directive_of_frames0`, `dirInv_of_prefix`; item 712: +1, `preprocess_realPrev`; item 709: +1, `keyFrames0_of_right`; item 705: +2, `contentStay_of_frames0`, `contentOwed_of_frames0`; item 702: +3, `dangling_check_of_step`, `dangling_none_of_step`, `landing_ska_col0`; item 689: +1, `indicator_of_frames0`; item 681: +3, `keyAt_of_content`, `colonKey_of_propKey`, `propColonKey_of_content` hold the preprocess step.  -- item 678: +1, `not_keyOwed` holds the preprocess step.  -- item 658: +2, lemmas that hold the preprocess step (`keyColon_of_colonKey` and `colonKey_of_content` take it; not read off the census).  -- item 656: +1, `flowKeyOn_open` holds the preprocess step.  -- item 647: +6, lemmas of the `[206]` premise that hold the preprocess step; which six was not read off the census.  -- item 649: +2, `preprocess_saved_key_line_post` and `preprocess_saved_key_line` take it as a premise (`flowKey_fold_step` names it in its conclusion only); item 648: +2, among the flow-key stack lemmas of `StreamBridge.lean`; which two was not read off the census;   -- item 642: +5 net, as in the holders above;  -- item 638: +1 each, in the whole-step walk of `ForbiddenFree.lean`; which declaration was not read off the census;  -- item 635: +1 each, `keyScalar_of_dispatch` holds the content dispatch, `keyContentOn_of_props` the preprocess;  -- item 631: +2, `keyContentOn_of_entry`, `keyContent_of_compact`;  -- item 629: +2, `lineStart_of_indicator`, `lineStart_of_content`;  -- item 625: +6 (304 → 310 on the tree with the sequence-guard lemmas), `levelsOf_keep_keyColon`, `keyColon_of_keyFramesOn`, `keyColon_of_keyStay0`, `keyContentOn_of_landing`, `keyStay_of_finished`, `keyStay_of_frames0`;  -- item 622: 300 → 302, `keyContent_of_park`, `keyContent_of_frames0`;  -- item 619: 296 → 300, `levelsOf_open_keyColon`, `keyColon_of_keyFrames0`, `keyContent_of_landing`, `keyContent_of_frames0`;  -- item 618: 293 → 296, `colonStay_of_landing`, `colonStay_of_finished`, `colonStay_of_frames0`;  -- item 614: 289 → 293, `levelsOf_preprocess_suffix`, `stay_of_landing`, `resumeStay_of_finished`, `resumeStay_of_frames0`;  -- item 612: 287 → 289, `marker_of_park`, `marker_of_frames0`

/-- **The one worked precedent is outside the work.**  It is not in item 238's
    transitive set and not on either repair thread, so β.5 neither pays for it
    nor inherits it. -/
def expectedOne : String := "inT=false onThread=false onProdThread=false"

/-- **What §1's derivation spends and what it does not.**  `startOfLine`
    records whether the `noSep` branch rides on the ε `s-separate-in-line`
    ([66]; col-0 only since the B3 threading, hence `false`);
    `drop=false` is the non-circularity check — a proof that the escape is
    redundant may not route through the escape. -/
-- 2026-10-24 (B3 [66] col-0 threading): startOfLine true → false — the derivation no longer spends the
-- ε `s-separate-in-line` (now col-0 only); its separators are the scanner's own white runs.
-- 2026-11-07 (item 447): `stepHolders` 2018 → 2030, `dispHolders` 385 → 390, `fns` 74 → 75 — `Proofs/Scanner/FlowSync.lean`
-- 2026-11-07 (item 449): `stepHolders` 2030 → 2060, `dispHolders` 390 → 395 — `Proofs/Scanner/DocStartLiveInv.lean` (S3 (β2b)): the `LiveInv` step lemmas read the dispatchers and `scanNextToken`.
-- 2026-11-08 (item 450): `stepHolders` 2060 → 2083, `dispHolders` 395 → 399 — `Proofs/Scanner/TagShape.lean` (S3 (a)): the `TagExt` step lemmas read the dispatchers and `scanNextToken`.
-- 2026-11-08 (item 451): `stepHolders` 2083 → 2084 — `ScannerShape.scanFiltered_noComment` (the `.comment` residue) reads the scan entry.
--   (S3 (β2a)): `FlowSync_scanNextToken` / `_scanLoopFull` / `scanNextToken_indents_of_inFlow` and their per-dispatcher arms
def expectedWeak : String := "startOfLine=false drop=false"

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let pre := usesAll env
  let (authored, usesVal) := pre
  -- §2a the alphabet
  let mut prodTyped : Std.HashSet Name := {}
  let mut prodSurf : Std.HashSet Name := {}
  let mut prodSpec : Std.HashSet Name := {}
  for n in authored do
    if ← isProd n then
      prodTyped := prodTyped.insert n
      if (`L4YAML.Surface).isPrefixOf (modOf env n) then prodSurf := prodSurf.insert n
      if (getYamlSpecRefs env n).any (fun r => r.rule.isSome) then prodSpec := prodSpec.insert n
  let gotA := s!"prodTyped={prodTyped.size} prodSurf={prodSurf.size} prodSpec={prodSpec.size}"
  unless gotA == expectedAlphabet do
    throwError "the grammar alphabet moved:\n  got      {gotA}\n  expected {expectedAlphabet}"
  -- §2b the ladder, at each population
  let mut ladder : Array String := #[]
  let mut perFn : Array String := #[]
  let mut steps := ""
  let mut chainSurf : Array Name := #[]
  let mut chainSpec : Array Name := #[]
  for (tag, prods) in [("TYPED", prodTyped), ("SURF", prodSurf), ("SPEC", prodSpec)] do
    let mut stepHolders : Nat := 0
    let mut dispHolders : Nat := 0
    let mut dispTwoCorr : Nat := 0
    let mut edgeN : Nat := 0
    let mut chainN : Array Name := #[]
    let mut fnsAll : Std.HashSet Name := {}
    let mut fnsEdge : Std.HashSet Name := {}
    let mut fnsChain : Std.HashSet Name := {}
    let mut declByFn : Std.HashMap Name Nat := {}
    let mut chainByFn : Std.HashMap Name (Array Name) := {}
    for n in authored do
      let r ← readDecl prods n
      if r.fns.isEmpty then continue
      stepHolders := stepHolders + 1
      for f in r.fns do
        fnsAll := fnsAll.insert f
        declByFn := declByFn.insert f (declByFn.getD f 0 + 1)
      if r.fns.any (fun f => "scanNextToken_dispatch".isPrefixOf f.getString!) then
        dispHolders := dispHolders + 1
        if r.twoCorr then dispTwoCorr := dispTwoCorr + 1
      for f in r.edgeFns do fnsEdge := fnsEdge.insert f
      for f in r.chainFns do
        fnsChain := fnsChain.insert f
        chainByFn := chainByFn.insert f ((chainByFn.getD f #[]).push n)
      if !r.edgeFns.isEmpty then edgeN := edgeN + 1
      if !r.chainFns.isEmpty then chainN := chainN.push n
    let ixN := (fnsAll.toArray.filter (`L4YAML.Scanner.Indexed).isPrefixOf).size
    steps := s!"stepHolders={stepHolders} dispHolders={dispHolders} \
dispTwoCorr={dispTwoCorr} fns={fnsAll.size} fnsIx={ixN}"
    ladder := ladder.push s!"{tag} edge={edgeN} chain={chainN.size} \
fnEdge={fnsEdge.size} fnChain={fnsChain.size}"
    if tag == "SURF" then
      chainSurf := sorted chainN
      for f in sorted fnsChain.toArray do
        perFn := perFn.push s!"{f.getString!} decls={declByFn.getD f 0} \
chain={(chainByFn.getD f #[]).size}"
    if tag == "SPEC" then chainSpec := sorted chainN
  unless steps == expectedSteps do
    throwError "the step population moved:\n  got      {steps}\n  expected {expectedSteps}"
  unless ladder.toList == expectedLadder do
    throwError "the ladder moved:\n  got      {ladder.toList}\n  expected {expectedLadder}"
  unless chainSurf.toList == expectedChainSurf do
    throwError "the Surface chain-carriers moved: {chainSurf.toList}"
  unless chainSpec.toList == expectedChainSpec do
    throwError "the spec chain-carrier moved: {chainSpec.toList}"
  unless perFn.toList == expectedPerFn do
    throwError "the per-function reading moved:\n  got      {perFn.toList}\n  \
expected {expectedPerFn}"
  -- §4 where the one precedent sits
  let c ← census (some pre)
  let rev := revEdges authored usesVal
  let one := `L4YAML.Proofs.StreamAccum.indentedValue_reads_at_any_indent
  let gotO := s!"inT={c.trans.contains one} onThread={(thread rev supplier).contains one} \
onProdThread={(thread rev producer).contains one}"
  unless gotO == expectedOne do
    throwError "the precedent moved:\n  got      {gotO}\n  expected {expectedOne}"
  -- §5 what §1's derivation spends
  let usedBy (n : Name) : Array Name :=
    match env.find? n with
    | none => #[]
    | some ci => ((ci.value? (allowOpaque := true)).getD (mkConst n)).getUsedConstants
  let deps := usedBy ``connected_drop ++ usedBy ``connected_drop_nd
    ++ usedBy ``sslcomments_to_prefix ++ usedBy ``ssb_to_slcomment
  let gotW := s!"startOfLine={deps.contains ``SSeparateInLine.startOfLine} \
drop={deps.contains ``SLYamlStream.scannerDrop}"
  unless gotW == expectedWeak do
    throwError "the derivation's dependencies moved:\n  got      {gotW}\n  \
expected {expectedWeak}"
  logInfo m!"DispatchPrice {gotA} {steps} {ladder.toList} {gotO} {gotW}"

end Tests.Guards.DispatchPrice
