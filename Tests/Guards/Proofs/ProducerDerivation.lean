/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.RepairChoice

/-!
# Where the thread stops on the producer's side (DOCS item 241)

Item 240 measured the repair lattice and found the `field` repair breaking
exactly one definition: `block_dispatch_deferred`, the producer that builds
the park `PendingNodeF.pendingFlow`.  That producer is not like the park's
consumers.  It holds `ScannerSurfCorr s' sp_scan'`, a correspondence at the
park's own scan position, so it is the first place in the chain where the datum
the repair needs — `SLYamlStream sp_start sp_scan'` — might be DERIVED instead
of threaded.  (Item 240's mandate has that producer holding a dispatch equation
as well.  It does not: its five hypotheses are the stream to `sp_X`, the arm
disjunction, the correspondence, `h_nodir` and `h_nic0`.  The dispatch
equations belong to the four consumers in §3's first ring.)  **A flip that adds the premise there measures a propagation a
derivation would make zero**, so the derivation is asked about first and the
flip is read afterwards.

## The answer: the datum is a SEED fact, and the park is where the seed is spent

`ScannerSurfCorr` is a correspondence at a POINT — the remaining characters,
the column, the input end, a prefix witness, the signs of the indent stack.
The datum is a statement about a PATH.  §1 proves that the producer's own
premise set does not entail it, in the post-β.5 model item 239 built, and §2
measures what the library derives from a correspondence anywhere:

| reading | what it asks | count |
|---|---|---|
| `free` | a corr HYPOTHESIS, and the CONCLUSION a stream ending there | **0** |
| `pairConcl` | the CONCLUSION puts both at one position | **1** |
| `held` | two HYPOTHESES, a stream ending where a corr stands | **3** |
| `pairAny` | the two meet anywhere in the statement | **8** |

The one conclusion is `initial_stream_and_prefix`, and it is the SEED: input at
offset 0, the stream a `single` over `[202]`'s byte order mark.  The three
premise-holders are seed arms too — `accum_block_on_noPending`,
`accum_content_on_noPending` and `structural_dispatch_to_pending`, whose own
comments call a block-context `noPending` "the stream's seed".  **Nothing in
the library carries a stream to a scanner position except where nothing has
been scanned yet.**  The base case of the induction β.5 needs is the only case
the library has, and `pendingFlow` exists exactly where that case has been
left behind.

## What that makes of the lattice

`scripts/flips/item240_supplier_producer.json` (via `scripts-flip`) threads the `field` repair one level:
the park keeps its new field, `close_with_ssl` still reads it, and the producer
gains the premise and spends it.  It reports `producer=4` — the producer's own
consumers, and item 240's `field=1` is the first wave of the same repair
rather than its price.  §3 walks the rest: the producer's thread is ~~18~~ 20
long (DOCS item 287: the two `:` consumers apply the inline wrapper themselves),
**none of the ~~18~~ 20 holds the datum**, and it ends at `L4YAML.Surface.parse_strict`
exactly as the supplier's does.

**So `field=1` is not a cheap repair, it is a short first wave.**  Item 240's
answer to item 239 — nineteen statements under `weak` and zero under the other
two — is exact for the question it was asked, which was how many change
*because `close_with_ssl`'s statement changes*; under `field` that lemma's
statement does not change, and the zero is literal.  It is not a claim that the
`field` repair changes no statements.  It changes `block_dispatch_deferred`'s,
and then its thread's, and §3 measures how far.

## The asymmetry the two threads do not share

The supplier's nineteen are all inside item 238's transitive set: `thread \ T`
is empty, so the weak repair redistributes β.5's bill without extending it.
The producer's are not.  §4 measures `prodThread \ T` and finds declarations
that never ride `SLYamlStream.scannerDrop` at all — they build the park or
stand above something that does, but the arm is not in their proof.  **The
`field` repair reaches declarations β.5's bill never named**, which is a cost
the lattice's first-wave counts cannot show.
-/

open Lean Lean.Meta Lean.Elab
open L4YAML.Surface
open L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open Tests.Guards.DropFalsity (StreamND nd_suffix nd_refl)
open Tests.Guards.DropDependents (usesAll census isAuthored inScope sorted)
open Tests.Guards.RepairChoice (revEdges thread rings producer supplier)

namespace Tests.Guards.ProducerDerivation

/-! ## §1 The producer cannot derive the datum from what it holds -/

/-- The scanner at the seed of an input, with the directive flag down — the
    one field `block_dispatch_deferred`'s `h_nodir` constrains. -/
def scSeed (input : String) : ScannerState :=
  { ScannerState.mk' input with allowDirectives := false }

/-- …and its correspondence, which is `initial_corr` re-fielded: the update
    touches no field `ScannerSurfCorr` reads. -/
lemma corrSeed (input : String) :
    ScannerSurfCorr (scSeed input) ⟨input.toList, 0⟩ :=
  let h := initial_corr input input.toList (chars_from_zero_toList input)
  ⟨h.chars_from, h.col_eq, h.end_eq, h.input_prefix, h.indent_cols_nonneg, h.line_col⟩

/-- **The producer's premise set does not entail the datum.**

    Every hypothesis `block_dispatch_deferred` holds is listed here — the
    stream to `sp_X`, the arm disjunction, the correspondence, the directive
    flag and the column-zero flag — and the conclusion is the connection the
    `field` repair asks that producer to supply.  The witness is a scanner
    sitting at the start of the input `"b"` while the stream reaches only the
    empty position, which every premise permits because **nothing in the list
    relates `sp_X` to `sp_scan'`**.

    Stated in `StreamND`, item 239's post-β.5 model: the real `SLYamlStream`
    admits `scannerDrop` and therefore proves nothing about positions, which
    is the defect β.5 removes.  A refutation in the model is a statement about
    the repaired library, which is the one being priced. -/
lemma producer_premises_give_no_stream :
    ¬ (∀ (s' : ScannerState) (sp_start sp_X sp_scan' : SurfPos),
        StreamND sp_start sp_X →
        ((s'.simpleKeyAllowed = true ∧ s'.simpleKey.possible = false)
          ∨ 0 < sp_scan'.col) →
        ScannerSurfCorr s' sp_scan' →
        s'.allowDirectives = false →
        (sp_scan'.col = 0 → s'.needIndentCheck = true) →
        StreamND sp_start sp_scan') := by
  intro h
  have hb := h (scSeed "b") ⟨[], 0⟩ ⟨[], 0⟩ ⟨"b".toList, 0⟩
    (nd_refl _) (Or.inl ⟨rfl, rfl⟩) (corrSeed "b") rfl (fun _ => rfl)
  have hlen := (nd_suffix hb).length_le
  simp at hlen

/-- **And where it IS derivable, it is derivable for free.**  At the seed the
    two positions coincide, so the datum is reflexivity.  This is the whole of
    what §2's census finds in the library: one conclusion and three premise
    sets, all of them at a scanner that has consumed nothing. -/
lemma seed_gives_the_datum (input : String) :
    ScannerSurfCorr (scSeed input) ⟨input.toList, 0⟩ ∧
      StreamND ⟨input.toList, 0⟩ ⟨input.toList, 0⟩ :=
  ⟨corrSeed input, nd_refl _⟩

/-! ## §2 What the library derives from a correspondence -/

/-- Every `SLYamlStream a b` and every `ScannerSurfCorr s p` inside `e`, as
    the two position arrays.  Memoized for the same reason item 240's park
    walk is: a proof-carrying type is a DAG and a walk that forgets is
    exponential on it. -/
partial def positionsAux (e : Expr) :
    StateM (Std.HashSet Expr × Array Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a, b) => (s.insert e, a, b)
  if e.isAppOfArity ``SLYamlStream 2 then
    modify fun (s, a, b) => (s, a.push e.appArg!, b)
  -- Item 647: `DocStream F s e` is `F e → SLYamlStream s e`, read as the stream it guards.
  if e.isAppOfArity ``L4YAML.Proofs.StreamAccum.DocStream 3 then
    modify fun (s, a, b) => (s, a.push e.appArg!, b)
  if e.isAppOfArity ``ScannerSurfCorr 2 then
    modify fun (s, a, b) => (s, a, b.push e.appArg!)
  let _ ← e.foldlM (fun (_ : Unit) s => positionsAux s) ()

/-- `(stream ends, corr positions)`. -/
def positions (e : Expr) : Array Expr × Array Expr :=
  let (_, a, b) := ((positionsAux e).run ({}, #[], #[])).2
  (a, b)

/-- The four readings of one declaration.

    They are kept apart because they answer four different questions, and
    merging them would report a rate over the wrong population.  `free` is the
    DERIVATION shape — a correspondence in, a stream at that position out —
    and it is the only one whose emptiness prices anything.  `held` is the
    shape that lets a consumer pay a threaded premise out of what it already
    has.  `pairAny` is the upper bracket: the two named at one position
    anywhere in the statement, nested implications included, where they may
    never be available at the same time.

    **`pairConcl` and `pairAny` compare positions that may be bound**, so two
    variables at the same de Bruijn index under different binders read as one
    and the two counts can over-report.  That is why they are brackets and why
    `free` and `held` — which compare only the telescope's own free variables,
    each globally distinct — carry the findings. -/
structure Readings where
  free : Bool
  pairConcl : Bool
  held : Bool
  pairAny : Bool
  corrHyp : Bool
  streamConcl : Bool
deriving Inhabited

def readDecl (n : Name) : MetaM Readings := do
  let some ci := (← getEnv).find? n | return ⟨false, false, false, false, false, false⟩
  forallTelescope ci.type fun xs concl => do
    let (so, co) := positions concl
    let mut corrHyps : Array Expr := #[]
    let mut streamHyps : Array Expr := #[]
    let mut sAll := so
    let mut cAll := co
    for x in xs do
      let t ← inferType x
      if t.isAppOfArity ``ScannerSurfCorr 2 then corrHyps := corrHyps.push t.appArg!
      if t.isAppOfArity ``SLYamlStream 2 then streamHyps := streamHyps.push t.appArg!
      let (s1, c1) := positions t
      sAll := sAll ++ s1
      cAll := cAll ++ c1
    let meet (a b : Array Expr) : Bool := a.any fun p => b.any fun q => p == q
    return ⟨meet corrHyps so, meet co so, meet corrHyps streamHyps, meet cAll sAll,
            !corrHyps.isEmpty, !so.isEmpty⟩

/-! ## §3 The pins -/

/-- **Nothing derives a stream from a correspondence.**  435 statements hold a
    correspondence and 89 conclude a stream; 39 do both, and none of the 39
    concludes a stream ending where its own correspondence stands.

    The first count moved by one at item 271 and by one again at item 272.
    `underRunEnd_col_le_currentIndent` takes the landing's
    `ScannerSurfCorr s_prep sp_prep` to carry the surface column onto the
    scanner state and concludes an inequality; `underRunEnd_landing_on_stack`
    hands that same correspondence on and concludes a membership on the
    landing's indent stack.  Neither concludes a stream, so both join the count
    and none of the other six readings moves.

    Item 293 moves it by one more, for the same kind of reason:
    `live_of_dispatch` takes the content park's correspondence to read a block
    scalar's line stop, and concludes a possibility — the one new declaration
    holding a correspondence.

    The `[162]` header split (2026-10-23) moves it by two: `parseBlockHeaderLoop_prod_indent`
    and `_prod_chomp` each take a correspondence and conclude one, like `_prod` already did.

    444 → 460 on 2026-10-23: `Proofs.Production.Acceptance.Quoted`, whose sixteen
    acceptance lemmas take a correspondence and conclude a scanner landing.

    460 → 481 on 2026-10-23: the same module's multi-line layer — fold, blank-line,
    landing and break-step lemmas, each taking a correspondence. 
    481 → 489 on 2026-10-23: `Acceptance/Plain.lean`, the one-line plain-scalar converse
    (eight `ScannerSurfCorr`-hypothesis lemmas, Stream E).

    489 → 496 on 2026-10-23: `Acceptance/Plain.lean` multi-line layer — blank-line loop,
    block fold, fold step, continuation loop, `scanPlainScalar_accepts_multi` and two
    document-marker bridges, each taking a correspondence (Stream E).

    496 → 505 on 2026-10-23: `Acceptance/Plain.lean` break-terminated stop and flow fold —
    `peekAt_of_corr`, the two fold refusals, the marker bridge, `break_peek_term`, the block and
    flow break stops, `collectPlainScalarLoop_flowFold_step`, `terminates_at_marker` (Stream E).

    505 → 512 on 2026-10-23: `Acceptance/Properties.lean` — the anchor/alias name loop and
    `scanAnchorOrAlias_accepts`, the tag loops, `scanTag_accepts` and the two tag-handle
    bridges, each taking a correspondence (Stream E).

    512 → 519 on 2026-10-23: `Acceptance/FlowIndicators.lean` — the four bracket converses,
    `scanFlowEntry_accepts` and the two shared landing bridges, each taking a correspondence
    (Stream E).

    519 → 523 on 2026-10-23: `Acceptance/BlockIndicators.lean`, the `-`/`?`/`:` converses
    and `emit_corr` (Stream E).

    527 → 545 on 2026-10-23: `Acceptance/BlockScalar.lean` — the indent/line/comment loop
    converses, the header indicator and tail readers, `blockScalarTabStop_false_of_stop`,
    the auto-detect loop and `scanBlockScalar_accepts`, each taking a correspondence
    (Stream E). -/
-- 2026-10-26 (item 367, `[82]`): `directiveStop_of_validated` (StructureProduction) reads two `ScannerSurfCorr` hypotheses: `corrHyp` 583 → 584; the stream-conclusion counts are unchanged.
-- 2026-10-29 (item 396): flowOpen_floor_at_prep deleted — one ScannerSurfCorr hypothesis fewer (corrHyp 587 → 586).
-- 2026-11-11 (item 484, ContentArm): corrHyp 612 → 614 (`contentArm_of_dispatch`, `accum_step_content_core` both
-- take a `ScannerSurfCorr` hypothesis), streamConcl 87 → 88 / both 40 → 41 (the renamed body concludes the stream).
-- 2026-11-17 (item 522): `accum_step_key_pairK` holds `ScannerSurfCorr` and concludes `SLYamlStream` (corrHyp / streamConcl /
-- both +1; the producer's thread prodThread 23 → 24, withCorr 18 → 19; against T prodInT 14 → 15, union 27 → 28).
-- 2026-12-04 (§5.6 [39] `%` escapes): corrHyp 642 → 646 — the four `_run` lemmas of StructureProduction
-- (`collectTagSuffixLoop_run`, `collectVerbatimTagLoop_run`, `collectTagHandleLoop_run`, `collectTagPrefixLoop_run`)
-- read a `ScannerSurfCorr` hypothesis; the stream-conclusion counts are unchanged.
def expectedCensus : String :=
-- item 666: corrHyp 755 → 760 — `docFree_of_landing`, `docFree_read`, `free_of_landing`, `docFree_back`
-- (new) and `flow_route_park` (restated) each take a `ScannerSurfCorr`; the stream-conclusion counts are unchanged.
-- item 648: corrHyp 742 → 744 — `corr_suffix_of_offset_le` and `scanNextToken_input` each take a
-- `ScannerSurfCorr`; the stream-conclusion counts are unchanged.
-- item 635: corrHyp 704 → 705 — `keyScalar_of_dispatch` takes the dispatch state's `ScannerSurfCorr`;
-- the stream-conclusion counts are unchanged.
-- item 622: corrHyp 679 → 680 — `keyContent_of_park` takes the park's `ScannerSurfCorr`; the
-- stream-conclusion counts are unchanged.
-- item 625: corrHyp 680 → 682 — `keyContentOn_of_landing` and `keyStay_of_finished` each take a
-- `ScannerSurfCorr`; no producer row moves.
-- item 619: corrHyp 678 → 679 — `keyContent_of_landing` takes the cursor's `ScannerSurfCorr`; the
-- stream-conclusion counts are unchanged.
-- item 618: corrHyp 676 → 678 — `colonStay_of_landing` and `colonStay_of_finished` take the cursor's
-- `ScannerSurfCorr`; the stream-conclusion counts are unchanged.
-- 2026-10-23 ([147] glued value): corrHyp 545 → 546 — `flowGluedCollectionValue_false_of_corr_colon_blank` reads
-- the `": "` surface through a `ScannerSurfCorr` hypothesis; the thread, held and pair rows are unchanged.
-- 2026-10-24 (B3 [66] col-0 threading): corrHyp 546 → 583, streamConcl 90 → 91, both 40 → 41 — the
-- gate/JSON-key/reservation lemmas read the surface through `ScannerSurfCorr`; `close_with_sslFrom` concludes a stream.
  -- Item 371: streamConcl 91 → 88 — three value-line conclusions now end in the
  -- one-level `ResumeFrames`, not head-`SLYamlStream` (the restated pack).
    -- 2026-10-29 (item 389): corrHyp 584 → 587 — `pushedBirth_not_mapTop`, `noPushBirth_indents`,
  -- `contentLanding_indents_eq` read the cursor through a `ScannerSurfCorr` hypothesis.
  -- 2026-11-08 (item 459, S3 slice (1)): corrHyp 587 → 595 — the eight `TraceOf/LeafBridge.lean` lemmas
  -- (`collectAnchorNameLoop_chars`, `scanAnchorOrAlias_trace`, `step_corr`, the three `*_span` loop lemmas,
  -- `corr_emit_ska`, `scanTag_trace`) read the lexeme through a `ScannerSurfCorr` hypothesis; nothing else moved.
  -- 2026-11-08 (item 459, review): corrHyp 595 → 598 — the twins' consumers `ScannerShape.dispatchContent_{anchor,alias,tag}_trace`.
  -- corrHyp 598 → 606 on 2026-11-08: S3 slice (2), `TraceOf/DocBridge` (the three marker/directive
  -- twins and their helpers read the lexeme through a `ScannerSurfCorr` hypothesis) and the three
  -- `ScannerShape.dispatchStructural_*_trace` consumers.
  -- 2026-11-08 (item 464, S3 slice (3) first PR): corrHyp 606 → 620 — the seven `TraceOf/FlowBridge` lemmas
  -- and their seven `ScannerShape` consumers each take a `ScannerSurfCorr` hypothesis.
  -- 2026-11-08 (item 464, review): corrHyp 620 → 622 — the two key-context twins `scanDoubleQuoted_key_trace` / `scanSingleQuoted_key_trace`.
-- 2026-11-12 (item 486, S3 slice (4) PR 1): corrHyp 614 → 617 — `TraceOf/ContentBridge`'s three twins
-- (`accum_step_content_trace_in` / `_in_props` / `_out`) take `ScannerSurfCorr s_ad sp_prep` as a hypothesis.
-- 2026-11-12 (item 487, the K caller): corrHyp 617 → 620 — `contentLead_of_interior`, `content_prop_tail_kept`,
-- `accum_step_content_traceK` each read the surface through a `ScannerSurfCorr` hypothesis; other rows unchanged.
-- 2026-11-13 (item 489, the landing agreement): corrHyp 620 → 621, streamConcl 88 → 89, both 41 → 42 —
-- `accum_step_content_pairB` (ContentBridge §9) holds the wrapper's `h_corr` and re-packs its `SLYamlStream` conclusion.
-- 2026-11-14 (item 490, the ∀-floor fold): corrHyp 621 → 622, streamConcl 89 → 90, both 42 → 43 —
-- `accum_step_content_pairK` (ContentBridge §11) holds the wrapper's `h_corr` and re-packs its `SLYamlStream` conclusion.
-- 2026-11-15 (item 520): corrHyp 622 → 623, streamConcl 90 → 91, both 43 → 44 — `accum_step_flow_pairK`
-- (ContentBridge) takes `ScannerSurfCorr sc` and concludes `SLYamlStream`, as `accum_step_content_pairK` does.
-- 2026-11-18 (item 526, α): corrHyp 624 → 627 — `TSLYamlStream.docStart` / `docEnd` / `directive` (DocBridge §α)
-- read the surface through a `ScannerSurfCorr` hypothesis; they conclude the T stream prefix, not `SLYamlStream`.
-- 2026-11-18 (item 527, β PR 1): corrHyp 627 → 630 — `TPendingNode.directive_step` / `docStart_step` / `docEnd_step`
-- (StreamBridge) read the surface through a `ScannerSurfCorr` hypothesis and conclude the T pair, not `SLYamlStream`.
-- 2026-11-24 (item 534, β PR 6): corrHyp 638 → 643 — the fold step `content_sep_of_preprocess` / `content_step_park` and `content_step_at` / `content_step_block` / `content_step_mapValue`
-- (StreamBridge) hold the content step's `hcorr` / `hcorr'`; none concludes a stream or a pair on the S side.
-- 2026-11-23 (item 532, β PR 5): corrHyp 637 → 638 — `content_leaf_at` (ContentBridge) reads the surface through `hcorr`:
-- the value's leaf at the park's indentation, spent by `TPendingNode.content_step_props`.
-- 2026-11-22 (item 531, β PR 4): corrHyp 633 → 637 — `TPendingNode.content_step_routed` / `_docStart` / `_docEnd` / `_props`
-- (StreamBridge) hold `hcorr` / `hcorr'`, the twins of `accum_content_pending`'s `---` / `...` / property-run arms; unreached until the fold.
-- 2026-11-19 (item 529, β PR 3): corrHyp 632 → 633 — `TPendingNode.content_step_noPending` (StreamBridge) holds `hcorr` / `hcorr'`,
-- the twin of `content_dispatch_routed`'s line-start sites; unreached until the depth-0 fold.
-- 2026-11-19 (item 528, β PR 2): corrHyp 630 → 632 — the structural steps split by source park (StreamBridge: five lemmas
-- hold `ScannerSurfCorr`, were three); they conclude the T pair, not `SLYamlStream`.
-- 2026-11-24 (item 535): corrHyp 643 → 635 — the eight dispatcher-arm corollaries of `ScannerShape` (`dispatchStructural_*_trace` ×3,
-- `dispatchFlowIndicators_*_trace` ×5) are deleted: each held `ScannerSurfCorr`, no constant and no `example` referenced them.
-- 2026-11-25 (item 538, β PR 7): corrHyp 635 → 636 — `TPendingNode.question_step` (StreamBridge) holds `hcorr`: the `?` step,
-- the twin of `question_open_map`; unreached until the depth-0 fold.
-- 2026-11-28 (item 546, Row 19): corrHyp 639 → 641 — `TPendingNode.directive_step_docEnd` and `directive_step_park` (StreamBridge) hold `hcorr`: the `%` step
-- behind a `...`, the twin of `PendingNodeF.dirRoute`'s `pendingDocEnd` arm; unreached until the depth-0 fold.
-- 2026-12-02 (item 551): corrHyp 641 → 642 — `HeldTrace.prop_step` (ContentBridge §10b) holds the pre-state's `h_corr`: it pins
-- the held run's end (`ContentLead.props.h_end`) to the cursor; it concludes the held trace, not a stream.
-- 2026-12-04 (item 561): streamConcl 92 → 93, pairConcl 1 → 2, pairAny 8 → 9 — `seed_accum` concludes the stream and the cursor tie at the seed, as `initial_stream_and_prefix`.
-- 2026-12-06 (item 568): corrHyp 646 → 647 — `docEnd_landing` (StreamBridge) holds the marker state's `h_corr` and concludes the landing, not a stream.
-- 2026-12-07 (item 585): corrHyp 659 → 662 — `content_end_gate`, `flow_dispatch_gate`, `TPendingNode.close_landing` (StreamBridge) hold a cursor tie.
-- 2026-12-07 (item 586): corrHyp 662 → 664 — `docEnd_landing_content` and `content_step_floor` (StreamBridge) hold a cursor tie.
-- 2026-12-09 (item 594): corrHyp 664 → 665 — `content_of_park` (StreamBridge) holds a cursor tie.
-- 2026-12-10 (item 612): corrHyp 673 → 674 — `marker_of_park` (StreamBridge) holds a cursor tie and concludes `TDepth0`, not a stream.
-- 2026-12-10 (item 609): corrHyp 671 → 673 — `open_of_landing` and `nestedOpen_of_park` (StreamBridge) hold a cursor tie and conclude `TFrames0`, not a stream.
-- 2026-12-10 (item 614): corrHyp 674 → 676 — `stay_of_landing` and `resumeStay_of_finished` (StreamBridge) hold a cursor tie and conclude `TFrames0`, not a stream.
-- 2026-12-13 (item 630): corrHyp 682 → 690 — the block-scalar walk of `ForbiddenFree.lean` (`SInline.of_advance`, four `…_inline` loops and steps,
-- `collectBlockScalarLoop_forbiddenFree`, `scanBlockScalar_forbiddenFree`, `collectCommentTextLoop_inline`) holds a cursor tie and concludes a `[206]`-free span, not a stream.
-- 2026-12-13 (item 632): corrHyp 692 → 704 — the preprocess and directive walks of `ForbiddenFree.lean` (`skipToContentComment_inline`, `skipToEndOfLineLoop_inline`,
-- the five directive loops' and two directive bodies' `…_inline`, `skipToContentLoop_forbiddenFree`, `skipToContent_forbiddenFree`, `scanDirective_forbiddenFree`) hold a cursor tie and conclude a `[206]`-free span, not a stream.
-- 2026-12-13 (item 638): corrHyp 704 → 731 — the whole-step walk of `ForbiddenFree.lean` (the leaf `…_inline` lemmas, the four `dispatch…_forbiddenFree`,
-- `scanNextToken_preprocess_forbiddenFree`, `scanNextToken_forbiddenFree`) holds a cursor tie and concludes a `[206]`-free span, not a stream.
-- 2026-12-13 (item 639): corrHyp 732 → 733 — `flowKeyOpen_of_entry` (StreamBridge) holds the preprocess cursor tie and concludes `FlowInvR`, not a stream.
-- 2026-12-13 (item 641): corrHyp 733 → 734 — one more declaration holds a correspondence hypothesis beside item 639's; which was not read off.
-- 2026-12-13 (item 642): corrHyp 734 unmoved; union 37 → 40 — the three callers of `flowKeyOpen_of_entry` off the frames.
-- 2026-12-13 (item 645): corrHyp 734 → 736 — `scanNextToken_scanBase` and `scanLoop_scanBase` (`ForbiddenFree.lean`) hold a cursor tie and conclude a document base, not a stream.
-- 2026-12-13 (item 644, over item 646): corrHyp 738 → 742 — four more declarations hold a correspondence hypothesis and conclude no stream; read off the diff in item 648: five new holders, `not_breakBetween_of_line` and `advance_crlf_corr` among them, less the deleted `skip_byte_corr`.
-- 2026-12-13 (item 646): corrHyp 736 → 738 — `ScanBase.extend` and `BaseFree.back` (`ForbiddenFree.lean`) hold a cursor tie and conclude a document base and the `[206]` premise, not a stream.
  -- Count the cursor correspondences used by the explicit-key and explicit-value lookahead proofs.
  "corrHyp=830 streamConcl=94 both=45 free=0 pairConcl=2 held=3 pairAny=9"  -- item 1058: +1, `CloseKeySide.line_of_whites` (moved from the test tree); item 1017: +2, `line_of_whites`, `tabLoop_of_whites` (ContentTransports; a cursor tie each, a line and a tab scan concluded, not a stream); item 947: +1, `not_underRun_of_right` (reads the two correspondences of an under-run; concludes `False`, not a stream); item 931: +1, `noClose_of_aliasOnProp` (reads the cursor off the correspondence; concludes no `[79]`, not a stream); item 919: +1, `at_of_corr` (reads the cursor off the correspondence; no stream in its conclusion); item 896: +1, `colon_step_stream` (its stream is under an `∃`); item 890: +2, `gnot_white_of_skipWhitespace`, `gnot_uri_of_collectTagPrefixLoop`; item 879: +1, `explicit_colon_step` (its stream is under an `∃`); item 864: +2, `armed_of_step`, `underRun_crossed`; item 853: +1, `peekAt_eq_of_corr_pair`; item 857: +1, `underRun_col`; item 823: +7, `dispatchFlow_input`, `colonLine_of_scanValue`, `props_open_keyAt`, `keyLive_of_dispatch`, `keyLive_open`, `keyLive_held`, `dispatchFlow_kp_faces`; item 810: +1, `propOpen_of_stayProp`; item 800: +4, `collectBlockScalarLoop_stop`, `scanBlockScalarBody_stop`, `scanBlockScalar_stop`, `dispatchContent_blockScalar_stop`; item 797: +1, `col_pos_of_corr`; item 765: +2, `col_le_of_corr`, `colonKey_of_seqColumn`; item 761: +3, `colonKey_of_savedBody`, `colonKey_of_valueLine`, `colonKey_of_saved`; item 759: +2, `line_le_of_corr`, `colonKey_of_multiline`; item 743: +2, `colon_of_landing`, `colonOpen_of_park`; item 729: +1, `seqAtOpen_of_park`; item 723: +2, `props_step_props`, `underRun_landing`;  -- item 702: corrHyp +1, `landing_ska_col0` reads the landing's cursor; item 701: corrHyp +3, `LaterColonOk.of_peek`, `laterColonOk_of_scanValue` and `ContentStep.laterColonOk` read the cursor at the entry; item 692: corrHyp +1, `noTabAt_of_scanKey` reads the cursor behind the `?`; item 685: corrHyp +2, `runTab_of_tab` and `line_lt_of_crossed` take two cursors.

/-- The one conclusion that pairs them, and it is the stream's origin. -/
def expectedSeedConcl : List Name :=
  [`L4YAML.Proofs.StreamAccum.initial_stream_and_prefix, `L4YAML.Proofs.StreamAccum.seed_accum]  -- item 561: `seed_accum` is the same seed, as its own lemma

/-- The three statements that hold the datum as premises — every one an arm
    where nothing is parked, which is the same finding as the seed. -/
def expectedHeld : List Name :=
  [`L4YAML.Proofs.StreamAccum.accum_block_on_noPending,
   `L4YAML.Proofs.StreamAccum.accum_content_on_noPending,
   `L4YAML.Proofs.StreamAccum.structural_dispatch_to_pending]

/-- **And none of the three is on either thread.**  The places that hold the
    datum and the places that need it are disjoint. -/
def expectedHeldOnThreads : String := "onProdThread=0 onThread=0"

/-- The producer's thread, and the discriminator over it: ~~thirteen of the
    eighteen~~ fifteen of the twenty carry a correspondence, and not one of
    them carries a stream to the position it names.  (DOCS item 287 added the
    two `:` consumers, which apply the inline wrapper and carry three
    correspondences each.) -/
-- 2026-11-11 (item 484, ContentArm): prodThread 20 → 21, rings 8 → 9, withCorr 15 → 16 — `accum_step_content_core`
-- (the renamed body) sits one ring below its `accum_step_content` wrapper and carries the same correspondences.
def expectedProdThread : String :=
-- 2026-12-03 (item 555): prodThread 24 → 27 — `flow_fold_step`, `scanLoop_trace_of_gap`, `scan_trace_of_gap` join it.
-- 2026-12-03 (item 555, on the base with item 563): +1 — `parseYaml_of_gap` (Converse) calls `scan_trace_of_gap`, which this item makes a dependent through `flow_fold_step`.
  "prodThread=37 rings=9 withCorr=19 covered=0"  -- item 790: +1; item 775: +1; item 656: +3, `flowKeyOn_open` calls `flowKeyOpen_of_frames0` and `flowKeyStay_of_frames0`, `flowKeyOn_fold_step` calls `flowKey_fold_step` and `flow_fold_step`, `FramesKeyGap.framesFlowGap` calls both  -- item 654: +1, `FramesFlowGap.framesGap` calls `flowOpen_of_frames0` and `flowFrames_fold_step`  -- item 569: +1 with the thread (`parse_iff_grammar_of_gap` calls `scan_trace_of_gap`); item 561: +1 with the thread (`SDepth0.step`); 2026-11-13 (item 489): +1 with the thread, `accum_step_content_pairB` holds `h_corr`; 2026-11-14 (item 490): +1, `accum_step_content_pairK` holds `h_corr`  -- item 652: +1, `flowOpen_of_frames0` calls `flow_open_step`

/-- The first ring — the four definitions `--end producer` breaks, which is
    the same four this walk reads.

    The escape's own docstring records ELEVEN application sites, and those are
    reached THROUGH the three wrappers items 184–185 interposed to partition
    them: `block_dispatch_deferred` itself is applied four times and the
    wrappers eight times between them.  So the four here is exact for the first
    wave and the eleven is the shape of the second, which is ring 2. -/
def expectedProdRing1 : List Name :=
  [`L4YAML.Proofs.StreamAccum.accum_content_pending,
   `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline,
   `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack,
   `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol]

/-- **The producer's thread leaves β.5's bill and the supplier's does not.**
    Item 240 measured `thread \ T = []`; this is the other side. -/
-- 2026-10-24 (B3 [66] col-0 threading): union 29 → 24 — the supplier's thread lost `eof_pending` and
-- `accum_structural_pending` (they close through `PendingNodeF.close_with_sslFrom` now, see RepairChoice); the
-- producer's own rows are unchanged.
-- 2026-11-11 (item 484): `accum_step_content_core` joins both the producer's thread and T (prodInT=11 prodOutsideT=9 union=23 unionOutsideT=9 → prodInT=12 prodOutsideT=9 union=24 unionOutsideT=9).
-- 2026-11-15 (item 520): union 26 → 27 — `accum_step_flow_pairK` joins the thread ∪ producers set inside T.
-- 2026-12-03 (item 558): union 32 → 33 — `flow_open_step` joins the thread ∪ producers set inside T; prodInT unmoved.
def expectedProdInT : String := "prodInT=28 prodOutsideT=9 union=52 unionOutsideT=9"  -- item 806: union +2 (`flowKeyOpen_of_props`, `flowKeyOn_of_propKey`); item 790: +1 each (`scanTraceGap_of_sides`); item 775: prodInT +1, union +2 (`flowKeyOnly_open`, `flowKeyOnly_fold_step`); item 656: +3, `flowKeyOn_open` calls `flowKeyOpen_of_frames0` and `flowKeyStay_of_frames0`, `flowKeyOn_fold_step` calls `flowKey_fold_step` and `flow_fold_step`, `FramesKeyGap.framesFlowGap` calls both  -- item 654: +1, `FramesFlowGap.framesGap` calls `flowOpen_of_frames0` and `flowFrames_fold_step`  -- item 569: +1, `parse_iff_grammar_of_gap` calls `scan_trace_of_gap`  -- item 566: +1, `flow_open_of_depth0` calls `flow_open_step`  -- item 561: prodInT 19 → 20, union 33 → 34 (`SDepth0.step`); 2026-11-13 (item 489): +1 in T with the thread; 2026-11-14 (item 490): +1 (`accum_step_content_pairK`)  -- item 652: +1 / +2, `flowOpen_of_frames0`, `flowFrames_fold_step`

/-- **The ~~seven~~ nine, named.**  Three wrappers that partition the escape's
    own applications, four `accum_block_on_*` arms, and (DOCS item 287) the two
    `:` consumers, which apply the inline wrapper themselves.  Each of them
    builds the park or stands above something that does, and none of them
    depends — however far down — on a declaration that spends
    `SLYamlStream.scannerDrop`, which is why item 238's walk never counted them
    and why the weak repair never reaches them.  A repair that threads through
    the producer does. -/
def expectedProdOutsideT : List Name :=
  [`L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock,
   `L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock,
   `L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent,
   `L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent,
   `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline,
   `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack,
   `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol,
   `L4YAML.Proofs.StreamAccum.colon_fires_implicit_key,
   `L4YAML.Proofs.StreamAccum.colon_fires_props_key]

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let pre := usesAll env
  let (authored, usesVal) := pre
  -- §2, over the whole authored population
  let mut corrHyp := 0
  let mut streamConcl := 0
  let mut both := 0
  let mut freeOnes : Array Name := #[]
  let mut seedConcl : Array Name := #[]
  let mut held : Array Name := #[]
  let mut pairAny := 0
  for n in authored do
    let r ← readDecl n
    if r.corrHyp then corrHyp := corrHyp + 1
    if r.streamConcl then streamConcl := streamConcl + 1
    if r.corrHyp && r.streamConcl then both := both + 1
    if r.free then freeOnes := freeOnes.push n
    if r.pairConcl then seedConcl := seedConcl.push n
    if r.held then held := held.push n
    if r.pairAny then pairAny := pairAny + 1
  let gotC := s!"corrHyp={corrHyp} streamConcl={streamConcl} both={both} \
free={freeOnes.size} pairConcl={seedConcl.size} held={held.size} pairAny={pairAny}"
  unless gotC == expectedCensus do
    throwError "the census moved:\n  got      {gotC}\n  expected {expectedCensus}\n\
  free     {sorted freeOnes}\n  pairConcl {sorted seedConcl}\n  held     {sorted held}"
  unless (sorted seedConcl).toList == expectedSeedConcl do
    throwError "the seed conclusion moved: {(sorted seedConcl).toList}"
  unless (sorted held).toList == expectedHeld do
    throwError "the premise-holders moved: {(sorted held).toList}"
  -- §3, the two threads
  let rev := revEdges authored usesVal
  let pth := thread rev producer
  let th := thread rev supplier
  let prs := rings rev producer
  let gotH := s!"onProdThread={(held.filter pth.contains).size} \
onThread={(held.filter th.contains).size}"
  unless gotH == expectedHeldOnThreads do
    throwError "a holder joined a thread:\n  got      {gotH}\n  \
expected {expectedHeldOnThreads}"
  let mut withCorr := 0
  let mut covered := 0
  for n in pth do
    let r ← readDecl n
    if r.corrHyp then withCorr := withCorr + 1
    if r.held then covered := covered + 1
  let gotP := s!"prodThread={pth.size} rings={prs.size} withCorr={withCorr} \
covered={covered}"
  unless gotP == expectedProdThread do
    throwError "the producer's thread moved:\n  got      {gotP}\n  \
expected {expectedProdThread}"
  unless prs.size > 0 && prs[0]!.toList == expectedProdRing1 do
    throwError "the producer's first ring moved: {(prs[0]?.getD #[]).toList}"
  -- §4, against item 238's transitive set
  let c ← census (some pre)
  let union := th ++ pth.filter (fun n => !th.contains n)
  let gotT := s!"prodInT={(pth.filter c.trans.contains).size} \
prodOutsideT={(pth.filter (fun n => !c.trans.contains n)).size} \
union={union.size} \
unionOutsideT={(union.filter (fun n => !c.trans.contains n)).size}"
  let outside := sorted (pth.filter (fun n => !c.trans.contains n))
  unless gotT == expectedProdInT do
    throwError "the producer's thread moved against T:\n  got      {gotT}\n  \
expected {expectedProdInT}\n  outside  {outside}"
  unless outside.toList == expectedProdOutsideT do
    throwError "the seven outside item 238's set moved: {outside.toList}"
  logInfo m!"ProducerDerivation {gotC} {gotH} {gotP} {gotT}"

end Tests.Guards.ProducerDerivation
