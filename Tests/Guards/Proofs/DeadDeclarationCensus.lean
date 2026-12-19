import Tests.Guards.Proofs.DeadDeclarationRoster

/-!
# The dead-declaration census — the pins (DOCS items 476 / 477)

`lake run dead-census -- --check` (`Scripts/Main/DeadCensus.lean`, classifier
`Scripts/Dead/Census.lean`) recomputes, off the built environment of `L4YAML` + `Tests.Guards` +
`Tests.AdversarialInstantiation` + `Tests.Reflections`, every user-named library declaration no
`@[capstone]` / `@[export]` root reaches, splits it into (A) campaign in progress, (C) API by
convention, (D) Rule 2 / instrument-only and (B) the roster, and compares two pins:

* `expectedDeadCensus` — the one-line summary (counts); `--write` rewrites it.
* `expectedDeadRoster` (`DeadDeclarationRoster.lean`) — class (B) as a SET of fully-qualified
  names, shrink-only: a name entering it is a declaration reached by nothing — Rule 1's finding;
  a name leaving it was deleted, reached by a library root, or reclassified
  (including test-only reach).

The guard below ties the two: the roster's line count is the `B-roster=` the summary names, so
neither can be edited without the other.
-/

namespace L4YAML.Tests.Guards.DeadDeclarationCensus

-- 2026-11-12 (item 486, S3 slice (4) PR 1): population 14,226 → 14,236 (+9 lemmas, +1 def: `TraceOf/ContentBridge`), all ten in
-- (A) `Proofs.Serialization` (1,298 → 1,308) — no capstone chain reaches the twins until their caller lands; roster 3,536 unmoved.
-- 2026-11-12 (item 487, the K caller): population 14236 → 14243 (+7: `ContentLead` and its two constructors,
-- `tailOf_preprocess_eq`, `contentLead_of_interior`, `content_prop_tail_kept`, `accum_step_content_traceK`), thm +4,
-- unreached +7 and (A) 1308 → 1315 — the K caller has no capstone-path reader yet (the 2c fold is item 488's);
-- the (B) roster 3,536 unmoved, (C)/(D) unmoved.
-- 2026-11-14 (item 490, the ∀-floor fold): population 14,279 → 14,289 (+10: ContentBridge §10's nine lemmas and
-- `accum_step_content_pairK`), unreached +10 and (A) 1,351 → 1,361 — the fold is read by no root until the 2c fold
-- (`scan_trace`) composes it; the (B) roster 3,536 unmoved, (C)/(D) unmoved.
-- 2026-11-15 (item 506 rebased over items 505/508/510): the deletion's −87 (class (A)) recomposed over the base —
-- population 14,302 → 14,215, unreached 6,577 → 6,490, (A) 1,361 → 1,274; the roster 3,534 and (D) 277 are the
-- base's (item 505's `StreamAccum.seqEntryTail_cons` entered the roster unpinned on the base; the owner's call),
-- cluster-roots 1,460 → 1,461 (one roster name's cluster root recomputed after the module deletion).
-- 2026-11-15 (item 513, closeNestedColon, rebased over item 512's +1 reached): population 14,216 → 14,220 (+4: FlowWalk §6d's `closeNestedSeqColon` /
--- `closeNestedMapColon` / `closeNestedSeqPropsColon` / `closeNestedMapPropsColon`), unreached +4 and (A) 1,274 → 1,278 —
--- the nested close's `:` twin is read by no root until price (3)'s fold (`accum_step_flow_pairK`) consumes it; the (B)
--- roster 3,534, (C)/(D) and cluster-roots unmoved.
-- 2026-11-15 (item 517): +3 class (A) — `kmBit` / `kmBit_iff` (FlowWalk §8) and `content_km_transport_any`
-- (ContentBridge), reached only by `accum_step_flow_trace` / `accum_step_content_pairK` until the fold; roster unmoved.
-- 2026-11-15 (item 519): population +1 = `RegisterWitness.MarkedColsIn.mem`; `FlowBaseRoutes.vslot` LEFT the roster (3,534 → 3,533) — the projection is read at the four flow closes now; unreached −1.
-- 2026-11-15 (item 520): +7 class (A) composed over item 519's re-pin — `accum_step_flow_pairK` / `accum_step_flow_trace_uniform` / `dispatchFlow_km_faces` / `gapRead_onT_uniform` / `ColonKeyCase` (ContentBridge §10), `TFlowStackB.km_size` / `TFlowOpenStack.km_size` (FlowWalk) are reached by no root until (2c); cluster-roots 1,460 → 1,459 — unmoved by this item on item 518's tree and by item 519 on its own, −1 on the composed tree (an interaction of the two items' unreached sets; cause not read); roster unmoved.
-- 2026-11-17 (item 520, review round 2): population 14,231 → 14,229 (`flowOpen_stamp` / `flowOpen_marker` deleted); unreached
-- +23 → roster 3,533 → 3,556, cluster-roots 1,459 → 1,476 — the `implicitValueLine` / `docStartLine` PRESERVATION chain that
-- only fed `KmSound`'s stamp transport is now reached by nothing; re-pinned as read, the names listed in item 520 for the
-- owner's ruling (delete or keep), as item 505's `seqEntryTail_cons` was.
-- 2026-11-17 (item 522): population 14,229 → 14,237 (+8: ContentBridge §12's seven and `scanValue_km_transport`), unreached
-- +7 class (A) 1,288 → 1,295 — the key fold is reached by no root until the 2c fold `scan_trace` consumes it (`scanValue_km_transport`
-- is reached, by `accum_step_block`); roster 3,556 and cluster-roots unmoved.
-- 2026-11-17 (item 524, the deletion): the 23 `implicitValueLine` / `docStartLine` preservation lemmas item 520 listed for the
-- owner's ruling deleted on his word — roster 3,556 → 3,533, population −23, unreached −23; class (A) and cluster-roots read below.
-- 2026-11-18 (item 526, α): population 14,214 → 14,229 (thm +13), unreached 6,510 → 6,525, A-campaign 1,295 → 1,310 —
-- `TSLYamlStream` (structure, two projections) and the eleven DocBridge §α lemmas, reached by no root until the fold
-- spends them (class (A), as items 520 / 522); B-roster unmoved.
-- 2026-11-18 (item 527, β PR 1): population 14,229 → 14,242 (thm +8), unreached 6,525 → 6,538, A-campaign 1,310 → 1,323 —
-- `TPendingNode` (type + four constructors) and StreamBridge's eight lemmas, reached by no root until the fold spends
-- them (class (A), as items 520 / 522 / 526); B-roster unmoved.
-- 2026-11-19 (item 528, β PR 2): population 14,242 → 14,249 (thm +2), unreached 6,538 → 6,545, A-campaign 1,323 → 1,330 —
-- the five content-park constructors, `SSLComments_to_GStar_prefix` and the steps split by source park (five lemmas, were
-- three), reached by no root until the fold spends them (class (A)); B-roster unmoved.
-- 2026-11-19 (item 529, β PR 3): population 14249 → 14252, thm 10212 → 10215, unreached 6545 → 6548, A-campaign
-- 1330 → 1333 — `TPendingNode.content_step_noPending` / `TLYamlStream.bareRoute` (StreamBridge) and
-- `PushesTrace.goOut_at` (ContentBridge), all three unreached until the depth-0 fold `scan_trace` consumes the step
-- (P8 predicted +2 unreached: the reading lemma's consumer is itself unreached).
-- 2026-11-22 (Lean v4.36.0): population 14252 → 14253, def 2675 → 2676, unreached 6548 → 6549, A-campaign 1333 → 1334 —
-- `SerializationWellFormed.decMemString`, the `List String` membership decision spelled out so the trace checker keeps
-- its `[propext]` profile; an instance body, reached by no root (class (A)); B-roster unmoved.
-- 2026-11-22 (item 531, β PR 4): population 14253 → 14260, thm 10215 → 10222, unreached 6549 → 6556 (thm 4624 → 4631),
-- A-campaign 1334 → 1341 — StreamBridge's `content_step_routed` / `_docStart` / `_docEnd` / `_props`, `quoted_flowOut`,
-- `TLYamlStream.suffixRoute` and `TCNsProperties.blockIn_of_flowOut`, unreached until the depth-0 fold spends the steps.
-- 2026-11-21 (TAG directive repair): population +11 = three lemmas, seven defs/instances,
-- and one error constructor. Four runtime declarations are reached; seven grammar/completeness
-- helpers are test-only. The actual TagDirectiveConsumer reaches 189 existing B-roster names,
-- moving B 3533 → 3344 and D 277 → 473 (189 existing + seven new), with no library deletion.
-- This is test reach, not capstone closure; A/C and the capstone/export/Blueprint roots are unchanged.
-- Cluster-roots 1459 → 1456 is recomputed on the remaining B set.
-- Lean v4.36.0 adds the unreached `SerializationWellFormed.decMemString` decision instance.
-- The standalone native census must recheck this expectation before the PR is updated.
-- 2026-11-23 (item 532, β PR 5): population 14260 → 14262, thm 10222 → 10224, unreached 6556 → 6558 (thm 4631 → 4633),
-- A-campaign 1341 → 1343 — ContentBridge's `TFlowContent.of_scalar` and `content_leaf_at`, spent by the unreached
-- `TPendingNode.content_step_props` (now at every indentation).
-- 2026-11-23 (item 533, capstone 7.8): roots capstone 26 → 27, blueprint 222 → 223; unreached 6558 → 6156 (thm 4633 → 4298),
-- A-campaign 1343 → 1171, D-test-only 277 → 272, B-roster 3533 → 3308 (thm 3172 → 2961) — `scanFiltered_parseStream_ok_checkFrom_full`
-- (ScannerShape) is a `@[capstone]`, so its proof's closure (S5(→): ParseCheckFrom, ScannerShape and the scanner lemmas
-- they spend) is reached; population unmoved (no declaration added or removed).
-- 2026-11-24 (item 530, the owner's word on #359; rebased over items 531–533): the summary gains `A-orphan` — campaign
-- declarations no constant of the environment (library or test module) references: built, never spent; the dashboard's
-- directed row for the class (`A-campaign` is a population reading now).  Same item: generated names leave the population
-- (`_default` structure-field defaults; Lean 4.36's numbered auxiliaries `brecOn_1.eq`) — a reclassification, not a deletion
-- (the numbers below are the rebased tree's `--write`).
-- 2026-11-24 (item 535, the deletion ruling): population 14099 → 14050 (thm 10213 → 10170, def 2519 → 2513), unreached 5997 → 5948
-- (thm 4287 → 4244), A-campaign 1173 → 1124, A-orphan 142 → 103 — 49 campaign declarations nothing referenced are deleted
-- (46 of the list before item 534, and 3 of the 10 the deletion freed); roster and cluster-roots unmoved.
-- 2026-11-25 (item 538, β PR 7): population 14050 → 14051, unreached 5948 → 5949, A-campaign 1124 → 1125 — `TPendingNode.question_step`
-- (StreamBridge), the `?` step; A-orphan unmoved (Priority 142's examples spend it; the fold is its consumer).
-- 2026-11-28 (item 546, Row 19): population 14065 → 14071 (thm +2), unreached 5963 → 5969, A-campaign 1139 → 1145, A-orphan 101 → 100 —
-- `TPendingNode.directive_step_docEnd`, `DirectivePark` (+ 3 constructors) and `directive_step_park` (StreamBridge): the one `%` step spends
-- `directive_step_noPending` / `_docEnd` / `_run` (three orphans fewer, itself one more); the fold is its consumer.
-- 2026-11-28 (item 547, β PR 9): population 14071 → 14087 (thm 10180 → 10192, def 2513 → 2514), unreached 5969 → 5985
-- (thm 4254 → 4266), A-campaign 1145 → 1161 — StreamBridge's `TResumeFrames` (the inductive and its two constructors),
-- `frameTail`, `seqEntries_of_tail`, `mapEntries_of_tail` and the ten `TResumeFrames.*` lemmas, unreached until the fold
-- produces the frames; A-orphan 100 → 99 (Priority 147's lemmas spend all of them and `TLYamlStream.bareRoute`).
-- 2026-11-27: integration over owner item 538 retains both source changes.
-- The following snapshot is provisional until the native compiler remeasures this merge.
-- 2026-12-02 (item 548): population 14087 → 14100 (thm 10192 → 10201, def 2514 → 2516), unreached 5985 → 5998
-- (thm 4266 → 4275), A-campaign 1161 → 1174 — StreamBridge's fold skeleton: `TDepth0`, `scanSeed`, `ScanTraceGap` with its
-- constructor and six projections, and the lemmas `scanLoop_trace_of_gap`, `scanSeed_depth0`, `scan_trace_of_gap`.
-- A-orphan stays 99: the test lemma `P148.scanTrace_empty` spends `scan_trace_of_gap`.
-- 2026-12-02 (item 551): population 14104 → 14115 (thm 10201 → 10210, def 2520 → 2522), unreached 6002 → 6013 (thm 4275 → 4284),
-- A-campaign 1174 → 1185: the coupling's eleven declarations (`props_snoc`; `HeldTrace`, `FlowCoupled`, `props_sepStop`, `lead_det`,
-- `goOut_preprocess_inFlow`, `HeldTrace.spent` / `.of_value` / `.prop_step`, `trailingPropertyRun_push_real`, `dispatchFlow_pushes`),
-- each called by a `pairK` step, none reached by a root until the flow fold; A-orphan stays 99.
-- 2026-12-02 (item 552): population 14115 → 14116 (thm 10210 → 10211), unreached 6013 → 6014 (thm 4284 → 4285), A-campaign 1185 → 1186:
-- `StreamBridge.key_step_coupled`, reached by no root until the flow fold.  A-orphan 99 → 98, NOT a library consumer: the test lemma
-- `P152Examples.key_step_pair` spends `key_step_coupled` and `accum_step_key_pairK` together (the latter read off the difference).
-- 2026-12-03 (item 553, review): A-orphan 98 → 96, D-test-only 272 → 276, B-roster 3308 → 3304 (thm 2961 → 2958) — NOT library
-- consumers: the two preservation instances became the named test lemmas `P153.bundle_step` and `P153.flowStep_F0` so that their
-- axioms can be profiled, and a named test lemma is a test-only consumer.  Four names left the roster for D-test-only
-- (`Acceptance.Keeps`, `Acceptance.keeps_advance`, `StreamAccum.KmSound.empty`, `FlowSync.preprocess_preserves_flowLevel`);
-- the two orphans that left were not identified (read off the difference).  Population and A-campaign unmoved.
-- 2026-12-03 (item 563): population +8, `A-campaign` +8 (the `Converse` declarations); `B-roster` 3304 → 3115, `D-test-only` 276 → 465, `A-orphan` 96 → 95 — test-only: `P163.parseYaml_empty` is the first consumer of `parseStream_accepts`.
-- 2026-12-03 (item 555, on the base with item 563): population 14124 → 14140 (thm 10217 → 10229, def 2522 → 2524), unreached 6022 → 6038,
-- A-campaign 1194 → 1210 — StreamBridge's `ScanBundle` (the structure and its generated names), `ScanBundle.step`,
-- `FlowRoute`, `FlowInv`, `flow_fold_step`: reached by no root until a capstone calls `scan_trace_of_gap`.
-- A-orphan stays 95: `flow_fold_step` is the library consumer of the `pairK` steps and `key_step_coupled`, which the named
-- test lemmas of item 553 had already taken off the orphan count.
-- B-roster 3115 → 3113 (thm 2852 → 2850; `scanNextToken_indents_of_inFlow`, `dispatchStructural_indents_of_inFlow`),
-- D-test-only 465 → 467, cluster-roots 1456 → 1455.
-- 2026-12-03 (item 558): population 14140 → 14143 (thm 10229 → 10231, def 2524 → 2525), unreached 6038 → 6041,
-- A-campaign 1210 → 1213 — StreamBridge's `flow_route_park`, `OpenFacts`, `flow_open_step`: called by the fold
-- (`scanLoop_trace_of_gap`), reached by no root until a capstone calls `scan_trace_of_gap`.  A-orphan stays 95.
-- 2026-12-04 (item 558, review): population 14143 → 14145 (def 2525 → 2527), unreached 6041 → 6043, A-campaign 1213 → 1215 —
-- StreamBridge's `OpenParked` and its `PropsRight`, named by `ScanTraceGap.flowOpen`.
-- 2026-12-04 (§5.6 [39] `%` escapes): population 14145 → 14150 (def 2527 → 2531) — `isNsHexDigitBool`, `uriEscapesOk`,
-- `propertyScanEscapesOk`, `propertyScanEscapesOkIx` and the constructor `ScanError.malformedUriEscape`; unreached stays 6043.
-- 2026-12-04 (§5.6 [39], review): population 14150 → 14161 (thm 10231 → 10237, def 2531 → 2536) — `Surface.UriEscapes`,
-- `propertyScanOk`/`propertyScanErr` and their `Ix` twins; StructureProduction's four `_run` lemmas,
-- `propertyScanEscapesOk_emitAt`, `propertyScanEscapesOk_of_dispatch`.  All reached: unreached stays 6043.
-- 2026-12-04 (item 561): population +5 (thm +3, def +2; 14183 with #361 and #370), unreached +3 (6053), A-campaign 1215 → 1218 —
-- `SDepth0`, `Depth0`, `SDepth0.step` (StreamBridge, reached by the fold only); `seed_accum`, `seed_flow_inv` are reached by their capstones.
-- 2026-12-05 (item 565): population 14183 → 14185 (thm +2), unreached 6053 → 6055, A-campaign 1218 → 1220 —
-- `TPendingNode.props_floor` and `TPendingNode.contentPark` (StreamBridge).  A-orphan stays 94: `contentPark` read 95 while only anonymous
-- examples applied it; the test lemma `P165.park_side` now references it (`dead-census` lists orphans by name; no library reader yet).
-- 2026-12-05 (item 566): population 14185 → 14191 (thm +4, def +2), unreached 6055 → 6061, A-campaign 1220 → 1226 —
-- `preprocess_goOut`, `tflowStackK_of_depth0`, `OpenResidue`, `OpenFinished`, `open_facts_of_depth0`, `flow_open_of_depth0` (StreamBridge).
-- A-orphan stays 94: the test lemma `P166.open_of_depth0` references `flow_open_of_depth0` (no library reader yet).
-- 2026-12-06 (item 566, review): population 14191 → 14192 (thm +1), unreached 6061 → 6062, A-campaign 1226 → 1227 — `TPendingNode.content_offset_pos`.
-- 2026-12-06 (item 567): population 14192 → 14193 (def +1), unreached 6062 → 6063, A-campaign 1227 → 1228 — `OpenLanding`.
-- 2026-12-06 (item 568): population 14193 → 14194 (thm +1), unreached 6063 → 6064, A-campaign 1228 → 1229 — `docEnd_landing`.
-- 2026-12-06 (item 569): population 14194 → 14203 (thm +6, def +1), unreached 6064 → 6073, A-campaign 1229 → 1238 —
-- `ExactSurfaceLanguage`, `IffGap` with its projections, `IffGap.converse`, `parse_iff_grammar_of_gap` (Converse); none is on a
-- capstone until 7.7 is one.  A-orphan 94 → 93: not traced by name; `parseYaml_of_gap` gaining a library caller (`parse_iff_grammar_of_gap`) is the candidate.
-- 2026-12-06 (item 570): population 14203 → 14204 (def +1), unreached 6073 → 6074, A-campaign 1238 → 1239 — `OpenUnderRun`.
-- 2026-12-07 (item 573): population 14204 → 14209 (thm +5), unreached 6074 → 6079, A-campaign 1239 → 1244 — `flow_dispatch_bracket`,
-- `open_step_bracket`, `goOut_pending_of_dirRun`, `open_no_residue`, `scanSeed_dirInv` (StreamBridge 125 → 130).  D-test-only 474 → 476,
-- B-roster 3113 → 3111 (thm 2850 → 2848), cluster-roots 1455 → 1454: `preprocess_preserves_directivesPresent` and its dependency
-- `saveSimpleKey_preserves_directivesPresent` leave the roster (read off the roster's diff), now called by `open_step_bracket`.
-- 2026-12-06 (item 574): population 14209 → 14221 (thm +10, def +2), unreached 6079 → 6091, A-campaign 1244 → 1256 —
-- `TraceOf/ForbiddenFree.lean` (`SLineStart`, `SForbiddenFree`, the algebra, `dispatchStructural_of_boundary`); on no capstone
-- until the `[206]` flip spends them.  B-roster 3111 → 3110, D-test-only 476 → 477: `Acceptance.NotDocMarker` is read by `P174`.
-- 2026-12-07 (item 576): population 14221 → 14239 (thm +17, def +1), unreached 6091 → 6109, A-campaign 1256 → 1274 — `SBlankRun`, its
-- lemmas and the plain walk's (`ForbiddenFree.lean`), on no capstone until the `[206]` flip.  B-roster 3110 → 3106 (thm 2848 → 2845),
-- D-test-only 477 → 481: the test lemma `P176.plainStep_free` spends the walk, which reads `Acceptance.DocMarkerAt`,
-- `atDocumentBoundary_true_of_marker`, `peekAt_of_corr`, `peekAtLoop_chars` (read off the roster's diff).
-- 2026-12-07 (item 577): population 14239 → 14250 (thm +11), unreached 6109 → 6120, A-campaign 1274 → 1285 — the quoted walks'
-- lemmas of `ForbiddenFree.lean` (on no capstone until the flip); the roster is unmoved.
-- 2026-12-07 (item 585): population 14251 → 14256 (thm +4, def +1), unreached 6121 → 6126, A-campaign 1286 → 1291 — `MarkerStep`,
-- `marker_of_depth0`, `close_landing` and the two gate lemmas (`StreamBridge`); A-orphan 92 → 89.
-- 2026-12-07 (item 586): population 14256 → 14261 (thm +3, def +2), unreached 6126 → 6131, A-campaign 1291 → 1296 —
-- `docEnd_landing_content`, `content_step_floor`, `content_of_depth0`, `ContentStep`, `ContentResidue` (`StreamBridge`, on no
-- capstone until `ScanTraceGap` is instantiated); A-orphan 89 → 87: `content_step_noPending` and `content_step_docEnd` are now
-- called by `content_of_depth0`.
-- 2026-12-09 (item 591): population 14261 → 14262 (def +1), unreached 6131 → 6132, A-campaign 1296 → 1297 — the park
-- family `TPendingNodeF` takes its bottom as a parameter and `TPendingNode` is now a definition over it (`StreamBridge`).
-- 2026-12-09 (item 593): population 14262 → 14267 (thm +5), unreached 6132 → 6137, A-campaign 1297 → 1302 — the five
-- `TResumeFrames.compact*` lemmas (`StreamBridge`), called from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-09 (item 594): population 14267 → 14273 (thm +4, def +2), unreached 6137 → 6142, A-campaign 1302 → 1307 —
-- `levelsOf`, `TFrames0`, `ContentPark.imp`, `content_of_park`, `content_of_frames0` (`StreamBridge`); `content_of_frames0`
-- is called from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-09 (item 596): population 14273 → 14274 (thm +1), unreached 6142 → 6143, A-campaign 1307 → 1308 —
-- `levelsOf_content_of_right` (`StreamBridge`), reached only through `content_of_frames0`; A-orphan 87 unmoved.
-- 2026-12-10 (item 598): population 14274 → 14278 (thm +3, def +1), unreached 6143 → 6147, A-campaign 1308 → 1312 —
-- `IndicatorStep`, `levelsOf_push`, `levelsOf_open_of_right`, `rootOpen_of_frames0`, reached from the adversarial file only.
-- Second pass, on the base with item 597: population → 14283, unreached → 6151, A-campaign → 1316 — `MarkerLine`,
-- `MarkerLine.of_docStart`, `rootOpen_of_landing`, `rootOpen_of_docStart` (item 597's lemma is reached); A-orphan 87 unmoved.
-- 2026-12-10 (item 600): population 14283 → 14286 (thm +2, def +1), unreached 6151 → 6154, A-campaign 1316 → 1319 —
-- `compactOpen_of_block`, `IndicatorResidue`, `indicatorOpen_of_frames0`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-10 (item 603): population 14286 → 14290 (thm +3, ctor +1), unreached 6154 → 6158, A-campaign 1319 → 1323 —
-- `TPendingNodeF.pendingKey`, `scanValue_indents_eq`, `levelsOf_open_colon_of_right`, `compactColon_of_block`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-10 (item 604, re-pinned at item 607): population 14293 → 14298 (thm +5) — the four `…_cover_at` lemmas and
-- `resume_cover_of_indicator`, all reached; unreached and every class unmoved.
-- 2026-12-10 (item 609): population 14298 → 14301 (thm +3), unreached 6161 → 6164, A-campaign 1326 → 1329 —
-- `open_of_landing`, `TPendingNode.ContentPark.entriesRoute`, `nestedOpen_of_park`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-10 (item 612): population 14301 → 14307 (thm +6), unreached 6164 → 6170, A-campaign 1329 → 1335 —
-- `TPendingNodeF.imp`, `marker_of_park`, `TFrames0.depth0`, `TFrames0.of_depth0`, `levelsOf_marker`, `marker_of_frames0`:
-- `marker_of_depth0` is itself unreached, the rest are reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-10 (item 614): population 14307 → 14314 (thm +7), unreached 6170 → 6177, A-campaign 1335 → 1342 —
-- `levelsOf_pop`, `levelsOf_unwindLoop_suffix`, `levelsOf_preprocess_suffix`, `levelsOf_stay`, `stay_of_landing`,
-- `resumeStay_of_finished`, `resumeStay_of_frames0`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-11 (item 618): population 14314 → 14318 (thm +4), unreached 6177 → 6181, A-campaign 1342 → 1346 —
-- `levelsOf_stay_colon`, `colonStay_of_landing`, `colonStay_of_finished`, `colonStay_of_frames0`, reached from the
-- adversarial file only; A-orphan 87 unmoved.
-- 2026-12-11 (item 619): population 14318 → 14323 (thm +4, def +1), unreached 6181 → 6186, A-campaign 1346 → 1351 —
-- `TKeyFrames0`, `levelsOf_open_keyColon`, `keyColon_of_keyFrames0`, `keyContent_of_landing`,
-- `keyContent_of_frames0`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-12 (item 622): population 14323 → 14326 (thm +2, def +1), unreached 6186 → 6189, A-campaign 1351 → 1354 —
-- `keyContent_of_park`, `keyContent_of_root` (item 619's root lemma, renamed), `KeyResidue`, reached from the
-- adversarial file only; A-orphan 87 unmoved.
-- 2026-12-12 (item 625): population +9 (thm +7, def +2; 14364 → 14373 on the tree with the sequence-guard lemmas),
-- unreached 6166 → 6175, A-campaign 1355 → 1364 —
-- `TKeyFramesOn`, `TKeyStay0`, `mapTail_of_entries`, `levelsOf_keep_keyColon`, `keyColon_of_keyFramesOn`,
-- `keyColon_of_keyStay0`, `keyContentOn_of_landing`, `keyStay_of_finished`, `keyStay_of_frames0`, reached from the
-- adversarial file only; A-orphan 87 unmoved.
-- 2026-12-13 (item 629): population 14373 → 14375 (thm +2), unreached 6175 → 6177, A-campaign 1364 → 1366 —
-- `lineStart_of_indicator`, `lineStart_of_content`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-13 (item 630): population 14375 → 14389, unreached 6177 → 6191, A-campaign 1366 → 1380 — the block-scalar walk of
-- `ForbiddenFree.lean` (`SInline` and 13 lemmas), reached from the adversarial file only until the `[206]` field reads it; A-orphan 87 unmoved.
-- 2026-12-13 (item 631): population 14389 → 14391 (thm +2), unreached 6191 → 6193, A-campaign 1380 → 1382 —
-- `keyContentOn_of_entry`, `keyContent_of_compact`, reached from the adversarial file only; A-orphan 87 unmoved.
-- 2026-12-13 (item 635): population 14406 → 14408 (thm +2), unreached 6208 → 6210, A-campaign 1397 → 1399 —
-- `keyScalar_of_dispatch` and `keyContentOn_of_props`, reached only from the frames' producers and the test file.
-- 2026-12-13 (item 632): population 14391 → 14405, unreached 6193 → 6207, A-campaign 1382 → 1396 — the preprocess and directive walks of
-- `ForbiddenFree.lean` (14 lemmas), reached from the adversarial file only until the `[206]` field reads them; A-orphan 87 unmoved.
-- 2026-12-13 (item 633): population 14405 → 14406 (thm +1), unreached 6207 → 6208, A-campaign 1396 → 1397 —
-- `dispatchContent_quoted_possible`, read by `keyContentOn_of_entry` only; A-orphan 87 unmoved.
-- 2026-12-13 (item 638): population 14408 → 14437 (thm +29), unreached 6210 → 6239, A-campaign 1399 → 1428 — the whole-step walk of
-- `ForbiddenFree.lean` (29 lemmas), reached from the adversarial file only until the `[206]` field reads them; A-orphan 87 unmoved.
-- 2026-12-13 (item 637): population 14437 → 14452 (thm +15), unreached 6239 → 6254, A-campaign 1428 → 1443 — the T twin of
-- `FlowKeyLift` §3 in `StreamBridge.lean` (`tprops_toKey`, ten `t*_toKey`, two `*_toBlockKey`, `flowKey_of_closed`,
-- `flowKey_of_closedNode`), reached from the adversarial file only until the flow key's close reads them; A-orphan 87 → 85
-- (shrink-only, down): `tFlowContent_suffix` and `tCFlowJsonContent_suffix` (UniqueFlow) are now read outside their own block.
-- 2026-12-13 (item 639): population 14452 → 14460 (thm +4, def +4), unreached 6254 → 6262, A-campaign 1443 → 1451 — the fold over a
-- route (`FlowInvR`, `FlowClosedR`, `OpenFactsR`, `FlowKeyRoute`; `depth0_of_flowClosed`, `openFactsR_of_openFacts`,
-- `flowKeyOpen_of_entry`, `keyFrames_of_flowClosed`), on no capstone's path until the gap is closed; A-orphan 85 unmoved.
-- 2026-12-13 (item 642): population 14462 → 14471 (thm +8, def +1), unreached 6262 → 6271, A-campaign 1451 → 1460 — `KeyEntry`,
-- the key-entry lemmas and the flow-key producers off the frames' state (`flowKeyOpen_of_frames0`, `flowKeyStay_of_frames0`,
-- `levelsOf_flow_step`), net of the scalar wrappers they replace; on no capstone's path until the gap is closed; A-orphan 85 unmoved.
-- 2026-12-13 (item 645): population 14472 → 14488 (thm +13, def +3), unreached 6271 → 6287, A-campaign 1460 → 1476 — the document
-- base of `ForbiddenFree.lean` (`InputFree`, `DocBaseOf`, `ScanBase` and their lemmas up to `scan_scanBase`), on no capstone's path
-- until the continuation premise reads it; A-orphan 85 → 86 — `scan_scanBase`, the loop's closing statement, read by `P245` only.
-- 2026-12-13 (item 644, over item 646): population +15 (thm +13, def +2: `lineBreaksRev`, `lineBreaks`), unreached +3, A-campaign
-- +2, D-test-only 482 → 483 — read off the census output in item 648: five additions are unreached (`not_breakBetween_of_line`,
-- `keyFrames_of_flowClosed_line`, `lineBreaks_lt_of_break`, `lineBreaks_le_append`, `chars_snoc_induction`), net of two older
-- test-only declarations that left the count (not identified); the other additions are reached through `ScannerSurfCorr`'s
-- producers; A-orphan unmoved; with item 646 the pin reads 14509.
-- 2026-12-13 (item 646): population 14488 → 14494 (thm +5, def +1), unreached 6287 → 6293, A-campaign 1476 → 1482 — `BaseFree` and the
-- lemmas of the continuation premise (`SForbiddenFree.restrict`, `ScanBase.suffix`, `ScanBase.extend`, `BaseFree.back`,
-- `BaseFree.restrict`); A-orphan 86 → 88 — `BaseFree.back` and `BaseFree.restrict`, read by `P246` only until the premise lands.
-- 2026-12-13 (item 648): population 14509 → 14517 (thm +7, def +1: `FlowKeyBase`), unreached 6296 → 6304, A-campaign 1484 → 1492 —
-- the flow key's stack lemmas of `StreamBridge.lean` (`corr_suffix_of_offset_le`, `dispatchFlowIndicators_keyStack`,
-- `scanNextToken_keyStack`, `scanNextToken_input`, `flowKeyBase_open`, `flowKeyBase_step`, `keyFrames_of_flowClosed_colon`), on no
-- capstone's path until the gap is closed; A-orphan unmoved.
-- 2026-12-13 (item 649): population 14517 → 14521 (thm +3: `preprocess_saved_key_line_post`, `preprocess_saved_key_line`,
-- `flowKey_fold_step`; def +1: `FlowKeyInv`), unreached 6304 → 6308, A-campaign 1492 → 1496 — the same four.
-- 2026-12-14 (item 650): population 14521 → 14522 (thm +1: `colon_key_line`), unreached 6308 → 6309, A-campaign 1496 → 1497.
-- 2026-12-13 (item 647, over items 649 and 650): population +23 (thm +18, def +5), unreached −100, A-campaign −94 — the
-- accumulation invariant now reads the scanner-side `[206]` lemmas of `ForbiddenFree.lean` (items 629–646), which puts them on a
-- capstone's path; C-api 1248 → 1244, D-test-only 483 → 481 (not identified by name); A-orphan unmoved at 88: `scan_scanBase`,
-- `BaseFree.back` and `BaseFree.restrict` stay read by tests only (the premise landed as `DocFree`, without a base).
-- 2026-12-14 (item 651): population 14522 → 14532 (thm +8), unreached 6309 → 6319, A-campaign 1497 → 1507,
-- A-orphan 88 → 89 — `FramesGap`, its constructor and six projections, `scanSeed_frames0` and `FramesGap.gap`
-- (the orphan: no library caller until a capstone instantiates the gap).
-- 2026-12-14 (item 652): population 14555 → 14562 (thm +5, def +2), unreached 6219 → 6226, A-campaign 1413 → 1420,
-- A-orphan unmoved — `FlowFramesRoute`, `FlowFramesInv`, `flow_route_parkF`, `levelsOf_flow_open`, `flowOpen_of_frames0`,
-- `frames0_of_flowClosed`, `flowFrames_fold_step` (StreamBridge): the flow node off the frames' state, test callers only.
-- 2026-12-14 (item 654): population 14562 → 14571, unreached 6226 → 6235, A-campaign 1420 → 1429, A-orphan 89 → 90 —
-- `FramesFlowGap`, its constructor and six projections, and `FramesFlowGap.framesGap` (the orphan: no library caller
-- until a capstone instantiates the gap).  Awaits the owner's approval.
-- 2026-12-14 (item 655, over items 652 and 654): population +7 (thm +7: the `ValueTail` step lemmas, all reached), unreached −6,
-- B-roster 3081 → 3075 — `dash_open` reads `blockEntry_landing_openSeq`, which puts it and five declarations beneath it on a capstone's path.
-- 2026-12-14 (item 656): population +12, unreached +12, A-campaign 1429 → 1441, A-orphan 90 → 91 —
-- `FlowKeyOn`, `flowKeyOn_open`, `flowKeyOn_fold_step`, `FramesKeyGap`, its constructor and six projections, and
-- `FramesKeyGap.framesFlowGap` (the orphan: it yields a `FramesFlowGap`, which no library caller spends yet).
-- Awaits the owner's approval.
-- 2026-12-14 (item 658): population +14, unreached +14, A-campaign 1441 → 1455, A-orphan 91 → 92 — `ColonKey`, `ColonOwed`,
-- `KeyOwed`, `keyColon_of_colonKey`, `colonKey_of_content`, `scanSeed_colonKey`, `FramesColonGap`, its constructor and five
-- projections, and `FramesColonGap.framesKeyGap` (the orphan: no library caller builds a `FramesColonGap` yet).
-- Awaits the owner's approval.
-- 2026-12-14 (item 659): population +1, unreached +1, A-campaign 1455 → 1456 — `colonKey_of_allowed` (called by
-- `FramesColonGap.framesKeyGap`, itself unreached).  No directed move.
-- 2026-12-14 (item 661): population −1, unreached −1, A-campaign 1456 → 1455 — the four `finish` projections of
-- `FramesGap`, `FramesFlowGap`, `FramesKeyGap` and `FramesColonGap` gone; `preprocess_none_of_scan_none`, `goOut_finish`
-- and `finish_of_frames0` in (called by `FramesGap.gap`, itself unreached).  A-orphan stays 92.
-- 2026-12-14 (item 663): population +3, unreached +3, A-campaign 1455 → 1458 — `LineStartLanding`,
-- `whites_chars_col`, `LineStartLanding.offset_le`.  A-orphan 92 → 93: `offset_le` has test callers only
-- (`P263`); it leaves the orphans when a library lemma refutes the side.  Awaits the owner's approval.
-- 2026-12-14 (item 669): two moves in one re-pin.  (a) Item 666 left the pin where item 663 put it: read on its
-- tree, population +21, unreached +21, A-campaign 1458 → 1479, A-orphan 93 → 94 (the `[206]` transports; the
-- orphan was `TFrames0.at`, referenced by nothing).  (b) Item 669: `TFrames0.at` deleted (population −1,
-- A-campaign −1, A-orphan back to 93); `NodeLast`, `nodeLast_of_content`, `nodeLast_of_flowClose` in (population
-- +3, unreached +3, A-campaign +3; called by the content steps and `flow_fold_step`, themselves unreached).
-- No directed move against item 663's pin.
-- Re-pinned at item 672: `KeyWhiteRun` in (population +1, def +1, unreached +1, A-campaign +1); A-orphan
-- 93 → 92 (shrink-only, down): `LineStartLanding.offset_le` left the orphan list, `P272.keyWhiteRun_offsets`
-- being its first named caller.
-- Re-pinned at item 673: `TagHandleRun`, `tagHandleRun_of_shaped`, `tagHandleRun_suffix` in (population +3,
-- thm +2, def +1), all reached; unreached −1, A-campaign −2, D-test-only +1 (`shaped_cases` and
-- `collectTagHandleDirectiveLoop_chars` moved from `DocBridge.lean` to `StructureProduction.lean`, where
-- `scanTagDirective_prod` now calls them; which declarations make the −1 / −2 / +1 was not read off the list).
-- Re-pinned at item 678: `whites_bytes`, `KeyWhiteRun.offsets`, `KeyWhiteRun.tab`, `sindent_chars`,
-- `OpenUnderRun.landing`, `not_keyOwed` and the definition `LandingBehindTab` in (population +7, thm +6, def +1,
-- unreached +7, A-campaign +7); the first three moved from the test file's `P272`.  Their callers are
-- `not_keyOwed` and `P278.clear_sound`; A-orphan unchanged.
-- Re-pinned at item 679: `levelsOf_nil_of_top`, `KeyStayResidue.keyResidue` and the definition `KeyStayResidue` in
-- (population +3, thm +2, def +1, unreached +3, A-campaign +3), called by `keyEntryStay_of_frames0` and
-- `flowKeyOn_open`; A-orphan unchanged.
-- Re-pinned at item 680: `checkFrom_declare_nodup`, `dirLoop_pending`, the definition `TagHandleDeclared` and its
-- `Decidable` instance in, four `DocBridge` lemmas left without a caller out (population unchanged, thm −2,
-- def +2, unreached −6, A-campaign −6); A-orphan unchanged.
-- Re-pinned at item 681: `PropKey`, `PropColonKey`, `PropOwed` (def +3) and `PropColonKey.colonKey`,
-- `colonKey_of_propKey`, `keyAt_of_content`, `propColonKey_of_content` (thm +4) in (population +7, unreached +7,
-- A-campaign +7), called by `FramesColonGap.framesKeyGap`; A-orphan unchanged.
-- Re-pinned at item 682: `skipSpaces_inFlow`, `skipToContentWs_tab_stream_level` (thm +2), `streamTabNext`,
-- `StreamTabAt` (def +2) in, all reached (population +4); unreached and A-orphan unchanged.
-- ScanPrefix and its two constructors are used on the campaign path.
-- P270.AnchorAlias.no_frames uses all four frame adapters by name.
-- Re-pinned at item 685: `EntryLast`, `RunTab`, `CompactGuard` (def +3) and `not_entryLast_docStart`,
-- `not_entryLast_of_content`, `not_entryLast_scanValue`, `runTab_of_tab`, `line_lt_of_crossed` (thm +5) in
-- (population +8, unreached +8, A-campaign +8), called by the park producers and `keyEntry_of_compact`; A-orphan unchanged.
-- Re-pinned at item 689: `StayResidue`, `IndicatorOwed` (def +2) and `indicator_of_frames0`,
-- `stayRun_offsets` (thm +2) in (population +4, unreached +4, A-campaign +4), called by `FramesGap.gap`
-- and the adversarial file; A-orphan unchanged.
-- Re-pinned at item 691: `not_nodeLast_docStart`, `not_nodeLast_of_prop`, `not_nodeLast_scanBlockEntry`,
-- `not_nodeLast_scanKey`, `not_nodeLast_scanValue` (thm +5) in (population +5, unreached +5, A-campaign +5),
-- called by the park producers; A-orphan unchanged.
-- Re-pinned at item 693: `IndicatorOpenResidue` (def +1) in (population +1, unreached +1, A-campaign +1),
-- read by `indicatorOpen_of_frames0` and `IndicatorOwed`; A-orphan unchanged.
-- Re-pinned at item 692: `scanKey_peek_ne_tab`, `noTabAt_of_scanKey` (thm +2), `NoTabAt` and its `Decidable`
-- instance (def +2) in (population +4, unreached +4, A-campaign +3, D-test-only +1); A-orphan unchanged.
-- Re-pinned at item 694: `ColonOpenResidue` (def +1) in (population +1, unreached +1, A-campaign +1),
-- read by `colonOpen_of_frames0` and `ColonOwed`; A-orphan unchanged.
-- Re-pinned at item 698: `PropLast` (def +1), `propLast_of_prop` (thm +1) in (population +2, unreached +2,
-- A-campaign +2), read by `pendingProps` and the two open residues; A-orphan unchanged.
-- Re-pinned at item 701: `scanValue_peek_ne_tab`, `dispatchContent_colon_peekAt`, `SIndent_unique`,
-- `LaterColonOk.of_peek`, `laterColonOk_of_scanValue`, `ContentStep.laterColonOk` (thm +6), `LaterColonOk`, its
-- `Decidable` instance and `LaterColonAt` (def +3) in (population +9, unreached +9, A-campaign +7,
-- D-test-only +2); each is read by the bridge; A-orphan unchanged.
-- 2026-12-17 (item 702): the content parks' close guarded by the scanner's dangling check brings
-- `TPendingNode.closeF_guard`, `closeF_open`, `TPendingNodeF.ska_of_allowDirectives`,
-- `not_nodeLast_dispatchBlock`, `dangling_check_of_step`, `dangling_none_of_step`, `landing_ska_col0`
-- in (thm +7, unreached +7, A-campaign +7); each is read by the bridge; A-orphan unchanged.
-- 2026-12-17 (item 705): the content step at an open level's column brings `danglingPred_of_nodeLast`,
-- `contentStay_of_frames0`, `contentOwed_of_frames0` (thm +3) and `ContentStayResidue`, `ContentOwed`
-- (def +2) in (unreached +5, A-campaign +5); each is read by the bridge; A-orphan unchanged.
-- 2026-12-17 (item 709): the key's state right of the top level brings `levelsOf_head_width`,
-- `keyFrames0_of_right` in (thm +2, unreached +2, A-campaign +2); each is read by the bridge.
-- 2026-12-17 (item 712): the body behind any real last token brings `realPrev_push_real`,
-- `realPrev_push_placeholder`, `preprocess_realPrev`, `danglingPark_of_dispatch_body`, `RealLast.prev`
-- and `RealLast` in; `danglingPred_of_nodeLast` goes (thm +4, def +1, unreached +5, A-campaign +5).
-- 2026-12-18 (item 722): the directive arm brings `directive_of_frames0`, `marker_of_frames0_run`,
-- `dirInv_of_prefix` in (thm +3, unreached +3, A-campaign +3); each is read by the bridge; A-orphan unchanged.
-- 2026-12-18 (item 723): the second property of a run brings `AnchorLast`, `TagLast`, `PropFull`,
-- `PropsShape`, `PropUnderRun` (def +5) and `anchorLast_of_anchor`, `tagLast_of_tag`, `propFull_of_prop`,
-- `props_step_props`, `underRun_landing`, `PropUnderRun.landing` (thm +6) in (unreached +11, A-campaign +11).
-- 2026-12-18 (item 725): the scalar key behind a property run brings `PropAheadFree`, `PropAhead` (def +2)
-- and `scanSeed_propAhead`, `propAhead_of_prop` (thm +2) in (unreached +4, A-campaign +4).
-- 2026-12-19 (item 727): `levelsOf` reads the scanner's walk: `frameOf`, `WalkKept` and its `Decidable`
-- instance (def +3), the walk and frame lemmas under them and `P727h`'s two (thm +21) come in
-- (unreached +24, A-campaign +24).
-- 2026-12-19 (item 729): the sequence level opened at its key's column: `SeqAt`, `SeqAtResidue` (def +2),
-- `reverse_eq_getLast_cons`, `stack_split`, `levelsOf_dash_at_map`, `seqAtOpen_of_park`, `seqAt_of_frames0`
-- (thm +5) come in (unreached +7, A-campaign +7).
-- 2026-12-19 (item 731): the sequence level closed at the mapping's next key: `WalkShut`, `StayColon`,
-- `ColonWalk` and their `Decidable` instances, `SeqTop` (def +7); `frameOf_cases`, `mono_gt_sentinel`,
-- `levelsOf_shut`, `keyStayAt_of_frames0`, `P727h.shut_of` come in, `levelsOf_shut_keyColon` replaces
-- `levelsOf_keep_keyColon` (thm +4; unreached +11, A-campaign +11).
-- 2026-12-19 (item 733): `ColonWalk` paid off the scanner's bundle: `walkLoop_congr`, `walk_false_of_key`,
-- `prepare_walk`, `scanValue_walk`, `scanValue_indents_shape`, `scanValue_frames`, `clearKey_possible`,
-- `colonWalk_of_step`, `ColonWalk.kept` / `shut_at` / `shut_key` come in (thm +11; unreached +11,
-- A-campaign +11); `ColonShut` replaces `StayColon` (def unchanged).
def expectedDeadCensus : String :=
  "population=14834 thm=10764 def=2664 roots=capstone:27+export:37+blueprint:223(unresolved=5) unreached=6471 thm=4627 A-campaign=1645 A-orphan=88 C-api=1244 D-test-only=511 B-roster=3071 thm=2811 cluster-roots=1450"

/-- `B-roster=N` out of the summary. -/
def rosterCount (summary : String) : Option Nat := do
  let after ← (summary.splitOn "B-roster=")[1]?
  ((after.splitOn " ")[0]?).bind String.toNat?

def rosterLines : Nat :=
  ((DeadDeclarationRoster.expectedDeadRoster.splitOn "\n").filter (· ≠ "")).length

#eval do
  let some n := rosterCount expectedDeadCensus | throw (IO.userError "DeadDeclarationCensus: expectedDeadCensus names no B-roster count")
  if n != rosterLines then
    throw (IO.userError s!"DeadDeclarationCensus: the summary says B-roster={n} but DeadDeclarationRoster.lean holds {rosterLines} names — run `lake run dead-census -- --write`")

end L4YAML.Tests.Guards.DeadDeclarationCensus
