/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Scripts.Path.CapstonePath
import Tests.Guards.Proofs.OrTrueAudit
import L4YAML.Proofs.Production.DocumentProduction

/-!
# The `∨ True` audit, ON or OFF the capstone's path (DOCS item 439)

The owner's reading of item 438: a `∨ True` cannot make the capstone unsound, only weak; the
risk he refuses to carry is the set of positions whose vacuous arm weakens a fact the capstone
CONSUMES.  This guard pins that set.  It takes the `∨ True` audit's pinned tables
(`OrTrueAudit.expectedPositions` / `expectedSupply` / `expectedConsumers`) and the closure of
constants `DocumentProduction.scan_strict_proof` / `parse_strict_proof` reach — the two
capstones that import `StreamAccum` — and classes every position with
`Scripts.Path.CapstonePath.classify` (the classes are documented there).

Pins are **shrink-only**: the ON roster is re-pinned DOWN when an item pays or retires a
position (it leaves the audit) or moves it OFF; a position that appears ON needs the owner's
word in the item that adds it.  The OFF roster is residue by class and is pinned exactly.
`lake run capstone-path` recomputes the same reading off the built `.olean`s.
-/

namespace Tests.Guards.CapstonePathAudit

open Lean Elab Command
open Scripts.Path.CapstonePath

-- 2026-11-10 (item 469, review round 1): `FlowStackKBody`/`FlowStackKA` out, `gapTail` + `FlowStackK.withArm` in — the StreamAccum
-- reached count moves 1132/1274 → 1133/1276; every other count unmoved.
-- 2026-11-10 (item 478): StreamAccum's dead declarations deleted (41 of the census's 63) — the
--   StreamAccum population 1276 → 1237; reached 1133 unmoved (nothing deleted was on the path).
-- 2026-11-09 (item 469): `FlowArm`/`GapRead`/`FlowStackKA` and `accum_step_flow_trace` — StreamAccum constants reached 1118/1254 → 1132/1274; every other count unmoved.
-- 2026-11-14 (item 492's rebase onto item 498): the births' two lemmas on item 498's tree.
-- 2026-11-14 (item 499): streamAccum-reached 1147/1254 → 1154/1264 — KeyArm (1 + 6 constructors + rec/casesOn…) in StreamAccum, 7 reached from accum_step_block's conclusion.
-- 2026-11-17 (item 520, review round 2): positions 269 → 253 and the off / unresolved / off-honest / off-conclusion
-- readings with it — `KmSound`'s base-slot `∨ True` stamp / marker conjuncts and `flowOpen_stamp` / `flowOpen_marker` deleted.
-- 2026-11-17 (item 522): `accum_step_key_pairK` / `accum_step_key_trace` / `dispatchBlock_*` (ContentBridge §12) and
-- `scanValue_km_transport` join the walk; `KeyArm.colonQuestion.h_lead` loses its `∨ sp_prep = sp_flow` disjunct.
-- 2026-11-17 (item 524, the deletion): the StreamAccum-reached totals shrink by the three `StreamAccum` preservation lemmas
-- (`allowDirectives_update_implicitValueLine`, `ad_implicitValueLine`, `ad_docStartLine`) deleted on the owner's ruling; positions / on / off unmoved.
-- 2026-12-13 (item 647): the ON roster is the same seven (three constructor rows renumber +1 behind `dF`).  off 178 → 184,
-- unresolved 73 → 67, off-honest 90 → 107, off-unread 55 → 38, arms 228 → 259 — `PendingNodeF.mono` reads every optional field
-- of a park to rebuild it under a weaker `[206]` premise, so a field no proof read before is now read there; the read hands
-- the field on unchanged and pays nothing.  streamAccum-reached 1190/1301 → 1203/1315: the new premise lemmas.
def expectedSummary : String :=
-- Item 519: off-honest 92 → 91, off-unread 55 → 56, on 8 → 6, off 43 → 41, unrooted-arms 89 → 93, arms 238 → 237 —
-- the four flow-close `Classical.em` splits are gone (PAID from `vslot`), the open's three ladders with them; shrink-only.
-- Item 519 (review round): arms 237 → 239 (the two fallback `match`es at the `vslot` writers), off-honest 91 → 92 / off-unread 56 → 55 (`pendingBlock.h_kslotUp` read again at the open).
-- 2026-12-03 (item 561): streamAccum-reached 1152/1262 → 1153/1263 — `seed_accum`, reached through `scan_content_gives_stream_v2`.
  -- Item 602: positions 252 → 253, unresolved 67 → 68 — `accum_block_on_pendingContent.h_mapFV108`'s nested cover `∨ True` (see `OrTrueAudit`).
  -- Item 604: positions 253 → 256, unresolved 68 → 71, on the owner's word (2026-12-10) — the nested cover `∨ True` of `h_resV_land` at the three openers (see `OrTrueAudit`); reached +1 / +1 (`resume_cover_of_indicator`).
  -- Item 608: positions 256 → 258, unresolved 71 → 73, on the owner's word (2026-12-10) — the nested cover `∨ True` of `pendingProps.h_closeFEV` and of `accum_block_on_closeThenBlock.h_valFV` (see `OrTrueAudit`).
  -- Item 645: streamAccum-reached 1193/1304 → 1190/1301 — `ofList_utf8ByteSize`, `corr_isValid` and `corr_offset_le` move to `CouplingBridge.lean`.
  -- Item 655: pack-declines off 39 → 38, arms 259 → 260 — the map-value park's content step writes `pendingProps.h_closeFEV` by case on `ValueTail.openAt`; streamAccum-reached 1203/1315 → 1216/1322 — the seven `ValueTail` step lemmas, and six declarations `dash_open` reads that no capstone reached before (the dead census names them).
  -- Item 853: streamAccum-reached 1226/1344 → 1229/1347 — `dispatchContent_colon_start`, `NextIsSep.not_dispatch`, `peekAt_eq_of_corr_pair`, `nextIsSep_of_verbatimKeyColonOk` in, `NextIsSep.not_content` out; all reached.
  -- Item 823: streamAccum-reached 1218/1326 → 1226/1343 — the key carriers' lemmas (`KpSound.*`, `colonLine_of_scanValue`, `keyLive_*`, …); 8 of the 17 new constants are reached.
  -- 2026-12-23 (Lean v4.37.0): streamAccum-reached 1229/1347 → 1231/1363 — generated constants only: the release
  -- realizes `….match_N.congr_eq_K`, `eq_def` and matcher `eq_N` / `splitter` lemmas in this module that v4.36.0 did
  -- not (a declaration dump of both builds differs in no hand-written name); every position and verdict count held.
  -- Item 924: streamAccum-reached 1231/1363 → 1233/1366 — the three new lemmas
  -- (`bodyLineCrossPos?_none_of_last`, `isNodeProperty_not_isNodeBody`, `runLineCrossDanglingPos?_of_level`); 2 reached.
  "positions=258 on=7 off=184 unresolved=67 on-drop=3 on-via=0 on-relay=4 on-conclusion=0 off-honest=107 off-unread=38 off-conclusion=19 off-unreached=0 on-drop-nested=0 on-via-nested=0 on-relay-nested=0 off-honest-nested=20 nested-unresolved=67 on-by-alt: True=0 PackAlt=7 PackAltG=0 off-by-alt: True=128 PackAlt=49 PackAltG=7 pack-declines: on=5 off=38 consumed=scan_content_gives_stream_v2 streamAccum-reached=1233/1366 unrooted-arms=94 arms=260 relays=138 drop-set=8/8"

def expectedOn : List String :=
  -- Item 519: the four flow-close splits are PAID from `vslot` (shrink: `pendingContent.h_vpack` on-relay DECLINE 4 → 2).
  ["L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[10].h_vpack top ∨ PackAlt on-relay DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[14].h_kslot top ∨ PackAlt on-relay",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[11].h_kslot top ∨ PackAlt on-relay",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[10].h_vpack top ∨ PackAlt on-drop DECLINE=3",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[13].h_kslot top ∨ PackAlt on-drop",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[16].h_kslot top ∨ PackAlt on-drop",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[16].h_vpack top ∨ PackAlt on-relay"]

-- Item 508 (2026-11-14): `entryKeyPack_of_dispatch` took the `h_dead` premise after `h_preprocess`, so its
-- `h_nodeS` / `h_nodeSF` OFF rows read [31] / [32] (were [30] / [31]) — an index shift; 262 unchanged.
def expectedOff : List String :=
  -- Item 519: `FlowBaseRoutes.mk[9].vslot` off-unread DECLINE=5 (the `ofValue` arms); the closes` own declines are gone.
  ["L4YAML.Proofs.PreprocessIndentStable.IndentFloor.transport[3].h_floor top ∨ True off-unread",
   "L4YAML.Proofs.PreprocessIndentStable.IndentFloor.transport[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[6].valueF nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key top ∨ True off-unread DECLINE=1",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ True nested-unresolved DECLINE=1",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ PackAltG nested-unresolved DECLINE=1",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ True nested-unresolved DECLINE=1",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ PackAltG nested-unresolved DECLINE=1",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[9].vslot top ∨ PackAltG off-unread DECLINE=5",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[12].h_framesS top ∨ True off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[12].h_framesS nested ∨ True nested-unresolved DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[13].h_framesV top ∨ PackAlt off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[13].h_framesV nested ∨ True nested-unresolved DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[17].h_seqF top ∨ True off-honest DECLINE=9",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[20].h_ncol top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[22].h_kslot top ∨ PackAlt off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[23].h_routeE top ∨ PackAlt off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[24].h_kslotE top ∨ PackAlt off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE nested ∨ True off-honest-nested DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE nested ∨ True off-honest-nested DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[26].h_closeF top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[26].h_closeF nested ∨ True nested-unresolved DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[27].h_closeFV top ∨ PackAlt off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[27].h_closeFV nested ∨ True nested-unresolved DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[29].h_closeFEV top ∨ PackAlt off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[29].h_closeFEV nested ∨ True nested-unresolved DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[18].h_seqF top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[19].h_kslotUp top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[20].h_closeFV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[20].h_closeFV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[14].h_seqF top ∨ True off-honest DECLINE=5",
  -- Item 519 (review round): `pendingBlock.h_kslotUp` off-unread → off-honest — read again at the depth-0 open as the `vslot` writer's fallback funder.
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[15].h_kslotUp top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[16].h_closeFV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[16].h_closeFV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[12].h_expl nested ∨ PackAlt off-honest-nested",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[16].h_ncol top ∨ True off-unread DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[17].h_kslot top ∨ PackAlt off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[18].h_closeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[18].h_closeF nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[19].h_frames top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[19].h_frames nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[20].h_closeFV top ∨ PackAlt off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[20].h_closeFV nested ∨ True nested-unresolved DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[21].h_framesV top ∨ PackAlt off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[21].h_framesV nested ∨ True nested-unresolved DECLINE=2",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[23].h_seqF top ∨ True off-honest DECLINE=5",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[24].h_explUp nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[11].h_vslot nested ∨ PackAlt off-honest-nested",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[19].h_sfx top ∨ True off-honest DECLINE=10",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[20].h_mk top ∨ True off-honest DECLINE=10",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[26].h_tail139 top ∨ True off-unread DECLINE=8",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[27].h_valF top ∨ True off-honest DECLINE=9",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[27].h_valF nested ∨ True nested-unresolved DECLINE=9",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[28].h_seqF top ∨ True off-honest DECLINE=7",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[29].h_mapF top ∨ True off-honest DECLINE=7",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[30].h_pr top ∨ True off-honest DECLINE=9",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[31].h_mapFV top ∨ PackAlt off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[31].h_mapFV nested ∨ True nested-unresolved DECLINE=3",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[32].h_valFV top ∨ True off-honest DECLINE=8",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[32].h_valFV nested ∨ True nested-unresolved DECLINE=8",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[29].h_seqF_old top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[30].h_kslotUp top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[31].h_closeFV_old top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[31].h_closeFV_old nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[35].h_seqF_old top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[36].h_kslotUp top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[38].h_closeFV_old top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[38].h_closeFV_old nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[33].h_seqF168 top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[34].h_mapF109 top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[35].h_mapFV108 top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[35].h_mapFV108 nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[13].h_kslot_old top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[15].h_seqF_old top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[32].h_kslotUp_old top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[33].h_closeFV_old top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[33].h_closeFV_old nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[15].h_ncol_old top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[16].h_expl nested ∨ PackAlt off-honest-nested",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[17].h_vslot top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[18].h_kslot top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[19].h_closeF99 top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[19].h_closeF99 nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[20].h_frames99 top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[20].h_frames99 nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[21].h_closeFV108 top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[21].h_closeFV108 nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[22].h_framesV108 top ∨ PackAlt off-unread",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[22].h_framesV108 nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[39].h_seqF168 top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused[12].h_tail top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused_content[13].h_tail top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.colon_open_map[20].h_sfx_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map[21].h_nodoc_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map[22].h_mk_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map[23].h_res_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map[24].h_ref_land top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.colon_open_map[25].h_cov_in top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.colon_open_map[26].h_pr_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map[27].h_resV_land top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map[27].h_resV_land nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.colon_open_map[29].h_explUp_chainD top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[12].h_routeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[12].h_routeF nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[13].h_routeFV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[27].h_routeS top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[11].h_routeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[11].h_routeF nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[12].h_routeFV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[12].h_routeFV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[29].h_kslotD top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.compact_open_map[30].h_chainUp top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[16].h_keyctx top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[21].h_propsctx top ∨ True off-unread DECLINE=2",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[18].h_keyctx top ∨ True off-honest DECLINE=1",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[21].h_suffixctx top ∨ True off-honest DECLINE=6",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[22].h_nodocctx top ∨ True off-honest DECLINE=6",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[23].h_markerctx top ∨ True off-honest DECLINE=6",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[25].h_ref top ∨ True off-unread DECLINE=4",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[26].h_propsctx top ∨ True off-honest DECLINE=7",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[27].h_markerline top ∨ True off-honest DECLINE=7",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[8].h_cov top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[9].h_dcov top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[8].h_valF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[8].h_valF nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[11].h_nodeV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[12].h_compact top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[12].h_compact nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[13].h_ivl nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[14].h_nodeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[14].h_nodeF nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[15].h_dframes top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[15].h_dframes nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[16].h_nodeFV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[16].h_nodeFV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[17].h_dframesV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[17].h_dframesV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[18].h_cov top ∨ True off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[31].h_nodeS top ∨ True off-honest DECLINE=2",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[32].h_nodeSF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[11].h_nodeV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[12].h_compact top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[12].h_compact nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[13].h_nodeF top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[13].h_nodeF nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[14].h_dframes top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[14].h_dframes nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[15].h_nodeFV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[15].h_nodeFV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[16].h_dframesV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[16].h_dframesV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[17].h_cov top ∨ True off-unread DECLINE=1",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[27].h_ivl nested ∨ PackAlt nested-unresolved",
   "L4YAML.Proofs.StreamAccum.flowKeyHead[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ PackAltG off-honest-nested",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ PackAltG off-honest-nested",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[13].h_compact top ∨ True off-honest DECLINE=1",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[14].h_compact_pair top ∨ PackAlt off-honest DECLINE=1",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ PackAltG off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ PackAltG off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[10].h_col top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[22].h_sfx top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[23].h_nodoc top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[26].h_tail143 top ∨ True off-unread DECLINE=3",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[27].h_mapF top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[28].h_mapFV top ∨ PackAlt off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ PackAltG off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ PackAltG off-conclusion",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[23].h_sfx_land top ∨ True off-unread DECLINE=3",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[24].h_nodoc_land top ∨ True off-unread DECLINE=3",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[25].h_mk_land top ∨ True off-unread DECLINE=3",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[26].h_res_land top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[27].h_ref_land top ∨ True off-unread DECLINE=2",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[28].h_cov top ∨ True off-honest DECLINE=1",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[29].h_pr_land top ∨ True off-unread DECLINE=3",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[30].h_explUp_chain top ∨ PackAlt off-unread DECLINE=2",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[31].h_resV_land top ∨ PackAlt off-unread DECLINE=1",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[31].h_resV_land nested ∨ True nested-unresolved DECLINE=1",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[33].h_explUp_chainD top ∨ PackAlt off-unread DECLINE=2",
   "L4YAML.Proofs.StreamAccum.keyctx_of_preprocess[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[12].h_mk top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.nodocctx_of_preprocess[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.question_open_map[19].h_sfx_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.question_open_map[20].h_nodoc_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.question_open_map[21].h_mk_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.question_open_map[22].h_res_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.question_open_map[23].h_ref_land top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.question_open_map[24].h_cov_in top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.question_open_map[25].h_cov_nil top ∨ True off-unread",
   "L4YAML.Proofs.StreamAccum.question_open_map[26].h_pr_land top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.question_open_map[27].h_explUp_chain top ∨ PackAlt off-unread",
   "L4YAML.Proofs.StreamAccum.question_open_map[28].h_resV_land top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.question_open_map[28].h_resV_land nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.question_open_map[30].h_explUp_chainD top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[14].h_fS top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[14].h_fS nested ∨ True off-honest-nested",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[15].h_fV top ∨ PackAlt off-honest",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[15].h_fV nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[16].h_pay nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[16].h_pay nested ∨ True nested-unresolved",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[17].h_fQ top ∨ True off-honest DECLINE=3",
   "L4YAML.Proofs.StreamAccum.rootMapRouteF_or_refused[8].h_ref top ∨ True off-unread DECLINE=4",
   "L4YAML.Proofs.StreamAccum.rootMapRoute_or_refused[8].h_ref top ∨ True off-unread DECLINE=6",
   "L4YAML.Proofs.StreamAccum.scanValue_ok_park_facts[ret] nested ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[11].h_sfx top ∨ True off-honest",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[ret] top ∨ True off-conclusion",
   "L4YAML.Proofs.StreamAccum.topLevelFlowResumeSep_or_refused[7].h_ref top ∨ True off-unread"]

def expectedFamilies : List String :=
  [ "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent: [10].h_vpack ∨ PackAlt on-relay",
    "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent: [14].h_kslot ∨ PackAlt on-relay",
    "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock: [11].h_kslot ∨ PackAlt on-relay",
    "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock: [10].h_vpack ∨ PackAlt on-drop",
    "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock: [13].h_kslot ∨ PackAlt on-drop",
    "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent: [16].h_kslot ∨ PackAlt on-drop",
    "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent: [16].h_vpack ∨ PackAlt on-relay"
  ]

open Lean Elab Command in

/- Regression (PR #249 review): `rootOf` follows `Or.imp f g h` / `Or.imp_left f h` to the SOURCE
    disjunction `h`, and gives a partial application (a function, not a fact) no root. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let keys : Std.HashSet String := Std.HashSet.ofList ["T[0].h"]
  let ctx : Array (Option Scripts.Path.CapstonePath.Root) := #[some ("T[0].h", none)]
  let env ← Lean.getEnv
  let check (stx : Lean.Term) (want : Option String) : Lean.Elab.TermElabM Unit := do
    let e ← Lean.Elab.Term.elabTerm stx none
    let e ← Lean.instantiateMVars e
    let .lam _ _ b _ := e | throwError "regression: expected a lambda"
    let got := (Scripts.Path.CapstonePath.rootOf env keys {} ctx b).map (·.1)
    unless got == want do throwError "regression: rootOf gave {got}, wanted {want} on {e}"
  check (← `(fun (h : True ∨ True) => Or.imp id id h)) (some "T[0].h")
  check (← `(fun (h : True ∨ True) => Or.imp_left id h)) (some "T[0].h")
  check (← `(fun (h : True ∨ True) => Or.imp_right id h)) (some "T[0].h")
  check (← `(fun (h : True ∨ True) => Or.imp (fun (_ : True) => h) id)) none

run_cmd do
  let env ← getEnv
  let r := reach env roots
  let shown := shownSet r
  -- the StreamAccum conclusions the capstones consume directly
  let consumed := (roots.foldl (fun acc n => acc ++ (rawRefs env n).toList) [])
    |>.filter (fun n => (`L4YAML.Proofs.StreamAccum).isPrefixOf n) |>.eraseDups
    |>.map (fun n => (privateToUserName n).toString.drop "L4YAML.Proofs.StreamAccum.".length |>.toString)
  let positions := Tests.Guards.OrTrueAudit.expectedPositions
  let keys : Std.HashSet String := positions.foldl (fun acc l => match parsePos l with
    | some p => acc.insert s!"{p.decl}{p.site}" | none => acc) {}
  let drop : Std.HashSet Name := Std.HashSet.ofList (dropSet.filter env.contains)
  let decls := r.toArray.filter fun n => saNs.isPrefixOf n || (`L4YAML.Proofs.PreprocessIndentStable).isPrefixOf n
  let w := walkAll env drop keys decls
  let cs := classify shown positions Tests.Guards.OrTrueAudit.expectedSupply
    Tests.Guards.OrTrueAudit.expectedConsumers w.arms w.relays
  let (saR, saT) := moduleReach env r `L4YAML.Proofs.StreamAccum
  let summ := summary cs consumed saR saT w.unrooted.size ++ s!" arms={w.arms.size} relays={w.relays.size} drop-set={drop.size}/{dropSet.length}"
  let on := (cs.filter (·.cls.startsWith "on-")).map Classed.line |>.toList
  -- the residue: every row not ON, the `nested-unresolved` rows included (a third bucket, pinned too)
  let off := (cs.filter (fun c => !c.cls.startsWith "on-")).map Classed.line |>.toList
  let fams := (families cs).toList
  let show_ (xs : List String) := String.intercalate "\n" (xs.map fun x => s!"    \"{x}\",")
  let mut moved : Array String := #[]
  if summ != expectedSummary then
    moved := moved.push s!"the capstone-path SUMMARY moved.\nexpected: {expectedSummary}\ngot:      {summ}"
  if on != expectedOn then
    moved := moved.push s!"the capstone-path ON roster moved (shrink-only: a position leaves when paid / retired / moved OFF; one that appears needs the owner's word).\nexpected ({expectedOn.length}), got ({on.length}):\n{show_ on}"
  if off != expectedOff then
    moved := moved.push s!"the capstone-path OFF residue moved.\nexpected ({expectedOff.length}), got ({off.length}):\n{show_ off}"
  if fams != expectedFamilies then
    moved := moved.push s!"the capstone-path FAMILIES moved.\nexpected ({expectedFamilies.length}), got ({fams.length}):\n{show_ fams}"
  unless moved.isEmpty do
    throwError (String.intercalate "\n\n" moved.toList)

end Tests.Guards.CapstonePathAudit
