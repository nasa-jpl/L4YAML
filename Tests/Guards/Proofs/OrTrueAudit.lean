/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.RelaySupplyCensus

/-!
# The `∨ True` audit (DOCS item 395)

The owner's directive on item 394: *fix all `∨ True` — I do not want to carry any such
risk.*  A statement of the shape `P ∨ True` is unfalsifiable at the type: `Or.inr trivial`
proves it, so a green build says nothing about `P`, and only the censuses' pins keep the
informative side honest.  `PackAlt sc` and `PackAltG g` are `True` by definition (item 311),
so `∨ PackAlt …` is the same shape under a name.

This guard is the roster the retirement lane works from.  It is read off the environment,
not off a grep:

* **positions** — every `∨` whose right alternative is `True` / `PackAlt _` / `PackAltG _`
  in the TYPE of any authored constant of any `L4YAML.*` module (a lemma's binder or
  conclusion, a constructor's field, a `Prop` definition's body), keyed by declaration and
  binder; `top` when the binder's own type is the disjunction, `nested` when it sits inside
  a binder's statement;
* **supply** — for every `top` position declared in `StreamAccum`, what the module's own
  applications put there, read through `RelaySupplyCensus.edges` (`PAY` / `DECLINE` /
  `RELAY` / `VIA` / `FIELD` / `SPLIT`): `paid` when at least one `PAY` reaches it,
  `relayed` when only relays and splits do, `declined-only` when every edge is an
  `Or.inr`, `never-supplied` when no application in the module fills it;
* **writers** — every declaration whose value writes `Or.inr trivial` (or `Or.inr True.intro`),
  with the count.

Every pin is **shrink-only**: a retirement item re-pins a position DOWN with its
disposition (paid, refuted, restated); a position that appears needs the owner's word
in the item that adds it.
-/

namespace Tests.Guards.OrTrueAudit

open Lean Elab Command Meta
open L4YAML.Tests.Guards.RelaySupplyCensus (edges Edge isMechanism ns)

/-- The vacuous alternatives, by name. -/
def altOf (e : Expr) : Option String :=
  if e.isAppOfArity ``Or 2 then
    let r := e.getArg! 1
    if r.isConstOf ``True then some "True"
    else if r.isAppOf ``L4YAML.Proofs.StreamAccum.PackAlt then some "PackAlt"
    else if r.isAppOf ``L4YAML.Proofs.StreamAccum.PackAltG then some "PackAltG"
    else none
  else none

structure Pos where
  decl : String
  site : String
  kind : String
  alt : String
  module : String
deriving Inhabited

def shown (n : Name) : String :=
  let n := n.eraseMacroScopes
  if n.isAnonymous then "_" else n.toString

/-- Every vacuous `∨` INSIDE a statement. -/
partial def walkNested (decl site modName : String) : Expr → StateT (Array Pos) MetaM Unit
  | e => do
    let e := e.consumeMData
    match e with
    | .forallE n t b bi => do
        walkNested decl site modName t
        withLocalDecl n bi t fun x => walkNested decl site modName (b.instantiate1 x)
    | .lam n t b bi => do
        walkNested decl site modName t
        withLocalDecl n bi t fun x => walkNested decl site modName (b.instantiate1 x)
    | .letE _ t v b _ => do
        walkNested decl site modName t; walkNested decl site modName v; walkNested decl site modName b
    | .proj _ _ s => walkNested decl site modName s
    | .app .. => do
        if let some a := altOf e then
          modify (·.push { decl, site, kind := "nested", alt := a, module := modName })
        e.withApp fun f args => do
          if f.isLambda then walkNested decl site modName f
          for a in args do walkNested decl site modName a
    | _ => pure ()

/-- The leading binders of a type are its FIELDS (ordinal + name); the rest is `[ret]`. -/
partial def walkFields (decl modName : String) (i : Nat) : Expr → StateT (Array Pos) MetaM Unit
  | e => do
    let e := e.consumeMData
    match e with
    | .forallE n t b bi => do
        let site := s!"[{i}].{shown n}"
        match altOf t with
        | some a =>
            modify (·.push { decl, site, kind := "top", alt := a, module := modName })
            walkNested decl site modName (t.getArg! 0)
        | none => walkNested decl site modName t
        withLocalDecl n bi t fun x => walkFields decl modName (i + 1) (b.instantiate1 x)
    | _ =>
        match altOf e with
        | some a =>
            modify (·.push { decl, site := "[ret]", kind := "top", alt := a, module := modName })
            walkNested decl "[ret]" modName (e.getArg! 0)
        | none => walkNested decl "[ret]" modName e

def isGenerated (n : Name) : Bool :=
  match n with
  | .str _ s => s ∈ ["below", "ibelow", "brecOn", "binductionOn", "casesOn", "recOn",
      "noConfusion", "noConfusionType", "inj", "injEq", "sizeOf_spec", "ctorIdx", "ctorElim",
      "mk.injEq", "mk.inj", "mk.sizeOf_spec"] || s.startsWith "match_" || s.startsWith "proof_"
      || s.startsWith "_eq_" || s.startsWith "eq_" || s.startsWith "_unfold" || s.startsWith "_sunfold"
  | _ => false

/-- The authored constants of the `L4YAML.*` modules, with their module. -/
def authored : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  let mut out : Array (Name × Name) := #[]
  for (nm, ci) in env.constants.toList do
    let un := Lean.privateToUserName nm
    if un.isInternal || un.isInternalDetail || isGenerated un then continue
    let some m := (env.getModuleIdxFor? nm).map (env.header.moduleNames[·.toNat]!) | continue
    unless (`L4YAML).isPrefixOf m do continue
    if env.isProjectionFn nm || isMechanism env nm then continue
    match ci with
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => continue
    | _ => pure ()
    if isAuxRecursor env nm || isNoConfusion env nm then continue
    out := out.push (nm, m)
  return out.qsort (fun a b => a.1.toString < b.1.toString)

def positionsOf (nm m : Name) : MetaM (Array Pos) := do
  let env ← getEnv
  let some ci := env.find? nm | return #[]
  let decl := (Lean.privateToUserName nm).toString
  let (_, rows) ← (do
    walkFields decl m.toString 0 ci.type
    match ci with
    | .inductInfo ind =>
        for ctor in ind.ctors do
          let some cci := env.find? ctor | continue
          forallBoundedTelescope cci.type (some ind.numParams) fun _ body =>
            walkFields s!"{decl}.{ctor.getString!}" m.toString ind.numParams body
    | .defnInfo d =>
        if ← forallTelescopeReducing d.type fun _ b => pure b.isProp then
          forallTelescope d.type fun xs _ => do
            let body := (d.value.beta xs).headBeta
            walkNested decl "body" m.toString body
    | _ => pure ()).run #[]
  return rows

/-- `Or.inr trivial` / `Or.inr True.intro` written in a value — each DISTINCT subterm visited
    once (proof terms are DAGs; an uncached walk is exponential on them). -/
partial def inrTrivialGo (e : Expr) : StateM (Std.HashSet Expr × Nat) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, n) => (seen.insert e, n)
  match e with
  | .app .. =>
      let hd := e.getAppFn
      let args := e.getAppArgs
      if hd.isConstOf ``Or.inr && args.size == 3 &&
          (args[2]!.isConstOf ``trivial || args[2]!.isConstOf ``True.intro) then
        modify fun (seen, n) => (seen, n + 1)
      inrTrivialGo hd
      for a in args do inrTrivialGo a
  | .lam _ t b _ => do inrTrivialGo t; inrTrivialGo b
  | .forallE _ t b _ => do inrTrivialGo t; inrTrivialGo b
  | .letE _ t v b _ => do inrTrivialGo t; inrTrivialGo v; inrTrivialGo b
  | .mdata _ e => inrTrivialGo e
  | .proj _ _ e => inrTrivialGo e
  | _ => pure ()

def inrTrivial (e : Expr) : Nat := ((inrTrivialGo e).run ({}, 0)).2.2

/-- How a declaration's OWN value uses its binder `i` — the downward side of a position.
    `cased`: the binder is an argument of `Or.casesOn` / `Or.elim` / `Or.rec` / `Or.imp` /
    `Or.resolve_left` / `Or.resolve_right` or of a matcher (the disjunction is inspected there);
    `passed`: an argument of any other application, a `have`'s value, a bare occurrence (handed
    on).  Keyed `(subterm, depth)` so a shared open subterm is read once per binding depth. -/
partial def usesGo (env : Environment) (n : Nat) (extra : Nat) (e : Expr) :
    StateM (Std.HashSet (Expr × Nat) × Std.HashMap Nat (Nat × Nat)) Unit := do
  if (← get).1.contains (e, extra) then return
  modify fun (seen, m) => (seen.insert (e, extra), m)
  let topIdx? (x : Expr) : Option Nat :=
    match x.consumeMData with
    | .bvar k => if k ≥ extra && k - extra < n then some (n - 1 - (k - extra)) else none
    | _ => none
  let record (i : Nat) (cased : Bool) : StateM (Std.HashSet (Expr × Nat) × Std.HashMap Nat (Nat × Nat)) Unit :=
    modify fun (seen, m) =>
      let (c, pa) := m.getD i (0, 0)
      (seen, m.insert i (if cased then (c + 1, pa) else (c, pa + 1)))
  match e with
  | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let casing := match f with
        | .const c _ => c == ``Or.casesOn || c == ``Or.elim || c == ``Or.rec || c == ``Or.imp
            || c == ``Or.resolve_left || c == ``Or.resolve_right || isMechanism env c
        | _ => false
      for a in args do
        match topIdx? a with
        | some i => record i casing
        | none => usesGo env n extra a
      match topIdx? f with
      | some i => record i false
      | none => usesGo env n extra f
  | .lam _ t b _ => do usesGo env n extra t; usesGo env n (extra + 1) b
  | .forallE _ t b _ => do usesGo env n extra t; usesGo env n (extra + 1) b
  | .letE _ t v b _ => do
      usesGo env n extra t
      match topIdx? v with
      | some i => record i false
      | none => usesGo env n extra v
      usesGo env n (extra + 1) b
  | .mdata _ e => usesGo env n extra e
  | .proj _ _ e =>
      match topIdx? e with
      | some i => record i false
      | none => usesGo env n extra e
  | .bvar _ =>
      match topIdx? e with
      | some i => record i false
      | none => pure ()
  | _ => pure ()

/-- `(cased, passed)` per top binder of `nm`, or `none` when the value has fewer leading
    lambdas than the type has binders (unreadable, as `RelaySupplyCensus` skips it). -/
def usesOf (env : Environment) (nm : Name) : Option (Std.HashMap Nat (Nat × Nat)) := do
  let ci ← env.find? nm
  let v ← ci.value? (allowOpaque := true)
  let n := Id.run do
    let mut t := ci.type; let mut i := 0
    repeat match t with
      | .forallE _ _ b _ => i := i + 1; t := b
      | _ => break
    return i
  let mut body := v
  for _ in [0:n] do
    match body with
    | .lam _ _ b _ => body := b
    | _ => none
  some ((usesGo env n 0 body).run ({}, {})).2.2

def posLine (p : Pos) : String := s!"{p.decl}{p.site} {p.kind} ∨ {p.alt}"

/-! ## The pins -/

-- 2026-10-29 (item 395): the first reading, pinned as the roster the retirement lane works from.
-- 2026-10-29 (item 396): 272 → 266 positions (flowOpen_floor_at_prep deleted: 1 never-supplied + its conclusion; content_dispatch_after_close's four declined-and-uninspected contexts restated away); writers 42 → 41, Or.inr trivial 514 → 505.
-- 2026-10-30 (item 405): ONE new position, on the owner's word — the ruling "405 a" (2026-10-30, verbatim) gave `pendingMapValue.h_explUp` a `∨ PackAlt sc` arm so the three STARVED empty-chain births of item 404 DECLINE instead of fabricating a domain (positions 266 → 267, nested +1, PackAlt +1); nine `Or.inr trivial` writes are the ladder's declines (inrTrivial 500 → 509): `compact_open_map`, `question_open_map` (declined upstream), `accum_block_on_closeThenBlock` ×4 (compact fill with `hkvUp` declined; resume branch without `hkvUp`, and `h_resKslot` ×2), the three `h_kslotE_k` content relays.
-- 2026-10-30 (item 408): inrTrivial=511 → inrTrivial=513 — the flow key faces restated on the
-- projection `markedCols`: four fabricated births DECLINE (`Or.inr trivial` writers into `PackAltG`/`PackAlt`
-- positions), none paid; positions unchanged.
-- 2026-11-14 (item 500): inrTrivial=485 → 483 — the entry producers' dead `if hlt : n < w` splits on the nested
-- branch deleted (`hnw : n + 1 ≤ w` decides them); two of the three deleted `else Or.inr trivial` arms were audit
-- writers (entryKeyPack ×14 → 13, entryPropsKeyPack ×7 → 6); positions unchanged.
-- 2026-11-17 (item 520, review round 2): positions 269 → 253 (−16: `KmSound` body ×2, `back_col` ×2, `push` ×2,
-- `km_push_at_open` ×2, `close_col_of_base` ×2, `flowKeyPack_of_close.h_base` ×2, `flowOpen_stamp` / `flowOpen_marker` ×4),
-- inrTrivial 484 → 460, writers 39 → 37, paid 26 → 24, conclusions 11 → 9, spent 104 → 102 — the base slot's stamp /
-- marker `∨ True` conjuncts deleted; the close decides both on its own state.
-- 2026-12-10 (item 608): positions 256 → 258 (nested +2, True +2), on the owner's word (2026-12-10) — the cover conjunct of the park field
-- `pendingProps.h_closeFEV` and of `accum_block_on_closeThenBlock.h_valFV`, each in its source's `∨ True` shape; inrTrivial falls
-- 447 → 444 (`accum_content_pending` ×74 → ×71: the three `h_closeFEV_k` folds relay; `accum_block_on_closeThenBlock` stays ×26, one relay and one decline on the slot branch).
-- The saved-key argument changes the elaborated term in accum_block_pending (45 → 41).
-- No position, supply class or consumer class changed.
-- 2026-11-26 (actual marked-column correspondence):
-- Both document-marker supplies now prove coverage of the actual empty domain. The stronger helper still has one direct decline.
def expectedSummary : String :=
-- Item 519: inrTrivial 497 → 495 — the two flow-close `h_vpack` `Or.inr trivial` arms are PAID from `vslot`
-- (the `h_framesV` arms keep their `[]` cover decline); shrink-only.
-- Item 519 (review round): inrTrivial 495 → 496, see the writers' row for `accum_flow_open_depth0`.
-- Item 599: inrTrivial 458 → 451 — ten dropped covers relayed (`accum_content_on_pendingBlock_indented` 28 → 24, `accum_block_on_pendingBlock` 24 → 22, `accum_content_pending` 75 → 74); shrink-only.
-- Item 592: inrTrivial 458 → 461, on the owner's word (2026-12-09) — four writes of `accum_block_pending` counted apart by binder depth (`pendingProps` has one more field), no new type; one decline of `accum_block_on_pendingBlockContent` gone.
  -- Item 602: positions 252 → 253, on the owner's word (2026-12-10) — `accum_block_on_pendingContent.h_mapFV108` states the cover it relays, in its source's `∨ True` shape; inrTrivial 451 → 449 (its two writes relay).
  -- Item 604: positions 253 → 256, on the owner's word (2026-12-10) — `h_resV_land` of `colon_open_map`, `question_open_map` and `indicator_open_map` states the cover it relays, in its source's `∨ True` shape; inrTrivial 449 → 447 (one write each in the first two is now a relay).
  "positions=258 top=162 nested=96 True=183 PackAlt=66 PackAltG=9 modules=2 supply: paid=29 relayed=114 declined-only=0 never-supplied=0 unresolved=8 conclusions=9 consumers: spent=102 relayed=13 unused=0 unreadable=36 writers=37 inrTrivial=440"

-- Item 508 (2026-11-14): `entryKeyPack_of_dispatch` took the `h_dead` premise after `h_preprocess`,
-- so its `h_nodeS` / `h_nodeSF` positions read [31] / [32] (were [30] / [31]) — an index shift, not a
-- new position; 269 unchanged.
-- 2026-11-17 (item 520, review round 2): `KmSound`'s base-slot stamp / marker `∨ True` conjuncts deleted (decided at
-- `flowKeyPack_of_close` on the close state); `flowOpen_stamp` / `flowOpen_marker` deleted.
def expectedPositions : List String :=
  ["L4YAML.Proofs.PreprocessIndentStable.IndentFloor.transport[3].h_floor top ∨ True",
   "L4YAML.Proofs.PreprocessIndentStable.IndentFloor.transport[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[6].valueF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key top ∨ True",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ True",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ True",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[9].vslot top ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ImplicitKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[10].h_vpack top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[12].h_framesS top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[12].h_framesS nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[13].h_framesV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[13].h_framesV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[17].h_seqF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[20].h_ncol top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[22].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[23].h_routeE top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[24].h_kslotE top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[26].h_closeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[26].h_closeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[27].h_closeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[27].h_closeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[29].h_closeFEV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[29].h_closeFEV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[14].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[18].h_seqF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[19].h_kslotUp top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[20].h_closeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[20].h_closeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[11].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[14].h_seqF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[15].h_kslotUp top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[16].h_closeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[16].h_closeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[12].h_expl nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[16].h_ncol top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[17].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[18].h_closeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[18].h_closeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[19].h_frames top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[19].h_frames nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[20].h_closeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[20].h_closeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[21].h_framesV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[21].h_framesV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[23].h_seqF top ∨ True",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[24].h_explUp nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.PropsKeyPackbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.ResumeKeyCtxbody nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[10].h_vpack top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[11].h_vslot nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[19].h_sfx top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[20].h_mk top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[26].h_tail139 top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[27].h_valF top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[27].h_valF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[28].h_seqF top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[29].h_mapF top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[30].h_pr top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[31].h_mapFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[31].h_mapFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[32].h_valFV top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[32].h_valFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[13].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[29].h_seqF_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[30].h_kslotUp top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[31].h_closeFV_old top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[31].h_closeFV_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[16].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[35].h_seqF_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[36].h_kslotUp top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[38].h_closeFV_old top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[38].h_closeFV_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[16].h_vpack top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[33].h_seqF168 top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[34].h_mapF109 top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[35].h_mapFV108 top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[35].h_mapFV108 nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[13].h_kslot_old top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[15].h_seqF_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[32].h_kslotUp_old top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[33].h_closeFV_old top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[33].h_closeFV_old nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[15].h_ncol_old top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[16].h_expl nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[17].h_vslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[18].h_kslot top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[19].h_closeF99 top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[19].h_closeF99 nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[20].h_frames99 top ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[20].h_frames99 nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[21].h_closeFV108 top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[21].h_closeFV108 nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[22].h_framesV108 top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[22].h_framesV108 nested ∨ True",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[39].h_seqF168 top ∨ True",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused[12].h_tail top ∨ True",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused_content[13].h_tail top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[20].h_sfx_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[21].h_nodoc_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[22].h_mk_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[23].h_res_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[24].h_ref_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[25].h_cov_in top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[26].h_pr_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[27].h_resV_land top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.colon_open_map[27].h_resV_land nested ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map[29].h_explUp_chainD top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[12].h_routeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[12].h_routeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[13].h_routeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[27].h_routeS top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[11].h_routeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[11].h_routeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[12].h_routeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[12].h_routeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[29].h_kslotD top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.compact_open_map[30].h_chainUp top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[16].h_keyctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[21].h_propsctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[18].h_keyctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[21].h_suffixctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[22].h_nodocctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[23].h_markerctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[25].h_ref top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[26].h_propsctx top ∨ True",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[27].h_markerline top ∨ True",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[8].h_cov top ∨ True",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[9].h_dcov top ∨ True",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[8].h_valF top ∨ True",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[8].h_valF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[11].h_nodeV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[12].h_compact top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[12].h_compact nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[13].h_ivl nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[14].h_nodeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[14].h_nodeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[15].h_dframes top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[15].h_dframes nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[16].h_nodeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[16].h_nodeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[17].h_dframesV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[17].h_dframesV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[18].h_cov top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[31].h_nodeS top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[32].h_nodeSF top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[11].h_nodeV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[12].h_compact top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[12].h_compact nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[13].h_nodeF top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[13].h_nodeF nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[14].h_dframes top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[14].h_dframes nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[15].h_nodeFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[15].h_nodeFV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[16].h_dframesV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[16].h_dframesV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[17].h_cov top ∨ True",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[27].h_ivl nested ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.flowKeyHead[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[13].h_compact top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[14].h_compact_pair top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[10].h_col top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[22].h_sfx top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[23].h_nodoc top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[26].h_tail143 top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[27].h_mapF top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[28].h_mapFV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ True",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] nested ∨ PackAltG",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[23].h_sfx_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[24].h_nodoc_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[25].h_mk_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[26].h_res_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[27].h_ref_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[28].h_cov top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[29].h_pr_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[30].h_explUp_chain top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[31].h_resV_land top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[31].h_resV_land nested ∨ True",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[33].h_explUp_chainD top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.keyctx_of_preprocess[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[12].h_mk top ∨ True",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.nodocctx_of_preprocess[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[19].h_sfx_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[20].h_nodoc_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[21].h_mk_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[22].h_res_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[23].h_ref_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[24].h_cov_in top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[25].h_cov_nil top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[26].h_pr_land top ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[27].h_explUp_chain top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.question_open_map[28].h_resV_land top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.question_open_map[28].h_resV_land nested ∨ True",
   "L4YAML.Proofs.StreamAccum.question_open_map[30].h_explUp_chainD top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[14].h_fS top ∨ True",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[14].h_fS nested ∨ True",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[15].h_fV top ∨ PackAlt",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[15].h_fV nested ∨ True",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[16].h_pay nested ∨ True",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[16].h_pay nested ∨ True",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[17].h_fQ top ∨ True",
   "L4YAML.Proofs.StreamAccum.rootMapRouteF_or_refused[8].h_ref top ∨ True",
   "L4YAML.Proofs.StreamAccum.rootMapRoute_or_refused[8].h_ref top ∨ True",
   "L4YAML.Proofs.StreamAccum.scanValue_ok_park_facts[ret] nested ∨ True",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[11].h_sfx top ∨ True",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[ret] top ∨ True",
   "L4YAML.Proofs.StreamAccum.topLevelFlowResumeSep_or_refused[7].h_ref top ∨ True"]

-- 2026-10-30 (item 408): `flowKeyRoute_of_open[13].h_compact_pair` [DECLINE=1 SPLIT=2] → [DECLINE=2 SPLIT=1] — the
-- `pendingMapValue` arm's fabricated singleton pair DECLINES under the projection face (the `-` arm still splits).
-- 2026-11-17 (item 520, review round 2): `KmSound`'s base-slot stamp / marker `∨ True` conjuncts deleted (decided at
-- `flowKeyPack_of_close` on the close state); `flowOpen_stamp` / `flowOpen_marker` deleted.
def expectedSupply : List String :=
  ["L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key relayed [DECLINE=1 SPLIT=1 VIA=6]",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[9].vslot relayed [DECLINE=5 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[10].h_vpack relayed [DECLINE=2 SPLIT=8 VIA=3]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[12].h_framesS relayed [DECLINE=2 SPLIT=9 VIA=2]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[13].h_framesV relayed [DECLINE=2 SPLIT=11]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[17].h_seqF relayed [DECLINE=9 SPLIT=4]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[20].h_ncol paid [FIELD=3 PAY=3 RELAY=1]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[22].h_kslot relayed [DECLINE=2 FIELD=2 RELAY=1 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[23].h_routeE paid [DECLINE=3 FIELD=2 PAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[24].h_kslotE relayed [DECLINE=3 FIELD=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE relayed [DECLINE=3 FIELD=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[26].h_closeF relayed [DECLINE=3 FIELD=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[27].h_closeFV relayed [DECLINE=3 FIELD=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[29].h_closeFEV relayed [DECLINE=2 FIELD=2 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[14].h_kslot relayed [SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF relayed [SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[18].h_seqF relayed [DECLINE=3 SPLIT=4]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[19].h_kslotUp relayed [SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[20].h_closeFV relayed [SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[11].h_kslot paid [PAY=1 SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF paid [PAY=5 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[14].h_seqF paid [DECLINE=5 PAY=2 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[15].h_kslotUp paid [PAY=1 SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[16].h_closeFV paid [PAY=1 SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[16].h_ncol paid [DECLINE=2 FIELD=1 PAY=4]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[17].h_kslot relayed [DECLINE=2 SPLIT=5]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[18].h_closeF paid [PAY=4 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[19].h_frames paid [PAY=4 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[20].h_closeFV relayed [DECLINE=2 SPLIT=5]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[21].h_framesV relayed [DECLINE=2 SPLIT=5]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[23].h_seqF relayed [DECLINE=5 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[10].h_vpack paid [DECLINE=1 PAY=2 RELAY=1 SPLIT=7]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[19].h_sfx paid [DECLINE=10 PAY=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[20].h_mk paid [DECLINE=10 PAY=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[26].h_tail139 paid [DECLINE=8 PAY=3]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[27].h_valF relayed [DECLINE=9 FIELD=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[28].h_seqF relayed [DECLINE=7 RELAY=4]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[29].h_mapF relayed [DECLINE=7 FIELD=2 RELAY=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[30].h_pr relayed [DECLINE=9 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[31].h_mapFV relayed [DECLINE=3 FIELD=4 RELAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[32].h_valFV relayed [DECLINE=8 FIELD=2 RELAY=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[13].h_kslot relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[29].h_seqF_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[30].h_kslotUp relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[31].h_closeFV_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[16].h_kslot relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[35].h_seqF_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[36].h_kslotUp relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[38].h_closeFV_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[16].h_vpack relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[33].h_seqF168 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[34].h_mapF109 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[35].h_mapFV108 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[13].h_kslot_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[15].h_seqF_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[32].h_kslotUp_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[33].h_closeFV_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[15].h_ncol_old relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[17].h_vslot relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[18].h_kslot relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[19].h_closeF99 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[20].h_frames99 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[21].h_closeFV108 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[22].h_framesV108 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[39].h_seqF168 relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused[12].h_tail relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused_content[13].h_tail unresolved [LOCAL(h_tail139)=2]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[20].h_sfx_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[21].h_nodoc_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[22].h_mk_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[23].h_res_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[24].h_ref_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[25].h_cov_in relayed [SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[26].h_pr_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[27].h_resV_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[29].h_explUp_chainD relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[12].h_routeF relayed [SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[27].h_routeS relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[11].h_routeF relayed [SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[12].h_routeFV relayed [SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[29].h_kslotD relayed [FIELD=1]",
   "L4YAML.Proofs.StreamAccum.compact_open_map[30].h_chainUp relayed [SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[16].h_keyctx paid [PAY=2 VIA=1]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[21].h_propsctx relayed [DECLINE=2 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[18].h_keyctx relayed [DECLINE=1 RELAY=1 VIA=6]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[21].h_suffixctx relayed [DECLINE=6 VIA=2]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[22].h_nodocctx relayed [DECLINE=6 VIA=2]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[23].h_markerctx relayed [DECLINE=6 VIA=2]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[25].h_ref unresolved [DECLINE=4 LOCAL(h_tail139)=4]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[26].h_propsctx relayed [DECLINE=7 RELAY=1]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[27].h_markerline paid [DECLINE=7 PAY=1]",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[8].h_cov relayed [RELAY=4]",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[9].h_dcov relayed [FIELD=2 LOCAL(h_cv)=2]",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[8].h_valF relayed [RELAY=2]",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[11].h_nodeV relayed [RELAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[12].h_compact paid [PAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[14].h_nodeF relayed [SPLIT=4]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[15].h_dframes relayed [RELAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[16].h_nodeFV relayed [RELAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[17].h_dframesV relayed [RELAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[18].h_cov paid [DECLINE=2 PAY=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[31].h_nodeS paid [DECLINE=2 PAY=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[32].h_nodeSF paid [PAY=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[11].h_nodeV relayed [RELAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[12].h_compact paid [PAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[13].h_nodeF relayed [SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[14].h_dframes relayed [RELAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[15].h_nodeFV relayed [RELAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[16].h_dframesV relayed [RELAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[17].h_cov paid [DECLINE=1 PAY=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyHead[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key relayed [VIA=2]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[13].h_compact paid [DECLINE=1 FIELD=1 PAY=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[14].h_compact_pair relayed [DECLINE=1 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[10].h_col paid [DECLINE=3 PAY=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[22].h_sfx unresolved [DECLINE=3 LOCAL(h_sfx)=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[23].h_nodoc paid [DECLINE=3 PAY=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[26].h_tail143 unresolved [DECLINE=3 LOCAL(h_tail143)=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[27].h_mapF unresolved [DECLINE=3 LOCAL(h_mapF176)=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[28].h_mapFV relayed [DECLINE=3 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[23].h_sfx_land relayed [DECLINE=3 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[24].h_nodoc_land paid [DECLINE=3 PAY=1]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[25].h_mk_land relayed [DECLINE=3 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[26].h_res_land paid [PAY=1 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[27].h_ref_land paid [DECLINE=2 PAY=1 RELAY=1]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[28].h_cov relayed [DECLINE=1 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[29].h_pr_land relayed [DECLINE=3 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[30].h_explUp_chain relayed [DECLINE=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[31].h_resV_land relayed [DECLINE=1 SPLIT=3]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[33].h_explUp_chainD relayed [DECLINE=2 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.keyctx_of_preprocess[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[12].h_mk paid [PAY=2]",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.nodocctx_of_preprocess[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.question_open_map[19].h_sfx_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[20].h_nodoc_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[21].h_mk_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[22].h_res_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[23].h_ref_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[24].h_cov_in relayed [SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[25].h_cov_nil relayed [SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[26].h_pr_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[27].h_explUp_chain relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[28].h_resV_land relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[30].h_explUp_chainD relayed [RELAY=1]",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[14].h_fS relayed [LOCAL(h_fS)=4 RELAY=1 SPLIT=2]",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[15].h_fV relayed [FIELD=1 LOCAL(h_fV)=4 RELAY=1 SPLIT=1]",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[17].h_fQ unresolved [DECLINE=3 LOCAL(h_fQ)=4]",
   "L4YAML.Proofs.StreamAccum.rootMapRouteF_or_refused[8].h_ref relayed [DECLINE=4 RELAY=5]",
   "L4YAML.Proofs.StreamAccum.rootMapRoute_or_refused[8].h_ref relayed [DECLINE=6 RELAY=5]",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[11].h_sfx unresolved [LOCAL(h_sfx)=2]",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[ret] conclusion",
   "L4YAML.Proofs.StreamAccum.topLevelFlowResumeSep_or_refused[7].h_ref unresolved [LOCAL(h_tail143)=1]"]

/-- The ceilings: a mechanical shrink-only, independent of the equality pins below.  Raising
    one needs the owner's word in the item that does it. -/
-- 2026-10-29 (item 396): lowered with the first retirements (flowOpen_floor_at_prep deleted,
-- content_dispatch_after_close's four contexts restated).
-- 2026-10-30 (item 405): raised on the owner's word (ruling "405 a": the `h_explUp` PackAlt arm) — see `expectedSummary`.
-- 2026-10-31 (item 412): TWO new positions on the owner's word — item 411's (α) ruling, taken by default on a
-- quiet merge of #185 — `pendingMapValue.h_expl`'s `?` disjunct carries the chain ONE FRAME UP over the park's own
-- entry with a `∨ PackAlt sc` alternative (the field and the consumer lemma's premise copy of it); 267 → 269.
-- 2026-10-31 (item 413): ONE new position on the owner's word — his ruling "(ii)" (fold 413 into #186) was taken
-- after the predicted 267 → 270 was put to him: `compact_open_map[30].h_chainUp`, the RELAY parameter carrying the `-` /
-- slot park's chain one frame up (`∨ PackAlt sc`) to the opener's supply; no write is added (the declined half is relayed,
-- the opener's existing re-decline stays).  `positions` cannot fall while `PackAlt` is `True` — item 414 makes it informative.
-- Item 417 (2026-10-23): 270 → 271 — `colon_open_map[28].h_explUp_chainD`, the RELAY parameter carrying the `?` park's
-- entry chain into the `:` opener (413's class); P3 predicted 271 before the reading; put to the owner in the PR.
-- Item 422 (2026-11-02): 271 → 269 by RETIREMENT, not a new position — `colon_open_map_explicit[21].h_outer` and
-- `compact_open_map[29].h_outer` carry the decided ARMED fact `∃ x ∈ markedCols s_prep, x ≠ k` ((γ′), owner's word "A’’"
-- read against the producers: every write already held the key fact).  `True` 195 → 193; `inrTrivial` 500 → 486 — the 11
-- `Or.inr trivial` at the five producer writes and the 3 at the openers' `h_ref` relays are gone.  The ceiling stays 271.
-- Item 438 (2026-11-06): positions UNCHANGED at 269, `inrTrivial` 486 → 485 — the (χ-seqtop-refused) pay restated the `∨ True` of
-- two PROOF-BODY statements (`content_dispatch_routed`'s locals `h_buildP` / `h_build`, their `h_resF` premise → `∨ (ExplicitValueRefused
-- s_prep ∨ SeqTopKey s_prep)`), which this roster does not see (it reads the TYPES of authored constants); the raw `∨ True` count of
-- `StreamAccum.lean` fell 259 → 257, and the one `Or.inr trivial` writer of that premise now writes `Or.inr (Or.inr h_seq)`.
def ceilingPositions : Nat := 271
-- 2026-10-30 (item 405, Rule 8 fix): two more `Or.inr trivial` writers (509 → 511) — the two head consumers of the `?`-park chain
-- (`flowKeyRoute_of_open`'s compact pair, the props park's entry-level pack) split on the projection `markedCols sc` and DECLINE at the
-- markless list (never a `?` park, unprovable at the face); positions and supply classes unchanged.
-- 2026-10-30 (item 408): two more `Or.inr trivial` writers (511 → 513) — the flow key faces on the projection
-- `markedCols` DECLINE two births that fabricated a chain: `flowKeyRoute_of_root`'s resumed-landing pair (one route
-- for `nv` cannot fund every marked column) and `accum_flow_open_depth0`'s props pair (`PropsKeyPack`'s `∃ ns` is
-- undomained until item 409 domains the packs). Both are PACK-family declines the census schedules for payment.
-- 2026-10-31 (item 412): 513 → 514 — the two new declines (compact_open_map's STARVED supply, question_open_map's
-- re-decline of an upstream-declined chain) write; the consumer's four retired cover arms were PACK declines, not
-- `Or.inr trivial` writes, so its ×32 stands (roster below).
def ceilingWrites : Nat := 514

-- 2026-11-17 (item 520, review round 2): `KmSound`'s base-slot stamp / marker `∨ True` conjuncts deleted (decided at
-- `flowKeyPack_of_close` on the close state); `flowOpen_stamp` / `flowOpen_marker` deleted.
def expectedConsumers : List String :=
  ["L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[8].key unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.mk[9].vslot unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[10].h_vpack unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[12].h_framesS unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[13].h_framesV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingContent[17].h_seqF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[20].h_ncol unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[22].h_kslot unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[23].h_routeE unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[24].h_kslotE unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[25].h_closeFE unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[26].h_closeF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[27].h_closeFV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingProps[29].h_closeFEV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[14].h_kslot unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[15].h_closeF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[18].h_seqF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[19].h_kslotUp unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlockContent[20].h_closeFV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[11].h_kslot unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[12].h_closeF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[14].h_seqF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[15].h_kslotUp unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingBlock[16].h_closeFV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[16].h_ncol unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[17].h_kslot unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[18].h_closeF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[19].h_frames unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[20].h_closeFV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[21].h_framesV unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.PendingNodeF.pendingMapValue[23].h_seqF unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[10].h_vpack spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[19].h_sfx spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[20].h_mk spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[26].h_tail139 spent [cased=1 passed=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[27].h_valF spent [cased=2 passed=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[28].h_seqF spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[29].h_mapF spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[30].h_pr spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[31].h_mapFV spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock[32].h_valFV spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[13].h_kslot spent [cased=7 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[29].h_seqF_old spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[30].h_kslotUp spent [cased=6 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[31].h_closeFV_old spent [cased=7 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock[32].h_closeF_old spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[16].h_kslot spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[35].h_seqF_old spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[36].h_kslotUp spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[37].h_closeF_old spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent[38].h_closeFV_old spent [cased=4 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[16].h_vpack relayed [cased=0 passed=1]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[33].h_seqF168 spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[34].h_mapF109 relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent[35].h_mapFV108 spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[13].h_kslot_old spent [cased=11 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[14].h_closeF_old spent [cased=11 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[15].h_seqF_old spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[32].h_kslotUp_old spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented[33].h_closeFV_old spent [cased=11 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[15].h_ncol_old spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[17].h_vslot spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[18].h_kslot spent [cased=6 passed=3]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[19].h_closeF99 spent [cased=9 passed=0]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[20].h_frames99 spent [cased=3 passed=3]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[21].h_closeFV108 spent [cased=7 passed=3]",  -- item 655: +1, the read that feeds `pendingProps.h_closeFEV`
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[22].h_framesV108 spent [cased=3 passed=3]",
   "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented[39].h_seqF168 spent [cased=7 passed=0]",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused[12].h_tail unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.bareNodeRoute_or_refused_content[13].h_tail unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[20].h_sfx_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[21].h_nodoc_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[22].h_mk_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[23].h_res_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[24].h_ref_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[25].h_cov_in spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[26].h_pr_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[27].h_resV_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map[29].h_explUp_chainD spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[12].h_routeF spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_implicit[27].h_routeS spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[11].h_routeF spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[12].h_routeFV spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.colon_open_map_props[29].h_kslotD spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.compact_open_map[30].h_chainUp spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[16].h_keyctx relayed [cased=0 passed=1]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_after_close[21].h_propsctx relayed [cased=0 passed=1]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[18].h_keyctx spent [cased=2 passed=8]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[21].h_suffixctx spent [cased=2 passed=8]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[22].h_nodocctx spent [cased=2 passed=8]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[23].h_markerctx spent [cased=2 passed=8]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[25].h_ref spent [cased=2 passed=4]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[26].h_propsctx spent [cased=3 passed=4]",
   "L4YAML.Proofs.StreamAccum.content_dispatch_routed[27].h_markerline spent [cased=2 passed=8]",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[8].h_cov spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing[9].h_dcov spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.deeperLandingResume[8].h_valF spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[11].h_nodeV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[12].h_compact spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[14].h_nodeF spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[15].h_dframes spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[16].h_nodeFV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[17].h_dframesV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[18].h_cov spent [cased=1 passed=2]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[31].h_nodeS spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch[32].h_nodeSF spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[11].h_nodeV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[12].h_compact spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[13].h_nodeF spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[14].h_dframes spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[15].h_nodeFV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[16].h_dframesV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch[17].h_cov relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close[9].h_key spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[13].h_compact spent [cased=1 passed=4]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open[14].h_compact_pair spent [cased=2 passed=4]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[10].h_col spent [cased=1 passed=4]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[22].h_sfx spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[23].h_nodoc spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[26].h_tail143 spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[27].h_mapF spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root[28].h_mapFV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[23].h_sfx_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[24].h_nodoc_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[25].h_mk_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[26].h_res_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[27].h_ref_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[28].h_cov spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[29].h_pr_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[30].h_explUp_chain relayed [cased=0 passed=1]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[31].h_resV_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.indicator_open_map[33].h_explUp_chainD spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.markerctx_of_landing[12].h_mk spent [cased=1 passed=4]",
   "L4YAML.Proofs.StreamAccum.question_open_map[19].h_sfx_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[20].h_nodoc_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[21].h_mk_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[22].h_res_land spent [cased=5 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[23].h_ref_land relayed [cased=0 passed=2]",
   "L4YAML.Proofs.StreamAccum.question_open_map[24].h_cov_in spent [cased=4 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[25].h_cov_nil spent [cased=3 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[26].h_pr_land spent [cased=2 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[27].h_explUp_chain spent [cased=3 passed=1]",
   "L4YAML.Proofs.StreamAccum.question_open_map[28].h_resV_land spent [cased=7 passed=0]",
   "L4YAML.Proofs.StreamAccum.question_open_map[30].h_explUp_chainD spent [cased=6 passed=0]",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[14].h_fS spent [cased=1 passed=4]",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[15].h_fV spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.resumectx_of_landing[17].h_fQ spent [cased=1 passed=0]",
   "L4YAML.Proofs.StreamAccum.rootMapRouteF_or_refused[8].h_ref unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.rootMapRoute_or_refused[8].h_ref unreadable [cased=0 passed=0]",
   "L4YAML.Proofs.StreamAccum.suffixctx_of_landing[11].h_sfx spent [cased=1 passed=4]",
   "L4YAML.Proofs.StreamAccum.topLevelFlowResumeSep_or_refused[7].h_ref unreadable [cased=0 passed=0]"]
-- 2026-10-30 (item 405, Rule 8 fix): the two markless-projection declines are writers at `accum_flow_open_depth0` (65 → 66, the compact pair)
-- and `accum_content_on_pendingBlock_indented` (29 → 30, the props park's entry-level pack); see `ceilingWrites`.

-- 2026-10-30 (item 408): `accum_flow_open_depth0` ×66 → ×67 (the props pair DECLINES) and `flowKeyRoute_of_open`
-- ×7 → ×8 (the markless ks twin DECLINES) — the two new writers behind `ceilingWrites` 511 → 513.
-- 2026-11-17 (item 520, review round 2): `KmSound`'s base-slot stamp / marker `∨ True` conjuncts deleted (decided at
-- `flowKeyPack_of_close` on the close state); `flowOpen_stamp` / `flowOpen_marker` deleted.
def expectedWriters : List String :=
  ["L4YAML.Proofs.PreprocessIndentStable.IndentFloor.transport ×1 (PreprocessIndentStable)",
  "L4YAML.Proofs.StreamAccum.FlowBaseRoutes.ofValue ×3 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock ×26 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_block_on_noPending ×6 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock ×22 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent ×21 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_block_on_pendingContent ×10 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_block_pending ×41 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_content_on_noPending ×12 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_content_on_pendingBlock_indented ×24 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_content_on_pendingMapValue_indented ×29 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_content_pending ×71 (StreamAccum)",
  -- Item 519 (review round): ×67 → ×68 — the `pendingBlock` / `pendingMapValue` `vslot` fallback chains each end in one decline, the first draft's single decline gone (+2 −1).
  "L4YAML.Proofs.StreamAccum.accum_flow_open_depth0 ×47 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.accum_step_flow ×4 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.colon_open_map ×2 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.colon_open_map_explicit ×5 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.colon_open_map_implicit ×4 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.colon_open_map_props ×4 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.compact_open_map ×7 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.content_dispatch_after_close ×5 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.content_dispatch_routed ×24 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.dedent_cover_of_landing ×3 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.deeperLandingResume ×2 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.entryKeyPack_of_dispatch ×13 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.entryPropsKeyPack_of_dispatch ×6 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.flowKeyPack_of_close ×3 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_open ×7 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.flowKeyRoute_of_root ×9 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.indentedValue_reads_at_any_indent ×1 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.indicator_open_map ×1 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.keyctx_of_preprocess ×3 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.markerctx_of_landing ×3 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.nodocctx_of_preprocess ×3 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.question_open_map ×5 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.resumectx_of_landing ×9 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.scanValue_ok_park_facts ×1 (StreamAccum)",
  "L4YAML.Proofs.StreamAccum.suffixctx_of_landing ×3 (StreamAccum)"]

run_cmd do
  let env ← getEnv
  let (es, _) ← edges (ns ++ `content_dispatch_routed)
  liftTermElabM do
    let consts ← authored
    let mut poss : Array Pos := #[]
    let mut writers : Array String := #[]
    let mut nWrites := 0
    for (nm, m) in consts do
      poss := poss ++ (← positionsOf nm m)
      if let some v := (env.find? nm).bind (·.value? (allowOpaque := true)) then
        let k := inrTrivial v
        if k > 0 then
          writers := writers.push s!"{(Lean.privateToUserName nm)} ×{k} ({m.getString!})"
          nWrites := nWrites + k
    -- supply, per top position declared in StreamAccum
    let mut tallies : Std.HashMap String (Std.HashMap String Nat) := {}
    for e in es do
      let k := s!"{Lean.privateToUserName e.callee}[{e.idx}]"
      -- a `LOCAL` edge keeps the caller's binder NAME (item 396): the unresolved
      -- positions are followed by it — every one is an `:opt` local of its caller.
      let how := if e.how.startsWith "LOCAL " then
          s!"LOCAL({((e.how.splitOn " ")[1]!.splitOn ":").head!})"
        else (e.how.splitOn " ").head!
      let t := tallies.getD k {}
      tallies := tallies.insert k (t.insert how ((t.getD how 0) + 1))
    let mut supply : Array String := #[]
    let mut nPaid := 0; let mut nRelayed := 0; let mut nDeclined := 0; let mut nNever := 0; let mut nConcl := 0; let mut nUnres := 0
    let mut consumers : Array String := #[]
    let mut nSpent := 0; let mut nCRelayed := 0; let mut nUnused := 0; let mut nUnread := 0
    for p in poss do
      unless p.kind == "top" && p.module == "L4YAML.Proofs.Production.StreamAccum" do continue
      if p.site == "[ret]" then
        nConcl := nConcl + 1
        supply := supply.push s!"{p.decl}[ret] conclusion"
        continue
      let idx := ((p.site.splitOn "]").head!.drop 1)
      let k := s!"{p.decl}[{idx}]"
      let t := tallies.getD k {}
      let g (h : String) := t.getD h 0
      let total := t.fold (fun acc _ v => acc + v) 0
      -- `declined-only` means EVERY edge is an `Or.inr`; a `LOCAL` edge (an argument the
      -- supply census could not follow) leaves the position `unresolved`, not declined.
      let cls :=
        if t.isEmpty then "never-supplied"
        else if g "PAY" > 0 then "paid"
        else if g "DECLINE" == total then "declined-only"
        else if g "RELAY" + g "VIA" + g "FIELD" + g "SPLIT" + g "READ" + g "RETURN" > 0 then "relayed"
        else "unresolved"
      match cls with
      | "paid" => nPaid := nPaid + 1
      | "relayed" => nRelayed := nRelayed + 1
      | "declined-only" => nDeclined := nDeclined + 1
      | "never-supplied" => nNever := nNever + 1
      | _ => nUnres := nUnres + 1
      let hows := (t.toList.map fun (h, n) => s!"{h}={n}").toArray.qsort (· < ·)
      supply := supply.push s!"{p.decl}{p.site} {cls} [{" ".intercalate hows.toList}]"
      -- the downward side: how the declaration's own value uses the binder
      let declName := (p.decl.splitOn ".").foldl (fun (acc : Name) c => acc.str c) Name.anonymous
      let real := env.constants.toList.find? (fun (nm, _) => Lean.privateToUserName nm == declName) |>.map (·.1)
      let ccls := match real.bind (usesOf env) with
        | none => ("unreadable", 0, 0)
        | some m =>
            let (c, pa) := m.getD idx.toNat! (0, 0)
            (if c > 0 then "spent" else if pa > 0 then "relayed" else "unused", c, pa)
      match ccls.1 with
      | "spent" => nSpent := nSpent + 1
      | "relayed" => nCRelayed := nCRelayed + 1
      | "unused" => nUnused := nUnused + 1
      | _ => nUnread := nUnread + 1
      consumers := consumers.push s!"{p.decl}{p.site} {ccls.1} [cased={ccls.2.1} passed={ccls.2.2}]"
    let top := poss.filter (·.kind == "top")
    let nested := poss.filter (·.kind == "nested")
    let byAlt (a : String) := (poss.filter (·.alt == a)).size
    let mods := (poss.map (·.module)).toList.eraseDups
    let summary := s!"positions={poss.size} top={top.size} nested={nested.size} True={byAlt "True"} \
PackAlt={byAlt "PackAlt"} PackAltG={byAlt "PackAltG"} modules={mods.length} \
supply: paid={nPaid} relayed={nRelayed} declined-only={nDeclined} never-supplied={nNever} unresolved={nUnres} conclusions={nConcl} \
consumers: spent={nSpent} relayed={nCRelayed} unused={nUnused} unreadable={nUnread} \
writers={writers.size} inrTrivial={nWrites}"
    let posLines := (poss.map posLine).toList
    let mut moved : Array String := #[]
    if summary != expectedSummary then
      moved := moved.push s!"the ∨-True AUDIT summary moved (shrink-only).\nexpected: {expectedSummary}\ngot:      {summary}"
    if posLines != expectedPositions then
      moved := moved.push s!"the ∨-True POSITIONS moved (shrink-only: a retirement re-pins DOWN with the disposition; a new position needs the owner's word).\nexpected ({expectedPositions.length}), got ({posLines.length}):\n{String.intercalate "\n" posLines}"
    if supply.toList != expectedSupply then
      moved := moved.push s!"the ∨-True SUPPLY classes moved.\nexpected ({expectedSupply.length}), got ({supply.size}):\n{String.intercalate "\n" supply.toList}"
    if poss.size > ceilingPositions then
      moved := moved.push s!"the ∨-True roster GREW: {poss.size} positions over the ceiling {ceilingPositions} — a new position needs the owner's word."
    if nWrites > ceilingWrites then
      moved := moved.push s!"the Or.inr trivial writes GREW: {nWrites} over the ceiling {ceilingWrites}."
    if consumers.toList != expectedConsumers then
      moved := moved.push s!"the ∨-True CONSUMER classes moved.\nexpected ({expectedConsumers.length}), got ({consumers.size}):\n{String.intercalate "\n" consumers.toList}"
    if writers.toList != expectedWriters then
      moved := moved.push s!"the Or.inr trivial WRITERS moved (shrink-only).\nexpected ({expectedWriters.length}), got ({writers.size}):\n{String.intercalate "\n" writers.toList}"
    unless moved.isEmpty do
      throwError (String.intercalate "\n\n" moved.toList)

end Tests.Guards.OrTrueAudit
