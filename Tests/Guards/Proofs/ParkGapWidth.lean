/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.ParkGapCensus

/-!
# How wide the park's gap is, in scanner steps (DOCS item 244)

Item 243 measured the gap `sp_block → sp_scan` at the ELEVEN sites that spend
`SLYamlStream.scannerDrop` and found nothing spanning it: no correspondence at
the block position, no equation, and the only hypothesis naming both endpoints
is the `PendingNode` item 239 refuted.  Its recorded NEXT asked **how many
scanner steps the gap is wide**, and warned that the park might absorb a RUN
rather than a step — in which case the obligation is an induction and a census
counting step equations would under-price it.

## The question has to be asked one level down

Those eleven sites are the park's CONSUMERS, and a consumer holds no scanner
state of its own: `PendingNodeF.close_with_ssl` receives the park and spends the
escape in its `pendingFlow` branch.  `pendingFlow`'s fields are
`h_stream : SLYamlStream sp_start sp_block` and three facts about `sc` and
`sp_scan.col`; **no field of it names both `sp_block` and `sp_scan`.**  The gap
is therefore fixed where the park is BUILT, by `block_dispatch_deferred` — which
binds `sp_X` free under a stream and pins `sp_scan'` with a correspondence, and
relates the two nowhere.  So §2 reads the producer's own application sites: the
four heads (the producer and its three class wrappers) at **twelve** sites
across **seven** declarations.

## The answer: one step, at six of the nine that have a scanner in scope

| class | sites | width | the step |
|---|---|---|---|
| `_stamp_offcol` / `_stamp_nopack` | 6 | **1** | `scanNextToken_dispatchBlockIndicators` |
| `block_dispatch_deferred` at `accum_content_pending` | 1 | **2** | `…_preprocess` then `…_dispatchContent` |
| `_inline` | 2 | unreached | — |
| the three wrapper bodies | 3 | unreached | nothing in scope |

`corrBlock=0` at all twelve, exactly as item 243 read at the consumers: the
gap's left endpoint carries no scanner state anywhere in the library.  What the
six DO hold is a grammar path from `sp_X` to the dispatch's input position, so
the gap factors and the unpaid factor is one step.

**The width is a measurement of what is IN SCOPE, so the production edges must
be the ones a site HOLDS.**  Counting edges inside an implication's antecedent
reads `accum_content_pending` at width 1 instead of 2 — the site would be
crossing its own gap with the obligation being priced.  `posEdges` descends into
a hypothesis's conclusion and never into its premises, and that restriction is
what moves the one reading.

## The two censuses meet at one step, and the meeting point is empty

Item 242 measured how often the library carries a grammar production across a
scanner step: once, in 294 dispatch holders.  §3 re-derives that ladder for the
three functions these sites actually cross, in THIS module's import closure:

| function | holders | edge | chain |
|---|---|---|---|
| `scanNextToken_dispatchBlockIndicators` | 97 | **0** | **0** |
| `scanNextToken_dispatchContent` | 129 | 2 | 1 |
| `scanNextToken_preprocess` | 186 | 17 | 6 |

A holder count moves with what is imported and the crossings do not: the last
two agree with item 242's own pins, taken one module earlier.

**The six sites whose gap is one step cross the one function with no precedent
at all.**  Not one of its holders carries a production landing on its output,
let alone a path to it.  The function with a worked crossing is at the site
whose gap is two.

## What the one step actually is: one character

§1 proves it rather than counting it, which is what answers the mandate's RUN
warning.  Every arm of `scanNextToken_dispatchBlockIndicators` —
`scanBlockEntry`, `scanKey`, `scanValue` — ends in exactly one
`ScannerState.advance`, and none of the emits, indent pushes or key clearings
in front of it touches the four fields `ScannerSurfCorr` reads.  So the step
consumes ONE character, and under the sites' own non-break indicator the
production owed across it is a single `GLit` — `[184] c-l-block-seq-entry`,
`[190] c-l-block-map-explicit-key` or `[6] c-mapping-value`, the three rules
the scanner function already carries as spec annotations.

**The park does not absorb a run.**  The obligation at six of the twelve is one
literal character, not an induction over a flow collection.
-/

set_option autoImplicit false

open Lean Lean.Meta Lean.Elab
open L4YAML
open L4YAML.Surface
open L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge
open Tests.Guards.DropDependents (usesAll modOf sorted)
open Tests.Guards.DispatchPrice (isProd readDecl)

namespace Tests.Guards.ParkGapWidth

/-! ## §1 The one step is one character -/

/-- The four fields `ScannerSurfCorr` reads off a scanner state.  Two states
    agreeing on them stand at the same surface position. -/
structure Cursor (a b : ScannerState) : Prop where
  input : a.input = b.input
  inputEnd : a.inputEnd = b.inputEnd
  offset : a.offset = b.offset
  col : a.col = b.col

lemma Cursor.rfl' (a : ScannerState) : Cursor a a := ⟨rfl, rfl, rfl, rfl⟩

lemma cursor_trans {a b c : ScannerState} (h₁ : Cursor a b) (h₂ : Cursor b c) : Cursor a c :=
  ⟨h₁.input.trans h₂.input, h₁.inputEnd.trans h₂.inputEnd,
   h₁.offset.trans h₂.offset, h₁.col.trans h₂.col⟩

/-- `advance` reads only those four fields and writes only two of them, so it
    is a function of the cursor alone. -/
lemma cursor_advance {a b : ScannerState} (h : Cursor a b) : Cursor a.advance b.advance := by
  obtain ⟨hi, he, ho, hc⟩ := h
  unfold ScannerState.advance
  rw [hi, he, ho, hc]
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact ⟨hi, he, ho, hc⟩

lemma cursor_emit (s : ScannerState) (t : YamlToken) : Cursor (s.emit t) s :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma cursor_pushSeq (s : ScannerState) (n : Int) : Cursor (pushSequenceIndent s n) s := by
  unfold pushSequenceIndent; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

lemma cursor_pushMap (s : ScannerState) (n : Int) : Cursor (pushMappingIndent s n) s := by
  unfold pushMappingIndent; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

lemma cursor_clearKey (s : ScannerState) : Cursor (scanValueClearKey s) s := by
  simp only [scanValueClearKey]
  repeat' split
  all_goals first
    | exact Cursor.rfl' s
    | exact cursor_pushMap s _
    | exact cursor_pushSeq s _
    | exact ⟨rfl, rfl, rfl, rfl⟩

lemma cursor_prepare (s : ScannerState) : Cursor (scanValuePrepare s) s := by
  simp only [scanValuePrepare]
  repeat' split
  all_goals first
    | exact Cursor.rfl' s
    | exact cursor_pushMap s _
    | exact cursor_pushSeq s _
    | exact ⟨rfl, rfl, rfl, rfl⟩

/-- Transport a cursor along a record copy that touches none of the four
    fields — which is how every indicator scan returns. -/
lemma cursor_of {a b c : ScannerState} (h : Cursor b c)
    (hi : a.input = b.input) (he : a.inputEnd = b.inputEnd)
    (ho : a.offset = b.offset) (hc : a.col = b.col) : Cursor a c :=
  ⟨hi.trans h.input, he.trans h.inputEnd, ho.trans h.offset, hc.trans h.col⟩

/-- One emit then one `advance`, from any state sharing the cursor. -/
lemma cursor_step {s t : ScannerState} (h : Cursor t s) (tok : YamlToken) :
    Cursor (t.emit tok).advance s.advance :=
  cursor_advance (cursor_trans (cursor_emit t tok) h)

lemma cursor_blockEntry {s s' : ScannerState} (h : scanBlockEntry s = Except.ok s') :
    Cursor s' s.advance := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h
       subst h
       first
         | exact cursor_of (cursor_step (cursor_pushSeq s (s.col : Int))
             YamlToken.blockEntry) rfl rfl rfl rfl
         | exact cursor_of (cursor_step (Cursor.rfl' s) YamlToken.blockEntry)
             rfl rfl rfl rfl)
    | (exfalso; simp at h)

lemma cursor_key {s s' : ScannerState} (h : scanKey s = Except.ok s') :
    Cursor s' s.advance := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h
       subst h
       first
         | exact cursor_of (cursor_step (cursor_pushMap s (s.col : Int))
             YamlToken.key) rfl rfl rfl rfl
         | exact cursor_of (cursor_step (Cursor.rfl' s) YamlToken.key)
             rfl rfl rfl rfl)
    | (exfalso; simp at h)

lemma cursor_value {s s' : ScannerState} (h : scanValue s = Except.ok s') :
    Cursor s' s.advance := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h
       subst h
       exact cursor_of (cursor_step (cursor_trans (cursor_prepare (scanValueClearKey s))
         (cursor_clearKey s)) YamlToken.value) rfl rfl rfl rfl)
    | (exfalso; simp at h)

/-- **The gap's one step is exactly one `advance`.**  All three arms of the
    block-indicator dispatch emit a token, push at most one indent and advance
    once; none of that moves `input`, `inputEnd`, `offset` or `col` except the
    single advance. -/
lemma cursor_dispatchBI {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = Except.ok (some s')) :
    Cursor s' s.advance := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | exact Except.noConfusion h
    | (simp only [Except.ok.injEq, reduceCtorEq] at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq] at h
       subst h
       first
         | exact cursor_blockEntry ‹_›
         | exact cursor_key ‹_›
         | exact cursor_value ‹_›)

/-- **…so it consumes exactly one character.**  The surface position the step's
    output corresponds to is the input's, minus its head. -/
lemma dispatchBI_consumes_one {s s' : ScannerState} {c ch : Char} {rest : List Char}
    {sp_in sp_out : SurfPos}
    (h_step : scanNextToken_dispatchBlockIndicators s c = Except.ok (some s'))
    (h_in : ScannerSurfCorr s sp_in) (h_out : ScannerSurfCorr s' sp_out)
    (h_chars : sp_in.chars = ch :: rest) :
    sp_out.chars = rest := by
  have hcur := cursor_dispatchBI h_step
  have hcf : CharsFromOffset s.input s.offset (ch :: rest) := h_chars ▸ h_in.chars_from
  match hcf with
  | .cons _ hp _ _ _ hrest =>
    have hmore : s.offset < s.inputEnd := by rw [h_in.end_eq]; exact hp
    have hout := h_out.chars_from
    rw [hcur.input, hcur.offset, advance_input, advance_offset_eq s hmore] at hout
    exact CharsFromOffset_unique hout hrest

/-- **…and the production owed across it is one `GLit`.**  The indicators the
    dispatch admits — `-`, `?`, `:` — are not line breaks, so the column moves
    by one and the span is `[184]`, `[190]` or `[6]`'s own literal: a
    constructor, not an induction. -/
lemma dispatchBI_span_glit {s s' : ScannerState} {c ch : Char} {rest : List Char}
    {sp_in sp_out : SurfPos}
    (h_step : scanNextToken_dispatchBlockIndicators s c = Except.ok (some s'))
    (h_in : ScannerSurfCorr s sp_in) (h_out : ScannerSurfCorr s' sp_out)
    (h_chars : sp_in.chars = ch :: rest)
    (hnl : ch ≠ '\n') (hcr : ch ≠ '\r') :
    GLit ch sp_in sp_out := by
  have hcur := cursor_dispatchBI h_step
  have hcf : CharsFromOffset s.input s.offset (ch :: rest) := h_chars ▸ h_in.chars_from
  match hcf with
  | .cons _ hp _ _ hc _ =>
    have hmore : s.offset < s.inputEnd := by rw [h_in.end_eq]; exact hp
    have hnlb : ¬ (String.Pos.Raw.get s.input ⟨s.offset⟩ == '\n') = true := by
      rw [hc]; simp [hnl]
    have hcrb : ¬ (String.Pos.Raw.get s.input ⟨s.offset⟩ == '\r') = true := by
      rw [hc]; simp [hcr]
    have hrest' : sp_out.chars = rest := dispatchBI_consumes_one h_step h_in h_out h_chars
    have hcol : sp_out.col = sp_in.col + 1 := by
      rw [h_out.col_eq, hcur.col, advance_col_non_newline s hmore hnlb hcrb, h_in.col_eq]
    have hin' : sp_in = ⟨ch :: rest, sp_in.col⟩ := by rw [← h_chars]
    have hout' : sp_out = ⟨rest, sp_in.col + 1⟩ := by rw [← hrest', ← hcol]
    rw [hin', hout']
    exact GLit.mk rest sp_in.col

/-! ## §2 The width census -/

/-- The park's producer and the three wrappers item 185 split its classes into.
    All four take `sp_start sp_X sp_scan' s'` as their first four arguments, so
    one index pair reads every site. -/
def producer : Name := `L4YAML.Proofs.StreamAccum.block_dispatch_deferred
def wrapOffcol : Name := `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol
def wrapNopack : Name := `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack
def wrapInline : Name := `L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline

def heads : List Name := [producer, wrapOffcol, wrapNopack, wrapInline]

partial def fvarsAux (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a) => (s.insert e, a)
  if e.isFVar then modify fun (s, a) => (s, a.push e)
  let _ ← e.foldlM (fun (_ : Unit) s => fvarsAux s) ()

def fvarsOf (e : Expr) : Array Expr := ((fvarsAux e).run ({}, #[])).2.2

/-- A scanner step equation, item 242's reading verbatim. -/
def stepEqFn? (t : Expr) : Option Name := do
  guard (t.isAppOfArity ``Eq 3)
  let lhs := t.appFn!.appArg!
  guard (t.appArg!.isAppOf ``Except.ok)
  let .const f _ := lhs.getAppFn | none
  guard ((`L4YAML.Scanner).isPrefixOf f)
  some f

/-- The production edges a hypothesis of type `t` actually GIVES.  Only
    strictly positive occurrences count: an edge inside an implication's
    antecedent is something the site would have to SUPPLY, and counting it
    would let a site cross its own gap with the obligation being priced. -/
partial def posEdges (prods : Std.HashSet Name) (t : Expr) : MetaM (Array (Expr × Expr)) := do
  match t with
  | .forallE nm a b bi =>
    withLocalDecl nm bi a fun x => posEdges prods (b.instantiate1 x)
  | .mdata _ b => posEdges prods b
  | _ =>
    if t.isAppOfArity ``And 2 then
      return (← posEdges prods t.appFn!.appArg!) ++ (← posEdges prods t.appArg!)
    if t.isAppOfArity ``Exists 2 then
      match t.appArg! with
      | .lam nm a b bi => return ← withLocalDecl nm bi a fun x => posEdges prods (b.instantiate1 x)
      | _ => return #[]
    if let .const n _ := t.getAppFn then
      if prods.contains n then
        let args := t.getAppArgs
        if args.size ≥ 2 then
          return #[(args[args.size-2]!, args[args.size-1]!)]
    return #[]

/-- One application of one of the four heads, with the gap's width in scanner
    steps: productions in scope are free, one step equation costs one. -/
structure Site where
  decl : Name
  fn : Name
  /-- `none` when no chain of steps in scope reaches the scan position. -/
  width : Option Nat
  corrBlock : Nat
  corrScan : Nat
  via : Array Name
deriving Inhabited

abbrev W := StateRefT (Array Site × Std.HashSet Expr) MetaM

/-- Read one application site against the local context it stands in. -/
def record (prods : Std.HashSet Name) (decl fn : Name) (a b : Expr) : W Unit := do
  let lctx ← getLCtx
  let mut corrs : Array (Expr × Expr) := #[]
  let mut steps : Array (Name × Array Expr × Array Expr) := #[]
  let mut pedges : Array (Expr × Expr) := #[]
  for ld in lctx do
    if ld.isImplementationDetail then continue
    let t := ld.type
    unless (← inferType t).isProp do continue
    if t.isAppOfArity ``ScannerSurfCorr 2 then
      corrs := corrs.push (t.appFn!.appArg!, t.appArg!)
    if (stepEqFn? t).isSome then
      let f := (stepEqFn? t).get!
      let inS ← (fvarsOf t.appFn!.appArg!).filterM fun v =>
        return (← inferType v).isConstOf ``ScannerState
      let outS ← (fvarsOf t.appArg!).filterM fun v =>
        return (← inferType v).isConstOf ``ScannerState
      steps := steps.push (f, inS, outS)
    pedges := pedges ++ (← posEdges prods t)
  let posAt (s : Expr) : Array Expr := (corrs.filter (fun q => q.1 == s)).map (·.2)
  let close (S : Std.HashSet Expr) : Std.HashSet Expr := Id.run do
    let mut seen := S
    let mut todo : List Expr := S.toList
    while !todo.isEmpty do
      let x := todo.head!; todo := todo.tail!
      for (l, r) in pedges do
        if l == x && !seen.contains r then seen := seen.insert r; todo := r :: todo
    return seen
  let mut layer := close (({} : Std.HashSet Expr).insert a)
  let mut width : Option Nat := if layer.contains b then some 0 else none
  let mut via : Array Name := #[]
  let mut k := 0
  while width.isNone && k < 6 do
    k := k + 1
    let mut next := layer
    for (f, inS, outS) in steps do
      if inS.any (fun i => (posAt i).any (fun p => layer.contains p)) then
        for o in outS do
          for q in posAt o do
            if !next.contains q then
              next := next.insert q
              via := via.push f
    let grown := close next
    if grown.size == layer.size then k := 99
    layer := grown
    if layer.contains b then width := some k
  let mut uniq : Array Name := #[]
  for f in sorted via do
    unless uniq.contains f do uniq := uniq.push f
  modify fun (hs, v) =>
    (hs.push { decl, fn, width,
               corrBlock := (corrs.filter (fun q => q.2 == a)).size,
               corrScan := (corrs.filter (fun q => q.2 == b)).size,
               via := if width.isSome then uniq else #[] }, v)

/-- Walk a proof term under its binders, item 243's walk with this item's
    heads: the correspondences, the step equations and the productions in
    scope live in the context an application stands in. -/
partial def walk (prods : Std.HashSet Name) (decl : Name) (e : Expr) : W Unit := do
  if (← get).2.contains e then return
  modify fun (hs, v) => (hs, v.insert e)
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const n _ := f then
      if heads.contains n && args.size > 3 then
        record prods decl n args[1]! args[2]!
    walk prods decl f
    for x in args do walk prods decl x
  | .lam nm t b bi =>
    walk prods decl t
    withLocalDecl nm bi t fun x => walk prods decl (b.instantiate1 x)
  | .letE nm t val b _ =>
    walk prods decl t
    walk prods decl val
    withLetDecl nm t val fun x => walk prods decl (b.instantiate1 x)
  | .forallE nm t b bi =>
    walk prods decl t
    withLocalDecl nm bi t fun x => walk prods decl (b.instantiate1 x)
  | .mdata _ b => walk prods decl b
  | .proj _ _ b => walk prods decl b
  | _ => pure ()

def render (s : Site) : String :=
  let w := match s.width with | some n => toString n | none => "UNREACHED"
  s!"{s.decl} <- {s.fn} width={w} corrBlock={s.corrBlock} corrScan={s.corrScan} \
via={String.intercalate "," (s.via.map (·.getString!)).toList}"

/-! ## §3 The pins -/

/-- **The population, re-derived rather than typed.**  Every authored
    declaration whose proof term references the producer or one of its three
    wrappers, and every application site inside those terms.  DOCS item 287
    moves the inline wrapper's applications to the arms they stand for, so
    `colon_fires_implicit_key`, `colon_fires_props_key` and
    `accum_block_pending` join the population (7 → 10) and the sites move by
    their one each, less the two `accum_block_on_*` lost (12 → 13). -/
def expectedPop : String := "pop=10 sites=13"

/-- **The answer, in one line.**  Six sites one step wide, ~~one~~ two two,
    five with no scanner chain reaching the scan position at all — and
    `corrBlock=0` everywhere, which is item 243's reading taken one level down.
    DOCS item 287 traded the two `accum_block_on_*` inline sites, both
    unreached, for three: `accum_block_pending`'s, two steps wide, and the two
    `:` consumers', unreached. -/
def expectedWidth : String :=
  "w0=0 w1=6 w2=2 unreached=5 corrBlock=0 corrScan=13"

/-- Every site, with the step functions its width is spent on. -/
def expectedSites : List String :=
  ["L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack width=1 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators",
   "L4YAML.Proofs.StreamAccum.accum_block_on_closeThenBlock <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol width=1 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack width=1 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlock <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol width=1 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack width=1 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators",
   "L4YAML.Proofs.StreamAccum.accum_block_on_pendingBlockContent <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol width=1 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators",
   "L4YAML.Proofs.StreamAccum.accum_block_pending <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline width=2 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchBlockIndicators,scanNextToken_preprocess",
   "L4YAML.Proofs.StreamAccum.accum_content_pending <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred width=2 \
corrBlock=0 corrScan=1 via=scanNextToken_dispatchContent,scanNextToken_preprocess",
   "L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred width=UNREACHED \
corrBlock=0 corrScan=1 via=",
   "L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_nopack <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred width=UNREACHED \
corrBlock=0 corrScan=1 via=",
   "L4YAML.Proofs.StreamAccum.block_dispatch_deferred_stamp_offcol <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred width=UNREACHED \
corrBlock=0 corrScan=1 via=",
   "L4YAML.Proofs.StreamAccum.colon_fires_implicit_key <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline width=UNREACHED \
corrBlock=0 corrScan=1 via=",
   "L4YAML.Proofs.StreamAccum.colon_fires_props_key <- \
L4YAML.Proofs.StreamAccum.block_dispatch_deferred_inline width=UNREACHED \
corrBlock=0 corrScan=1 via="]

/-- **The ladder, for the three functions these sites cross**, re-derived in
    THIS module's import closure so the numbers are the ones the census above
    is read against.  Item 242 pinned the last two at 129 and 186 holders in
    its own closure; a holder count moves with what is imported, and the
    crossings do not.  Item 267's carrier source and the dedent it reads through
    are two more holders of preprocessing's equation and cross nothing.  Item
    269 restates that source and the equation is spent once, at
    `preprocess_floor_eq`, which is a third holder that crosses nothing either,
    so the ladder's last row reads 189 with its two crossings unmoved.  Item
    272 adds a fourth holder, the composition that applies the source at an arm
    holding the `[63]` failure located; it hands the equation on rather than
    reading a position off it, so the row reads 190 and both crossings are
    still where item 242 left them.  Item 284 adds sixteen holders and no
    crossing: the four `dispatchBlock_*_offerPred` read the `-`/`?`/`:`
    dispatch's last token, `slotGateAt_spend` the content dispatch's, and the
    slot face's eleven transport and gate lemmas hand preprocessing's equation
    on — so the rows read 101, 130 and 201 with every `edge` and `chain` where
    they were.  DOCS item 287 adds one holder of two of them and no crossing:
    the inline wrapper reads its premises off the dispatch and its
    preprocessing, so the rows read 102, 130 and 202.  DOCS item 293 adds
    three content-dispatch holders and four preprocessing ones and no crossing
    — the possibility lemmas `DispatchPrice` names — so the rows read 102, 133
    and 206.  DOCS item 299 adds two holders of each and no crossing — the
    `docStartLine` field's transport, `dispatchContent_preserves_docStartLine`
    and `dispatchContent_docStartLine` for the content dispatch,
    `preprocess_preserves_docStartLine` and `ad_docStartLine` for
    preprocessing — so the rows read 102, 135 and 208.  DOCS item 300 adds
    one preprocessing holder, `flowOpen_marker`, and no crossing — 102, 135
    and 209. -/
-- 2026-10-20 (item 309): `scanNextToken_preprocess` holders 209 → 212 (the sentinel transports and the refutation).
-- 2026-10-21 (item 313): `holders` +2 on both rungs — `ExplicitValueRefused.step_content` and `PackAlt.step_content`
-- hold the preprocess and the content dispatch as hypotheses; no edge or chain moves.
-- 2026-10-21 (item 314): the dispatch rung's `holders` 137 → 139 — the two `step_dispatch` declarations.
-- 2026-10-21 (item 315): the dispatch rung's `holders` 139 → 140 — `entryPropsKeyPack_of_dispatch`'s new premise.
-- 2026-10-21 (item 318): `dispatchBlockIndicators holders` 102 → 106, `preprocess holders` 214 → 216 — the block lane's two
-- transports (`ExplicitValueRefused.step_blockEntry`, `.step_value`) and their `PackAlt` wrappers hold the block dispatch and
-- the preprocess (+4 each); item 309's `preprocess_currentIndent_neg` and `indent_neg_dis_of_park`, deleted, held the preprocess (−2).
-- 2026-10-21 (item 324): `preprocess holders` 216 → 218 — `ExplicitValueRefused.step_preprocess` and its `PackAlt` wrapper
-- hold the preprocess as a hypothesis; no edge or chain moves.
-- 2026-10-23 (item 348): `scanNextToken_preprocess holders` 223 → 224 — `preprocess_col0_dead` reads the preprocess equation; edge/chain stand.
-- 2026-10-23 (item 349): `scanNextToken_dispatchBlockIndicators` holders=110 edge=0 chain=0 → holders=112 edge=0 chain=0 —
-- `not_blockEntryCandidate_of_dispatch_none` / `indicatorAt_false_of_dispatch_none` hold the dispatch equation.
-- 2026-10-24 (B3 [66] col-0 threading): holders 110/146/224 → 114/157/240 (gate / NextIsSep / JSON-key /
-- reservation lemmas); the block-indicator and content dispatchers each gain one `sp_gram` edge;
-- preprocess chain 6 → 3 — three carriers read the edge directly (holders re-read on the item-355 base).
-- 2026-10-29 (item 389): dispatchBlockIndicators holders 127 → 131 (`pushedBirth_not_mapTop`, `noPushBirth_indents` and their two site uses hold the `-` dispatch), dispatchContent 159 → 160 (`contentLanding_indents_eq`), preprocess 243 → 246, edge 17 → 18 (`preprocess_currentIndent_le`, `preprocess_indents_eq_of_le`, `contentLanding_indents_eq`).
-- 2026-10-29 (item 394, option B): +1 preprocess holder — `preprocess_indents_subset`.
-- 2026-10-29 (item 396): `scanNextToken_preprocess holders` 247 → 246, edge 18 → 17 — flowOpen_floor_at_prep deleted.
-- 2026-10-30 (item 407, flow carrier `pendingKeys` conjunct): preprocess holders 248 → 249 — `preprocess_pendingKeys_of_inFlow`.
-- 2026-11-05 (capstone 7.7 S3 (b), `DirectivesClosed`): dispatchContent holders 162 → 165, preprocess 251 → 253 — the
-- `directivesPresent` preservation family and the `DirInv` loop invariant hold those steps (block indicators unmoved).
-- 2026-11-08 ((γ1)): holders 140 → 141 (block), 169 → 170 (content), 258 → 259 (preprocess) —
-- `Proofs/Scanner/StructDepth.lean`: the `DInv` step lemmas read the dispatchers.
-- 2026-11-11 (item 484, ContentArm): dispatchBlockIndicators holders 139 → 140, dispatchContent 173 → 175, preprocess
-- 250 → 251 — `contentArm_of_dispatch` and the `accum_step_content` wrapper hold the step equations their premises
-- restate (the wrapper the whole preprocess → blockIndicators → content chain); edges and chains unmoved.
-- 2026-11-17 (item 520, review round 2): preprocess holders 259 → 257 — `flowOpen_stamp` / `flowOpen_marker` (holders of
-- `h_pre`) deleted with `KmSound`'s base-slot stamp / marker conjuncts.
-- 2026-11-17 (item 522): preprocess holders 257 → 261 — `scanValue_km_transport`, `dispatchBlock_km_faces`,
-- `dispatchBlock_indents_of_inFlow` and `accum_step_key_pairK` hold `h_pre` (predicted off DispatchPrice's same move); block-dispatcher holders 143 → 147 — the same
-- four hold `h_dispatch`.
-- 2026-11-17 (item 524, the deletion): preprocess holders 261 → 259 — `ad_implicitValueLine` / `ad_docStartLine` (holders of `h_pre`)
-- deleted with the 23 preservation lemmas on the owner's ruling (item 520's roster); edges / chains unmoved.
-- 2026-11-22 (item 531, β PR 4): `scanNextToken_dispatchContent` holders 187 → 191 — the four content steps off the parks
-- (`TPendingNode.content_step_routed` / `_docStart` / `_docEnd` / `_props`).
-- 2026-11-24 (item 534, β PR 6): the content dispatch's holders 192 → 197, preprocessing's 259 → 261 (edge 17 → 18, chain 3 → 4) — the fold step `content_sep_of_preprocess` / `content_step_park` and `content_step_at` / `_block` / `_mapValue` (StreamBridge).
-- 2026-11-23 (item 532, β PR 5): the content dispatch's holders 191 → 192 — `content_leaf_at` (ContentBridge).
-- 2026-11-19 (item 529, β PR 3): `scanNextToken_dispatchContent` holders 186 → 187 — `TPendingNode.content_step_noPending`
-- (StreamBridge) holds the content dispatch's `.ok`; edge / chain unmoved.
def expectedLadder : List String :=
  -- 2026-11-14: `StructDepth`'s `DInv_dispatchBlock` / `DInv_dispatchContent` / `DInv_preprocess` left with the module (owner's ruling,
  --   items 446–452): holders 144 → 143 (block), 185 → 184 (content), 256 → 255 (preprocess)
-- 2026-10-24 (item 350): holders=112 → 113 — `dispatchBlock_colon_notQuestion` reads the `:`
-- dispatch equation to hand every `:` producer `NotQuestionPark`.
-- 2026-10-23 (item 357): holders=117 → 119 — `dispatchBlockIndicators_markedCols` and its `_of_ne`
--   twin read the block-indicator dispatch to transport `MarkedColsIn` across the `-`/`?`/`:` step.
-- 2026-10-25 (item 358): holders=119 → 120 — `landing_frame_of_cover` (the K1 bridge) holds the dispatch.
-- 2026-11-07 (item 447): holders 137 → 138 (block), 165 → 166 (content), 253 → 255 (preprocess) — `Proofs/Scanner/FlowSync.lean`
-- 2026-11-07 (item 449): holders 138 → 139 (block), 166 → 168 (content), 255 → 257 (preprocess) — `Proofs/Scanner/DocStartLiveInv.lean` (S3 (β2b)): the `LiveInv` step lemmas read the dispatchers.
-- 2026-11-08 (item 450): holders 139 → 140 (block), 168 → 169 (content), 257 → 258 (preprocess) — `Proofs/Scanner/TagShape.lean` (S3 (a)): the `TagExt` step lemmas read the dispatchers.
--   (S3 (β2a)): `FlowSync_dispatchBlock` / `_dispatchContent` / `_preprocess` + `preprocess_preserves_flowLevel` read the dispatchers.
-- 2026-11-06 (item 437): holders=136 → 137 — `indicator_seqTop_dash_at_col` reads the `-` dispatch to
--   hand the dash parks `h_seqTop` (seq top ∨ the compact level at the dash column).
-- 2026-10-25 (item 360): holders=120 → 121 — `refused_of_outer_disp` (the K7 bridge) holds the dispatch.
  -- Item 372 (2026-10-27): `seqTopKey_refuted_at_colon` holds the `:` dispatch (+1 holder).
  -- Item 387 (2026-10-29): `seqTop_refuted_at_indicator_le` holds the `:`/`?` dispatch (+1 holder).
  -- Item 409 (2026-10-30): `MarkedColsIn.step_value` holds the `:` dispatch and its preprocess (+1, +1).
  [
   -- 2026-11-12 (item 487, S3 slice (4) PR 2): dispatchBlockIndicators holders 140 → 142 — `contentLead_of_interior`, `accum_step_content_traceK` read `h_blk_none`.
   -- 2026-11-13 (item 489, the landing agreement): 142 → 143 — `accum_step_content_pairB` holds `h_blk_none`.
   -- 2026-11-14 (item 490): 143 → 144 — `accum_step_content_pairK` holds `h_blk_none`.
   -- 2026-11-25 (item 538, β PR 7): 147 → 148 — `TPendingNode.question_step` holds `h_dispatch` at `?`.
   -- 2026-12-02 (item 552): dispatchBlockIndicators holders 151 → 152 — `key_step_coupled` (StreamBridge) holds `h_dispatch`.
   -- Item 597 (2026-12-09): `seqTop_refuted_at_colon_cleared` holds the `:` dispatch (+1 holder).
   -- Item 604: +2 holders — `IndentStackCover.dispatchBlockIndicators_cover_at` and `resume_cover_of_indicator`.
   "scanNextToken_dispatchBlockIndicators holders=189 edge=3 chain=2",  -- item 1058: +2, `blockInd_doc`, `indicator_last` (CloseKeySide); item 896: +1, `colon_step_stream` (population); item 897: +1, `dispatchBlockIndicators_cur`; item 891: +2, `dispatchBlockIndicators_sy`, `dispatchBlock_low`; item 892: +2, `dispatchBlockIndicators_da`, `dispatchBlock_ar`; item 879: +1, `explicit_colon_step` (population); item 877: +1, `Keep_dispatchBlock`; item 878: +1, `RepInv_dispatchBlock`; item 866: +2, `offerPred_dispatchBlock`, `level_of_nodeLast_step`; item 822: +1, `colon_explicit_refused`; item 821: +2, `PropsAdjacent`; item 819: +1; item 814: +2, `content_step_parts`, `level_of_nodeLast_content`; item 803: +1, `dispatchBlock_ivl_flow`; item 769: +2, `not_propLast_dispatchBlock`, `not_finishedLast_dispatchBlock`; item 735: +2, `dispatchBlockIndicators_keysFrom`, `dispatchBlock_flow_elim`; item 702: +1, `not_nodeLast_dispatchBlock`; item 701: +1, `laterColonOk_of_scanValue`; item 655: +1, `ValueTail.dash_open`;   -- item 638: +1, in the whole-step walk of `ForbiddenFree.lean`;
   -- 2026-11-08 (item 459, review): dispatchContent holders 170 → 173 — `ScannerShape.dispatchContent_{anchor,alias,tag}_trace`.
   -- 2026-11-08 (item 464, S3 slice (3) first PR): dispatchContent holders 173 → 175 — `ScannerShape.dispatchContent_{doubleQuoted,singleQuoted}_trace`.
   -- 2026-11-12 (item 486, S3 slice (4) PR 1): dispatchContent holders 175 → 180 — `TraceOf/ContentBridge`'s three twins
   -- (`h_dispatch`) and its two `dispatchContent_{plain,blockScalar}_tokens` helpers.
   -- 2026-11-12 (item 487, S3 slice (4) PR 2): dispatchContent holders 180 → 183 — `contentLead_of_interior`, `content_prop_tail_kept`, `accum_step_content_traceK`.
   -- 2026-11-13 (item 489): 183 → 184 — `accum_step_content_pairB` holds `h_dispatch`.
   -- 2026-11-14 (item 490): 184 → 185 — `accum_step_content_pairK` holds `h_dispatch`.
   -- 2026-11-15 (item 517): dispatchContent 185 → 186, preprocess 256 → 257 — `content_km_transport_any`
   -- (`TraceOf/ContentBridge`) holds `hok` / `h_pre`: the T mask's content-step transport, route (μ).
   -- 2026-12-04 (§5.6 [39] `%` escapes): 197 → 198 — `propertyScanEscapesOk_of_dispatch` holds the `!` arm's `hok`.
   -- 2026-12-05 (item 565): 198 → 199 — `TPendingNode.props_floor` (StreamBridge) holds the property arm's `hok`.
   -- 2026-12-06 (item 566, review): 199 → 200 — `TPendingNode.content_offset_pos` (StreamBridge) holds the content dispatch.
   -- 2026-12-07 (item 586): dispatchContent holders 201 → 203; preprocess holders 268 → 271, edge 19 → 20, chain 5 → 6 —
   -- `docEnd_landing_content`, `content_step_floor`, `content_of_depth0` (StreamBridge).
   "scanNextToken_dispatchContent holders=256 edge=3 chain=1",  -- item 1058: +2, `contentArm`, `content_flag` (CloseKeySide); item 950: +1, `dispatchContent_props_col_lt`; item 931: +1, `noClose_of_aliasOnProp`; item 929: +1, `stayProp_of_full`; item 911: +1, `stayProp_of_crossed`; item 906: +2, `levels_content_of_prefix`, `keySaved_alias`; item 897: +1, `dispatchContent_cur`; item 891: +2, `dispatchContent_sy`, `dispatchContent_low`; item 892: +3, `dispatchContent_amp`, `dispatchContent_da`, `dispatchContent_ar`; item 877: +2, `dispatchContent_pushPlain`, `Keep_dispatchContent`; item 878: +1, `RepInv_dispatchContent`; item 853: +2, `dispatchContent_colon_start`, `NextIsSep.not_dispatch`; item 837: +1, `stayProp_of_dup`; item 823: +3; item 821: +2, `PropsAdjacent`; item 819: +2; item 814: −1, `dispatchContent_restNoOpen` deleted; item 810: +1, `dispatchContent_prop_flags`; item 800: +1, `dispatchContent_blockScalar_stop` (`dispatchContent_blockScalar_at` since item 808); item 769: +2, `danglingPark_of_dispatch_stayRun`, `finishedLast_of_stayProp`; item 759: +1, `dispatchContent_key_pos`; item 751: +1, `danglingPark_of_dispatch_crossed`; item 735: +1, `dispatchContent_keysFrom`; item 727: +1, `levelsOf_dispatchContent`; item 712: +1, `danglingPark_of_dispatch_body`; item 701: +1, `dispatchContent_colon_peekAt`; item 698: +1, `propLast_of_prop`; item 691: +1, `not_nodeLast_of_prop`; item 685: +1, `not_entryLast_of_content`; item 669: +1, `nodeLast_of_content`; item 655: +3, `ValueTail.content_walk`, `content_step`, `content_step_back`;   -- item 638: +1, in the whole-step walk of `ForbiddenFree.lean`;  -- item 635: +1, `keyScalar_of_dispatch`;  -- item 633: +1, `dispatchContent_quoted_possible`
   -- 2026-11-12 (item 487, S3 slice (4) PR 2): preprocess holders 251 → 254 — `tailOf_preprocess_eq`, `contentLead_of_interior`, `accum_step_content_traceK`.
   -- 2026-11-13 (item 489): 254 → 255 — `accum_step_content_pairB` holds `h_preprocess`.
   -- 2026-11-14 (item 490): 255 → 256 — `accum_step_content_pairK` holds `h_preprocess`.
   -- 2026-11-15 (item 520): preprocess 257 → 259 — `accum_step_flow_pairK` and `dispatchFlow_km_faces` hold
   -- `h_preprocess` (the flow fold's two steps); dispatchContent / dispatchBlockIndicators unmoved.
   -- 2026-12-02 (item 551): preprocess holders 261 → 262 — `goOut_preprocess_inFlow` (ContentBridge §10b).
   -- 2026-12-02 (item 552): preprocess holders 262 → 263 — `key_step_coupled` (StreamBridge).
   -- 2026-12-06 (item 568): preprocess holders 265 → 266, edge 18 → 19, chain 4 → 5 — `docEnd_landing` (StreamBridge).
   -- item 666: preprocess holders +8, edge +2, chain +1 — the `[206]` transports of `StreamBridge.lean` (the chain is `flow_route_park`; the others were not read off the census).
   "scanNextToken_preprocess holders=494 edge=31 chain=9"]  -- item 1058: +14, the same fourteen as `DispatchPrice.expectedPerFn` (CloseKeySide); item 1017: +5, `land_of_prop`, `not_runOwed`, `noColon_saved`, `bare_of_prop`, `noColon_of_owed` (ContentTransports); item 1012: +3, `noColon_content`, `prop_step`, `noColon_prop`; item 995: +2, the offset twins `preprocess_saved_key_offset_post`, `preprocess_saved_key_offset`; item 947: +5, `propDup_of_last`, `propOpen_down_of_stayProp`, `not_underRun_of_right`, `right_of_directives`, `level_of_left` of `Proofs/Serialization/TraceOf/ContentTransports.lean`; item 937: +3, `indents_eq_of_right` and the two transports of `Proofs/Serialization/TraceOf/ContentTransports.lean`; item 931: +1, `contentPark_of_unclosable`; item 919: +2, `Kept.preprocess`, `content_offset`; item 906: +5, `quiet_directive`, `marker_outside_flow`, `levelsPre_step`, `levels_content_of_prefix`, `keySaved_alias`; item 897: +1, `preprocess_cur`; item 891: +5, `preprocess_allowed`, `preprocess_runs`, `Inv_scanDocumentEnd`, `Inv_scanDirective`, `Inv_dispatchStructural`; item 892: +1, `preprocess_da`; item 879: +8 (population), the pending-mark and `pendLevels` step lemmas; which eight was not read off the census; item 877: +1, `Keep_preprocess`; item 878: +1, `RepInv_preprocess`; item 866: +1, `level_of_nodeLast_step`; item 864: +2, `underRun_crossed`, `slotStand_of_underRun`; item 857: +3, `underRun_col`, `OpenUnderRun.col`, `PropUnderRun.col`; item 850: +1, `open_step_indents`; item 849: +2, `preprocess_of_line_eq`, `preprocess_saved_key_post`; item 848: +1, `preprocess_line_ge`; item 839: +3, `keyProps_of_props`, `propLanding_sides`, `propKey_of_propKey`; item 838: +1, `keyOnly_of_frames0`; item 823: +6, the key-line lemmas; item 827: +2, `preprocess_fresh_of_flag`, `lineStart_fresh`; item 820: +1, `colon_keyCol`; item 821: +5, `PropsAdjacent`; item 819: +1, `BalInv_preprocess`; item 818: +1, `topLanding_of_nodeLast`; item 817: +2, `flow_open_not_boundary`, `preprocess_indents_or_boundary`; item 816: +2, `block_step_bare`, `stayTop_of_nodeLast_indicator`; item 814: +2, `content_step_parts`, `level_of_nodeLast_content`; item 812: +2, `open_step_parts`, `slotStand_of_nodeLast`; item 810: +3, `anchorHeld_of_flow_step`, `anchorHeld_of_open`, `propOpen_of_stayProp`; item 806: +2 holders (`flowKeyOpen_of_props`, `flowKeyOn_of_propKey`); item 803: +1 holder (`open_step_ivl`); item 775: +2 holders (`slotHeld_of_open`, `flowKeyOnly_open`); item 773: +1 holder (`SlotHeld.preprocess`); item 769: +1 holder (`contentPark_of_dangling`); item 765: +2 holders (`preprocess_saved_key_col_post`, `colonKey_of_seqColumn`); item 761: +3 holders (`colonKey_of_savedBody`, `colonKey_of_valueLine`, `colonKey_of_saved`); item 759: +1 holder (`colonKey_of_multiline`); item 755: +1 holder (`floor_of_right`); item 743: +2 holders (`colon_of_landing`, `colonOpen_of_park`), +1 edge (`colonOpen_of_park`); item 735: +1, `FlowKeyRight.preprocess`; item 733: `colonWalk_of_step`; item 731: +1, `keyStayAt_of_frames0`; item 729: holders +2, `seqAtOpen_of_park`, `seqAt_of_frames0`; item 725: holders +1, `propAhead_of_prop`; item 723: dispatchContent holders +4, preprocess holders +2, `props_step_props` and its three token lemmas; item 722: holders +2, `directive_of_frames0`, `dirInv_of_prefix`; item 712: holders +1, `preprocess_realPrev`; item 709: holders +1, `keyFrames0_of_right`; item 705: holders +2, `contentStay_of_frames0`, `contentOwed_of_frames0`; item 702: holders +3, `dangling_check_of_step`, `dangling_none_of_step`, `landing_ska_col0`; item 689: holders +1, `indicator_of_frames0`; item 681: holders +3, `keyAt_of_content`, `colonKey_of_propKey`, `propColonKey_of_content`;  -- item 678: holders +1, `not_keyOwed`;  -- item 658: holders +2 (`keyColon_of_colonKey` and `colonKey_of_content` take the preprocess step; not read off the census);  -- item 656: holders +1, `flowKeyOn_open`;  -- item 655: holders +4, `ValueTail.preprocess_walk`, `content_step`, `content_step_back`, `dash_open`;   -- item 649: holders +2;  -- item 647: holders +6, edge +1, lemmas of the `[206]` premise that hold the preprocess step (the same six as `DispatchPrice`); which were not read off the census;  -- item 648: holders +2, among the flow-key stack lemmas;   -- item 642: holders +5 (the key-entry lemmas and the flow-key producers), edge 29 → 27 (two key producers take `KeyEntry`);  -- item 638: +1, in the whole-step walk of `ForbiddenFree.lean`;  -- item 635: +1, `keyContentOn_of_props`;  -- item 631: +2, `keyContentOn_of_entry`, `keyContent_of_compact`;  -- item 629: +2, `lineStart_of_indicator`, `lineStart_of_content`;  -- item 625: +6 (304 → 310 on the tree with the sequence-guard lemmas), edge 28 → 29 (one of the six), `levelsOf_keep_keyColon`, `keyColon_of_keyFramesOn`, `keyColon_of_keyStay0`, `keyContentOn_of_landing`, `keyStay_of_finished`, `keyStay_of_frames0`;  -- item 622: 300 → 302, `keyContent_of_park`, `keyContent_of_frames0` (the root lemma renamed `keyContent_of_root`);  -- item 619: 296 → 300, edge 27 → 28 (one of the four), `levelsOf_open_keyColon`, `keyColon_of_keyFrames0`, `keyContent_of_landing`, `keyContent_of_frames0`;  -- item 618: 293 → 296, edge 26 → 27, `colonStay_of_landing` (edge +1), `colonStay_of_finished`, `colonStay_of_frames0`;  -- item 614: 289 → 293, `levelsOf_preprocess_suffix`, `stay_of_landing` (edge +1), `resumeStay_of_finished`, `resumeStay_of_frames0`;  -- item 612: 287 → 289, `marker_of_park`, `marker_of_frames0`;  -- item 609: 285 → 287, `open_of_landing` (edge +1), `nestedOpen_of_park`;  -- item 605: 282 → 285, `slots_of_akpi`, `rootColon_of_landing` (edge +1), `colonOpen_of_frames0`;  -- item 603: 280 → 282, `compactColon_of_block` (edge and chain +1), `levelsOf_open_colon_of_right`; item 600: 278 → 280, `compactOpen_of_block` (edge and chain +1), `indicatorOpen_of_frames0`; item 598: 274 → 278, `levelsOf_open_of_right`, `rootOpen_of_landing`, `rootOpen_of_frames0`, `rootOpen_of_docStart`

/-- **What §1's proofs spend.**  `drop=false` is the non-circularity check
    items 242 and 243 also carry: a measurement of what the escape costs may
    not route through the escape.  `glit=true` records that the span's
    conclusion is the grammar's own literal and not a bespoke relation. -/
def expectedSpend : String := "drop=false glit=true corr=true"

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let (authored, usesVal) := usesAll env
  let mut prods : Std.HashSet Name := {}
  let mut surf : Std.HashSet Name := {}
  for n in authored do
    if ← isProd n then
      prods := prods.insert n
      if (`L4YAML.Surface).isPrefixOf (modOf env n) then surf := surf.insert n
  let mut pop : Array Name := #[]
  for n in authored do
    let uv := usesVal.getD n {}
    if heads.any (fun h => uv.contains h) then pop := pop.push n
  let mut sites : Array Site := #[]
  for n in sorted pop do
    let some ci := env.find? n | continue
    let some val := ci.value? (allowOpaque := true) | continue
    let (_, (hs, _)) ← (walk prods n val).run (#[], {})
    sites := sites ++ hs
  let gotP := s!"pop={pop.size} sites={sites.size}"
  unless gotP == expectedPop do
    throwError "the producer's site population moved:\n  got      {gotP}\n  expected {expectedPop}"
  let cnt (f : Site → Bool) : Nat := (sites.filter f).size
  let gotW := s!"w0={cnt (·.width == some 0)} w1={cnt (·.width == some 1)} \
w2={cnt (·.width == some 2)} unreached={cnt (·.width.isNone)} \
corrBlock={cnt (·.corrBlock > 0)} corrScan={cnt (·.corrScan > 0)}"
  unless gotW == expectedWidth do
    throwError "the gap's width moved:\n  got      {gotW}\n  expected {expectedWidth}"
  let rows := (sites.map render).qsort (· < ·)
  unless rows.toList == expectedSites do
    throwError "the sites moved:\n{String.intercalate "\n" rows.toList}"
  -- §3 the ladder, one pass for the three functions
  let fns : Array Name :=
    #[`L4YAML.Scanner.scanNextToken_dispatchBlockIndicators,
      `L4YAML.Scanner.scanNextToken_dispatchContent,
      `L4YAML.Scanner.scanNextToken_preprocess]
  let mut holders : Array Nat := #[0, 0, 0]
  let mut edges : Array Nat := #[0, 0, 0]
  let mut chains : Array Nat := #[0, 0, 0]
  for n in authored do
    let r ← readDecl surf n
    for i in [0, 1, 2] do
      let f := fns[i]!
      if r.fns.contains f then
        holders := holders.set! i (holders[i]! + 1)
        if r.edgeFns.contains f then edges := edges.set! i (edges[i]! + 1)
        if r.chainFns.contains f then chains := chains.set! i (chains[i]! + 1)
  let ladder : List String :=
    (List.range 3).map fun i =>
      s!"{fns[i]!.getString!} holders={holders[i]!} edge={edges[i]!} chain={chains[i]!}"
  unless ladder == expectedLadder do
    throwError "the ladder moved:\n{String.intercalate "\n" ladder}"
  -- §4 what the proofs spend
  let usedBy (n : Name) : Array Name :=
    match env.find? n with
    | none => #[]
    | some ci => ((ci.value? (allowOpaque := true)).getD (mkConst n)).getUsedConstants
  let deps := usedBy ``cursor_dispatchBI ++ usedBy ``dispatchBI_consumes_one
    ++ usedBy ``dispatchBI_span_glit
  let gotS := s!"drop={deps.contains ``SLYamlStream.scannerDrop} \
glit={deps.contains ``GLit} corr={deps.contains ``ScannerSurfCorr}"
  unless gotS == expectedSpend do
    throwError "the span proofs' dependencies moved:\n  got      {gotS}\n  expected {expectedSpend}"
  logInfo m!"ParkGapWidth {gotP} {gotW} ladder={String.intercalate "|" ladder} {gotS}"

end Tests.Guards.ParkGapWidth
