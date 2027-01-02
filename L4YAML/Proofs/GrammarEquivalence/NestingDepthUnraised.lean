module
public import L4YAML.Parser.TokenParser
public import L4YAML.Proofs.Parser.ParserWellBehaved

@[expose] public section

/-!
# `nestingDepthExceeded` is not raised (item 1038)

`parseDocument` hands `parseNode` the fuel `4 * tokens.size + 4`.  The eighteen functions of the parser's `mutual`
block raise `nestingDepthExceeded` at fuel 0 of the seven that open a node or a collection, and nowhere else; each
token read costs at most three units.  `AllKept fuel` states, for all eighteen at one fuel, that under a bound of
three units a token left the function does not raise it and returns a state on as many tokens, no earlier.
Capstone: `parse_iff_grammar`, leaf `shape.28` of `IffGapCensus`.  Rows: `Tests/AdversarialInstantiation/ShapeFuelRows.lean`.
-/

namespace L4YAML.Tests.Guards.NestingDepthUnraised
open L4YAML L4YAML.TokenParser L4YAML.Proofs.ParserWellBehaved

/-- the tokens left at a state -/
abbrev left (ps : ParseState) : Nat := ps.tokens.size - ps.pos
/-- the tokens left behind the current one -/
abbrev left₁ (ps : ParseState) : Nat := ps.tokens.size - (ps.pos + 1)

/-! ## The functions that take no fuel: no error of theirs is `nestingDepthExceeded` -/

/-- No error of `r` is `nestingDepthExceeded`.  A class, so the walk finds a callee's lemma by instance. -/
class N28 {α : Type} (r : Except ScanError α) : Prop where
  ne : ∀ e, r = .error e → e.ctorIdx ≠ 28

lemma n28_ok {α : Type} (a : α) : N28 (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma n28_pure {α : Type} (a : α) : N28 (pure a : Except ScanError α) := n28_ok a
lemma n28_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : N28 f) (hg : ∀ a, N28 (g a)) : N28 (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ne _ rfl
  | ok a => exact (hg a).ne e h
lemma n28_err {α : Type} {e : ScanError} (h : e.ctorIdx ≠ 28) : N28 (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma n28_throw {α : Type} {e : ScanError} (h : e.ctorIdx ≠ 28) : N28 (throw e : Except ScanError α) := n28_err h
lemma n28_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : N28 r) :
    N28 (Except.error e : Except ScanError β) := n28_err (hr.ne e h)

/-- A `for` over a list: the body's errors are the loop's. -/
lemma n28_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β)) (hf : ∀ a b, N28 (f a b)) :
    ∀ (l : List α) (init : β), N28 (forIn l init f)
  | [], init => by rw [List.forIn_nil]; exact n28_pure _
  | a :: l, init => by
    rw [List.forIn_cons]
    refine n28_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact n28_pure _
    | yield b => exact n28_forIn_list f hf l b

/-- A `for` over a range. -/
lemma n28_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, N28 (f a b)) : N28 (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact n28_forIn_list f hf _ _

open Lean Elab Term Meta in
elab "n28_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``N28 #[mkAppN (mkConst c) xs])

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "n28_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``N28 2 do throwError "n28_have: not `N28`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "n28_have: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``N28 #[(mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``N28 #[mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `N28`, to the end: a result, a bind, a loop, a branch, a callee. -/
macro "n28w" : tactic => `(tactic| (
  repeat' first
    | n28_have
    | (with_reducible exact n28_ok _)
    | (with_reducible exact n28_pure _)
    | ((with_reducible refine n28_err ?_) <;> exact (Nat.ne_of_beq_eq_false rfl))
    | ((with_reducible refine n28_throw ?_) <;> exact (Nat.ne_of_beq_eq_false rfl))
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine n28_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply n28_bind)
    | (with_reducible apply n28_forIn)
    | intro _
    | split))

instance expect_n28 : n28_type% ParseState.expect := by
  intros; unfold ParseState.expect; n28w
instance parseNodeProperties_n28 : n28_type% parseNodeProperties := by
  intros; unfold parseNodeProperties; n28w
instance validateNodeProps_n28 : n28_type% validateNodeProps := by
  intros; unfold validateNodeProps; n28w

/-! ## The eighteen: the bound, the token count and the position -/

/-- `r`, run from `ps`, does not raise `nestingDepthExceeded`, and a state it returns has `ps`'s token count, no earlier. -/
def KeptBy {α : Type} (σ : α → ParseState) (ps : ParseState) (r : Except ScanError α) : Prop :=
  (∀ e, r = .error e → e.ctorIdx ≠ 28) ∧
    ∀ a, r = .ok a → (σ a).tokens.size = ps.tokens.size ∧ ps.pos ≤ (σ a).pos
/-- `KeptBy` for a result whose second component is the state. -/
abbrev Kept {α : Type} (ps : ParseState) (r : Except ScanError (α × ParseState)) : Prop := KeptBy (·.2) ps r

variable {α β : Type} {σ : α → ParseState} {τ : β → ParseState} {ps ps₁ : ParseState}

lemma kept_ok {a : α} (ht : (σ a).tokens.size = ps.tokens.size) (hp : ps.pos ≤ (σ a).pos) :
    KeptBy σ ps (.ok a) := by
  refine And.intro (fun _ h => by cases h) (fun _ h => ?_)
  cases h; exact ⟨ht, hp⟩
lemma kept_err {e : ScanError} (h : e.ctorIdx ≠ 28) : KeptBy σ ps (.error e) :=
  And.intro (fun _ h' => by cases h'; exact h) (fun _ h' => by cases h')
lemma kept_throw {e : ScanError} (h : e.ctorIdx ≠ 28) : KeptBy σ ps (throw e) := kept_err h
/-- a callee's claim, read from an earlier state -/
lemma kept_from {r : Except ScanError α} (h : KeptBy σ ps₁ r) (ht : ps₁.tokens.size = ps.tokens.size)
    (hp : ps.pos ≤ ps₁.pos) : KeptBy σ ps r :=
  And.intro h.1 fun a ha => ⟨(h.2 a ha).1.trans ht, Nat.le_trans hp (h.2 a ha).2⟩
lemma kept_bind {f : Except ScanError α} {g : α → Except ScanError β} (hf : KeptBy σ ps₁ f)
    (hg : ∀ a, (σ a).tokens.size = ps₁.tokens.size → ps₁.pos ≤ (σ a).pos → KeptBy τ ps (g a)) :
    KeptBy τ ps (f >>= g) := by
  cases f with
  | error e => exact And.intro (fun e' h => by cases h; exact hf.1 _ rfl) (fun _ h => by cases h)
  | ok a => exact hg a (hf.2 a rfl).1 (hf.2 a rfl).2
/-- a step that takes no fuel -/
lemma kept_n28 {f : Except ScanError α} {g : α → Except ScanError β} (hf : N28 f)
    (hg : ∀ a, f = .ok a → KeptBy τ ps (g a)) : KeptBy τ ps (f >>= g) := by
  cases f with
  | error e => exact And.intro (fun e' h => by cases h; exact hf.ne _ rfl) (fun _ h => by cases h)
  | ok a => exact hg a rfl
lemma kept_pure {a : α} (ht : (σ a).tokens.size = ps.tokens.size) (hp : ps.pos ≤ (σ a).pos) :
    KeptBy σ ps (pure a) := kept_ok ht hp
lemma pure_bind_eq (a : α) (g : α → Except ScanError β) : (pure a >>= g) = g a := rfl
lemma ok_bind_eq (a : α) (g : α → Except ScanError β) : (Except.ok a >>= g) = g a := rfl

lemma peek_lt {t : YamlToken} (h : ps.peek? = some t) : ps.pos < ps.tokens.size := by
  unfold ParseState.peek? at h; split at h <;> simp_all

/-- `tryConsume`: the count kept, no earlier -/
lemma tc (ps : ParseState) (tok : YamlToken) :
    (ps.tryConsume tok).2.tokens.size = ps.tokens.size ∧ ps.pos ≤ (ps.tryConsume tok).2.pos := by
  unfold ParseState.tryConsume
  split
  · split <;> simp [ParseState.advance]
  · simp
/-- `tryConsume`: one token on where it consumed -/
lemma tc_true {ps : ParseState} {tok : YamlToken} (h : (ps.tryConsume tok).1 = true) :
    (ps.tryConsume tok).2.pos = ps.pos + 1 ∧ ps.pos < ps.tokens.size := by
  unfold ParseState.tryConsume at h ⊢
  split
  · have := peek_lt ‹_›; split <;> simp_all [ParseState.advance]
  · simp_all

/-- `tryConsume .key` at a `key` consumes -/
lemma tc_key {ps : ParseState} (h : ps.peek? = some .key) : (ps.tryConsume .key).1 = true := by
  simp [ParseState.tryConsume, h]

open Lean Elab Tactic Meta in
/-- the facts a bound is read against: `peek_lt` of each `peek? = some _` at hand, `tc` of each `tryConsume` in sight,
`tc_true` of each that consumed or stands at a `key` -/
elab "facts" : tactic => liftMetaTactic fun g => g.withContext do
  let seen ← IO.mkRef (#[] : Array Expr)
  let look (e : Expr) : MetaM Unit := do
    (← instantiateMVars e).forEach' fun s => do
      if s.isAppOfArity ``ParseState.tryConsume 2 && !s.hasLooseBVars then
        unless (← seen.get).contains s do seen.modify (·.push s)
      return true
  let mut pfs : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    look d.type
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && t.appFn!.appArg!.isAppOf ``ParseState.peek? && t.appArg!.isAppOf ``Option.some then
      pfs := pfs.push (← mkAppM ``peek_lt #[d.toExpr])
      try pfs := pfs.push (← mkAppM ``tc_true #[← mkAppM ``tc_key #[d.toExpr]]) catch _ => pure ()
    if t.isAppOfArity ``Eq 3 && (t.find? (·.isConstOf ``ParseState.tryConsume)).isSome then
      try pfs := pfs.push (← mkAppM ``tc_true #[d.toExpr]) catch _ => pure ()
  look (← g.getType)
  for s in ← seen.get do
    pfs := pfs.push (← mkAppM ``tc #[s.appFn!.appArg!, s.appArg!])
  let mut g := g
  for pf in pfs do
    let (_, g') ← (← g.assert `fact (← inferType pf) pf).intro1
    g := g'
  return [g]

/-- the arithmetic of a bound: the facts, the two counts and `advance` unfolded, then `omega` -/
macro "om" : tactic => `(tactic| (first
  | omega
  | (facts; simp only [left, left₁, ParseState.advance, Array.size_push, Array.size_empty, List.size_toArray,
      List.length_nil] at * <;> omega)))

/-- One step per shape of the term under `KeptBy`, to the end: a result, an error other than 28, a callee under
its bound, a bind on a callee, a step that takes no fuel, a branch. -/
macro "kw" : tactic => `(tactic| (
  repeat' first
    | ((with_reducible refine kept_ok ?_ ?_) <;> om)
    | ((with_reducible refine kept_pure ?_ ?_) <;> om)
    | (with_reducible exact kept_err (Nat.ne_of_beq_eq_false rfl))
    | (with_reducible exact kept_throw (Nat.ne_of_beq_eq_false rfl))
    | (with_reducible rw [ok_bind_eq])
    | ((with_reducible apply kept_from); (case h => ((with_reducible apply_assumption) <;> om)); all_goals om)
    | ((with_reducible apply kept_bind); (case hf => ((with_reducible apply_assumption) <;> om)))
    | (with_reducible rw [pure_bind_eq])
    | (intro (x : _ × _ × _); obtain ⟨_, _, _⟩ := x)
    | (intro (x : _ × _); obtain ⟨_, _⟩ := x)
    | intro _
    | dsimp only
    | split
    | ((with_reducible refine kept_n28 ?n ?_); case n => (n28w; done))))

lemma content_kept {fuel : Nat}
    (bseq : ∀ ps, 1 ≤ fuel → 3 * left₁ ps ≤ fuel → Kept ps (parseBlockSequence ps fuel))
    (bmap : ∀ ps, 1 ≤ fuel → 3 * left₁ ps ≤ fuel → Kept ps (parseBlockMapping ps fuel))
    (iseq : ∀ ps, 1 ≤ fuel → 3 * left ps ≤ fuel → Kept ps (parseImplicitBlockSequence ps fuel))
    (fseq : ∀ ps, 3 * left₁ ps + 3 ≤ fuel → Kept ps (parseFlowSequence ps fuel))
    (fmap : ∀ ps, 3 * left₁ ps + 3 ≤ fuel → Kept ps (parseFlowMapping ps fuel))
    (ps : ParseState) (props : NodeProperties) (b : Bool) (h : 3 * left ps ≤ fuel) :
    Kept ps (parseNodeContent ps fuel props b) := by
  unfold parseNodeContent
  kw

lemma node_kept {n : Nat}
    (content : ∀ ps props b, 3 * left ps ≤ n → Kept ps (parseNodeContent ps n props b))
    (ps : ParseState) (h : 3 * left ps ≤ n) : Kept ps (parseNode ps (n + 1)) := by
  unfold parseNode
  dsimp only
  split
  · kw
  · refine kept_n28 inferInstance fun x hP => ?_
    have ht := congrArg Array.size (parseNodeProperties_tokens _ _ _ hP)
    have hp := parseNodeProperties_pos_mono _ _ _ hP
    refine kept_n28 inferInstance fun _ _ => ?_
    refine kept_bind (content x.2 _ _ (by om)) fun a hta hpa => ?_
    exact kept_ok (by rw [applyNodeFinalization_tokens]; om) (by rw [applyNodeFinalization_pos]; om)

lemma bseq_kept {n : Nat}
    (loop : ∀ ps items, 3 * left ps ≤ n + 1 → Kept ps (parseBlockSequenceLoop ps n items))
    (ps : ParseState) (h : 3 * left₁ ps ≤ n + 1) : Kept ps (parseBlockSequence ps (n + 1)) := by
  unfold parseBlockSequence; kw

lemma bseqLoop_kept {n : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ n → Kept ps (parseNode ps n))
    (loop : ∀ ps items, 3 * left ps ≤ n + 1 → Kept ps (parseBlockSequenceLoop ps n items))
    (ps : ParseState) (items : Array YamlValue) (h : 3 * left ps ≤ n + 2) :
    Kept ps (parseBlockSequenceLoop ps (n + 1) items) := by
  unfold parseBlockSequenceLoop
  kw

lemma iseq_kept {n : Nat}
    (loop : ∀ ps items, 3 * left ps ≤ n + 1 → Kept ps (parseImplicitBlockSequenceLoop ps n items))
    (ps : ParseState) (h : 3 * left ps ≤ n + 1) : Kept ps (parseImplicitBlockSequence ps (n + 1)) := by
  unfold parseImplicitBlockSequence; kw

lemma iseqLoop_kept {n : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ n → Kept ps (parseNode ps n))
    (loop : ∀ ps items, 3 * left ps ≤ n + 1 → Kept ps (parseImplicitBlockSequenceLoop ps n items))
    (ps : ParseState) (items : Array YamlValue) (h : 3 * left ps ≤ n + 2) :
    Kept ps (parseImplicitBlockSequenceLoop ps (n + 1) items) := by
  unfold parseImplicitBlockSequenceLoop; kw

lemma bmap_kept {n : Nat}
    (loop : ∀ ps pairs, 3 * left ps ≤ n + 1 → Kept ps (parseBlockMappingLoop ps n pairs))
    (ps : ParseState) (h : 3 * left₁ ps ≤ n + 1) : Kept ps (parseBlockMapping ps (n + 1)) := by
  unfold parseBlockMapping; kw

lemma entryValue_kept {fuel : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseNode ps fuel))
    (ps : ParseState) (b : Bool) (l c : Nat) (h : 3 * left₁ ps + 1 ≤ fuel) :
    Kept ps (parseBlockMappingEntryValue ps fuel b l c) := by
  unfold parseBlockMappingEntryValue; kw

lemma keyEntry_kept {fuel : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseNode ps fuel))
    (entryValue : ∀ ps b l c, 3 * left₁ ps + 1 ≤ fuel → Kept ps (parseBlockMappingEntryValue ps fuel b l c))
    (ps : ParseState) (i : Nat) (h : 3 * left₁ ps + 1 ≤ fuel) :
    KeptBy (·.2.2) ps.advance (handleBlockMappingKeyEntry ps fuel i) := by
  unfold handleBlockMappingKeyEntry; kw

lemma valueEntry_kept {fuel : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseNode ps fuel))
    (ps : ParseState) (i : Nat) (h : 3 * left₁ ps + 1 ≤ fuel) :
    Kept ps.advance (handleBlockMappingValueEntry ps fuel i) := by
  unfold handleBlockMappingValueEntry; kw

lemma bmapLoop_kept {n : Nat}
    (keyEntry : ∀ ps i, 3 * left₁ ps + 1 ≤ n → KeptBy (·.2.2) ps.advance (handleBlockMappingKeyEntry ps n i))
    (valueEntry : ∀ ps i, 3 * left₁ ps + 1 ≤ n → Kept ps.advance (handleBlockMappingValueEntry ps n i))
    (loop : ∀ ps pairs, 3 * left ps ≤ n + 1 → Kept ps (parseBlockMappingLoop ps n pairs))
    (ps : ParseState) (pairs : Array (YamlValue × YamlValue)) (h : 3 * left ps ≤ n + 2) :
    Kept ps (parseBlockMappingLoop ps (n + 1) pairs) := by
  unfold parseBlockMappingLoop; kw

lemma fseq_kept {n : Nat}
    (loop : ∀ ps items, (items.size = 0 → 3 * left ps + 2 ≤ n) → 3 * left ps ≤ n + 1 →
      Kept ps (parseFlowSequenceLoop ps n items))
    (ps : ParseState) (h : 3 * left₁ ps + 2 ≤ n) : Kept ps (parseFlowSequence ps (n + 1)) := by
  unfold parseFlowSequence; kw

lemma fseqLoop_kept {n : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ n → Kept ps (parseNode ps n))
    (single : ∀ ps, 3 * left₁ ps + 2 ≤ n → Kept ps (parseSinglePairMapping ps n))
    (loop : ∀ ps items, (items.size = 0 → 3 * left ps + 2 ≤ n) → 3 * left ps ≤ n + 1 →
      Kept ps (parseFlowSequenceLoop ps n items))
    (ps : ParseState) (items : Array YamlValue) (h₀ : items.size = 0 → 3 * left ps + 1 ≤ n)
    (h : 3 * left ps ≤ n + 2) : Kept ps (parseFlowSequenceLoop ps (n + 1) items) := by
  unfold parseFlowSequenceLoop; kw

lemma fmap_kept {n : Nat}
    (loop : ∀ ps pairs, (pairs.size = 0 → 3 * left ps + 2 ≤ n) → 3 * left ps ≤ n + 1 →
      Kept ps (parseFlowMappingLoop ps n pairs))
    (ps : ParseState) (h : 3 * left₁ ps + 2 ≤ n) : Kept ps (parseFlowMapping ps (n + 1)) := by
  unfold parseFlowMapping; kw

lemma fmapValue_kept {fuel : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseNode ps fuel))
    (ps : ParseState) (p : YamlPath) (k : String) (h : 3 * left₁ ps + 1 ≤ fuel) :
    Kept ps (parseFlowMappingValue ps fuel p k) := by
  unfold parseFlowMappingValue; kw

lemma explicitKey_kept {fuel : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseNode ps fuel))
    (ps : ParseState) (h : 3 * left ps + 1 ≤ fuel) : Kept ps (parseExplicitKey ps fuel) := by
  unfold parseExplicitKey; kw

lemma fmapLoop_kept {n : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ n → Kept ps (parseNode ps n))
    (explicitKey : ∀ ps, 3 * left ps + 1 ≤ n → Kept ps (parseExplicitKey ps n))
    (fmapValue : ∀ ps p k, 3 * left₁ ps + 1 ≤ n → Kept ps (parseFlowMappingValue ps n p k))
    (loop : ∀ ps pairs, (pairs.size = 0 → 3 * left ps + 2 ≤ n) → 3 * left ps ≤ n + 1 →
      Kept ps (parseFlowMappingLoop ps n pairs))
    (ps : ParseState) (pairs : Array (YamlValue × YamlValue)) (h₀ : pairs.size = 0 → 3 * left ps + 1 ≤ n)
    (h : 3 * left ps ≤ n + 2) : Kept ps (parseFlowMappingLoop ps (n + 1) pairs) := by
  unfold parseFlowMappingLoop; kw

lemma single_kept {n : Nat}
    (node : ∀ ps, 3 * left ps + 1 ≤ n → Kept ps (parseNode ps n))
    (ps : ParseState) (h : 3 * left₁ ps + 1 ≤ n) : Kept ps (parseSinglePairMapping ps (n + 1)) := by
  unfold parseSinglePairMapping; kw

/-- The claim for the eighteen functions of the `mutual` block at one fuel. -/
structure AllKept (fuel : Nat) : Prop where
  node : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseNode ps fuel)
  content : ∀ ps props b, 3 * left ps ≤ fuel → Kept ps (parseNodeContent ps fuel props b)
  bseq : ∀ ps, 1 ≤ fuel → 3 * left₁ ps ≤ fuel → Kept ps (parseBlockSequence ps fuel)
  bseqLoop : ∀ ps items, 3 * left ps ≤ fuel + 1 → Kept ps (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ ps, 1 ≤ fuel → 3 * left ps ≤ fuel → Kept ps (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ ps items, 3 * left ps ≤ fuel + 1 → Kept ps (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ ps, 1 ≤ fuel → 3 * left₁ ps ≤ fuel → Kept ps (parseBlockMapping ps fuel)
  entryValue : ∀ ps b l c, 3 * left₁ ps + 1 ≤ fuel → Kept ps (parseBlockMappingEntryValue ps fuel b l c)
  keyEntry : ∀ ps i, 3 * left₁ ps + 1 ≤ fuel → KeptBy (·.2.2) ps.advance (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ ps i, 3 * left₁ ps + 1 ≤ fuel → Kept ps.advance (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ ps pairs, 3 * left ps ≤ fuel + 1 → Kept ps (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ ps, 3 * left₁ ps + 3 ≤ fuel → Kept ps (parseFlowSequence ps fuel)
  fseqLoop : ∀ ps items, (items.size = 0 → 3 * left ps + 2 ≤ fuel) → 3 * left ps ≤ fuel + 1 →
    Kept ps (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ ps, 3 * left₁ ps + 3 ≤ fuel → Kept ps (parseFlowMapping ps fuel)
  fmapValue : ∀ ps p k, 3 * left₁ ps + 1 ≤ fuel → Kept ps (parseFlowMappingValue ps fuel p k)
  explicitKey : ∀ ps, 3 * left ps + 1 ≤ fuel → Kept ps (parseExplicitKey ps fuel)
  fmapLoop : ∀ ps pairs, (pairs.size = 0 → 3 * left ps + 2 ≤ fuel) → 3 * left ps ≤ fuel + 1 →
    Kept ps (parseFlowMappingLoop ps fuel pairs)
  single : ∀ ps, 3 * left₁ ps + 2 ≤ fuel → Kept ps (parseSinglePairMapping ps fuel)

/-- The joint induction on fuel.  At fuel 0 no bound of the seven that raise holds, and the five loops return. -/
lemma all_kept : ∀ fuel, AllKept fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ ps, 3 * left ps + 1 ≤ 0 → Kept ps (parseNode ps 0) := fun _ h => absurd h (by omega)
    have bseq : ∀ ps, 1 ≤ 0 → 3 * left₁ ps ≤ 0 → Kept ps (parseBlockSequence ps 0) := fun _ h => absurd h (by omega)
    have iseq : ∀ ps, 1 ≤ 0 → 3 * left ps ≤ 0 → Kept ps (parseImplicitBlockSequence ps 0) :=
      fun _ h => absurd h (by omega)
    have bmap : ∀ ps, 1 ≤ 0 → 3 * left₁ ps ≤ 0 → Kept ps (parseBlockMapping ps 0) := fun _ h => absurd h (by omega)
    have fseq : ∀ ps, 3 * left₁ ps + 3 ≤ 0 → Kept ps (parseFlowSequence ps 0) := fun _ h => absurd h (by omega)
    have fmap : ∀ ps, 3 * left₁ ps + 3 ≤ 0 → Kept ps (parseFlowMapping ps 0) := fun _ h => absurd h (by omega)
    have entryValue := fun ps b l c => entryValue_kept node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_kept bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; kw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; kw
        keyEntry := keyEntry_kept node entryValue
        valueEntry := valueEntry_kept node
        bmapLoop := by intros; unfold parseBlockMappingLoop; kw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; kw
        fmapValue := fmapValue_kept node
        explicitKey := explicitKey_kept node
        fmapLoop := by intros; unfold parseFlowMappingLoop; kw
        single := fun _ h => absurd h (by omega) }
  | succ n ih =>
    have node : ∀ ps, 3 * left ps + 1 ≤ n + 1 → Kept ps (parseNode ps (n + 1)) :=
      fun ps h => node_kept ih.content ps (by omega)
    have bseq : ∀ ps, 1 ≤ n + 1 → 3 * left₁ ps ≤ n + 1 → Kept ps (parseBlockSequence ps (n + 1)) :=
      fun ps _ h => bseq_kept ih.bseqLoop ps h
    have iseq : ∀ ps, 1 ≤ n + 1 → 3 * left ps ≤ n + 1 → Kept ps (parseImplicitBlockSequence ps (n + 1)) :=
      fun ps _ h => iseq_kept ih.iseqLoop ps h
    have bmap : ∀ ps, 1 ≤ n + 1 → 3 * left₁ ps ≤ n + 1 → Kept ps (parseBlockMapping ps (n + 1)) :=
      fun ps _ h => bmap_kept ih.bmapLoop ps h
    have fseq : ∀ ps, 3 * left₁ ps + 3 ≤ n + 1 → Kept ps (parseFlowSequence ps (n + 1)) :=
      fun ps h => fseq_kept ih.fseqLoop ps (by omega)
    have fmap : ∀ ps, 3 * left₁ ps + 3 ≤ n + 1 → Kept ps (parseFlowMapping ps (n + 1)) :=
      fun ps h => fmap_kept ih.fmapLoop ps (by omega)
    have entryValue := fun ps b l c => entryValue_kept node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_kept bseq bmap iseq fseq fmap
        bseqLoop := fun ps items h => bseqLoop_kept ih.node ih.bseqLoop ps items (by omega)
        iseqLoop := fun ps items h => iseqLoop_kept ih.node ih.iseqLoop ps items (by omega)
        keyEntry := keyEntry_kept node entryValue
        valueEntry := valueEntry_kept node
        bmapLoop := fun ps pairs h => bmapLoop_kept ih.keyEntry ih.valueEntry ih.bmapLoop ps pairs (by omega)
        fseqLoop := fun ps items h₀ h =>
          fseqLoop_kept ih.node ih.single ih.fseqLoop ps items (fun e => by have := h₀ e; omega) (by omega)
        fmapValue := fmapValue_kept node
        explicitKey := explicitKey_kept node
        fmapLoop := fun ps pairs h₀ h =>
          fmapLoop_kept ih.node ih.explicitKey ih.fmapValue ih.fmapLoop ps pairs
            (fun e => by have := h₀ e; omega) (by omega)
        single := fun ps h => single_kept ih.node ps (by omega) }

/-! ## The document and the stream: the fuel `parseDocument` hands over is above the bound -/

/-- `parseNode` at the fuel of `parseDocument`: four units a token of the whole array, and four. -/
instance parseNode_n28 (ps : ParseState) : N28 (parseNode ps (4 * ps.tokens.size + 4)) :=
  ⟨((all_kept _).node ps (by om)).1⟩
instance prepareDocumentState_n28 : n28_type% prepareDocumentState := by
  intros; unfold prepareDocumentState; n28w
instance parseDocument_n28 : n28_type% parseDocument := by
  intros; unfold parseDocument; n28w
instance parseStreamLoop_n28 : n28_type% parseStreamLoop := by
  intro ps docs st fuel
  induction fuel generalizing ps docs st with
  | zero => unfold parseStreamLoop; n28w
  | succ n ih => unfold parseStreamLoop; n28w
instance parseStream_n28 : n28_type% parseStream := by
  intros; unfold parseStream; n28w

/-- `parseStream` does not raise `nestingDepthExceeded`. -/
lemma unraised {tokens : Array (Positioned YamlToken)} {e : ScanError}
    (h : parseStream tokens = .error e) : e.ctorIdx ≠ 28 :=
  (parseStream_n28 tokens false).ne e h

end L4YAML.Tests.Guards.NestingDepthUnraised
