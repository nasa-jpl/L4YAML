module
public import L4YAML.Proofs.Parser.StreamShapeScan
public import L4YAML.Proofs.Parser.ParserNodeProofs

@[expose] public section

/-!
# No node function raises `undefinedAlias` from a state whose aliases are covered (item 1039)

`Tab ts ps`: the state reads `ts`, and each alias at or behind its position has its name in the parser's table
of declared anchors, or stands behind an anchor of its name that is itself at or behind the position.  The
properties stage keeps it on an array with no two adjacent anchors (`PropsShaped`): it declares the one anchor
it passes.  Every other `advance` of the eighteen functions of the `mutual` block is behind a `peek?` that is
not an anchor, and the table only grows; so the walk keeps `Tab`, and the one site that raises constructor 41,
the alias arm of `parseNode`, reads an alias at the position, whose name is then in the table.

The walk is `UndeclaredTagHandleRefusedNode`'s with the frame replaced by `Tab`.  Nothing is paid here: the
document, the stream loop and the leaf `shape.41` are a later item's.
Capstone: `parse_iff_grammar`.  Rows: `Tests/AdversarialInstantiation/AliasRows.lean` (`P1039 G`, `H`).
-/

namespace L4YAML.Tests.Guards.UndefinedAliasUnraisedNode
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar (Toks tok)
open L4YAML.Proofs.StreamShape (PropsShaped isAnchor isTag peek_tok)

/-- A state of the walk: it reads `ts`, and each alias at or behind it is in the table or behind an anchor of
its name that is at or behind the state. -/
def Tab (ts : Toks) (ps : ParseState) : Prop :=
  ps.tokens = ts ∧ ∀ i n, ps.pos ≤ i → tok ts i = some (.alias n) →
    n ∈ ps.declaredAnchors ∨ ∃ j, ps.pos ≤ j ∧ j < i ∧ tok ts j = some (.anchor n)

variable {ts : Toks}

/-- From a state to a later one on the same array whose table kept its names and took the anchors passed. -/
lemma Tab.step {ps p' : ParseState} (hk : Tab ts ps) (ht : p'.tokens = ts) (hp : ps.pos ≤ p'.pos)
    (hd : ∀ n, n ∈ ps.declaredAnchors → n ∈ p'.declaredAnchors)
    (ha : ∀ j n, ps.pos ≤ j → j < p'.pos → tok ts j = some (.anchor n) → n ∈ p'.declaredAnchors) :
    Tab ts p' := by
  refine ⟨ht, fun i n hi hal => ?_⟩
  rcases hk.2 i n (Nat.le_trans hp hi) hal with h | ⟨j, h1, h2, h3⟩
  · exact Or.inl (hd n h)
  · rcases Nat.lt_or_ge j p'.pos with hj | hj
    · exact Or.inl (ha j n h1 hj h3)
    · exact Or.inr ⟨j, hj, h2, h3⟩

/-- The alias arm's guard does not fire. -/
lemma Tab.alias {ps : ParseState} {n : String} (hk : Tab ts ps) (hp : ps.peek? = some (.alias n)) :
    (!ps.declaredIndex.contains n) = false := by
  rw [peek_tok hk.1] at hp
  rcases hk.2 ps.pos n (Nat.le_refl _) hp with h | ⟨j, h1, h2, -⟩
  · simp [(DeclaredIndex.contains_iff _ _).2 h]
  · omega

lemma advance_ks {ps : ParseState} {t : YamlToken} (hp : ps.peek? = some t)
    (hd : isAnchor (some t) = false) : Tab ts ps → Tab ts ps.advance := fun hk => by
  refine hk.step hk.1 (Nat.le_succ _) (fun _ h => h) fun j n h1 h2 h3 => ?_
  have hj : j = ps.pos := by have : ps.advance.pos = ps.pos + 1 := rfl; omega
  rw [hj, ← peek_tok hk.1, hp] at h3
  cases h3; simp [isAnchor] at hd

lemma tryConsume_ks {ps ps' : ParseState} {t : YamlToken} {b : Bool}
    (h : ps.tryConsume t = (b, ps')) (hd : isAnchor (some t) = false) : Tab ts ps → Tab ts ps' := by
  intro hk
  rcases Proofs.Serialization.ParseCheckFrom.tryConsume_eq ps t b ps' h with ⟨-, rfl, -⟩ | ⟨-, hp, rfl⟩
  · exact hk
  · exact advance_ks hp hd hk

lemma tryConsume_snd (ps : ParseState) (t : YamlToken) (hd : isAnchor (some t) = false)
    (hk : Tab ts ps) : Tab ts (ps.tryConsume t).2 := tryConsume_ks rfl hd hk

lemma finalize_ks {ps : ParseState} (val : YamlValue) (props : NodeProperties) (p : YamlPos) :
    Tab ts ps → Tab ts (applyNodeFinalization val ps props p).2 := fun hk =>
  hk.step ((Proofs.ParserWellBehaved.applyNodeFinalization_tokens ..).trans hk.1)
    (by rw [Proofs.ParserWellBehaved.applyNodeFinalization_pos]; exact Nat.le_refl _)
    (fun n h => by rw [Proofs.ParserNodeProofs.applyNodeFinalization_decls]; exact h)
    (fun j n h1 h2 _ => by rw [Proofs.ParserWellBehaved.applyNodeFinalization_pos] at h2; omega)

@[simp] lemma peek_path (ps : ParseState) (p : YamlPath) : ({ ps with currentPath := p } : ParseState).peek? = ps.peek? := rfl
@[simp] lemma ks_path (ps : ParseState) (p : YamlPath) : Tab ts { ps with currentPath := p } ↔ Tab ts ps := Iff.rfl
@[simp] lemma ks_nodePositions (ps : ParseState) p : Tab ts { ps with nodePositions := p } ↔ Tab ts ps := Iff.rfl

/-- No error of `r` is constructor 41, and a result of `r` has `Q`. -/
structure Ok {α : Type} (Q : α → Prop) (r : Except ScanError α) : Prop where
  err : ∀ e, r = .error e → e.ctorIdx ≠ 41
  post : ∀ a, r = .ok a → Q a

set_option hygiene false in
/-- An accepted branch of `props_spec`: the start moved by at most two properties, the anchor passed declared. -/
local macro "pfin" : tactic => `(tactic| (
  refine ⟨fun e h => by simp at h, fun a h => ?_⟩
  simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
  subst h
  refine Tab.step ‹Tab _ _› ‹_› (by simp [ParseState.advance, ParseState.declareAnchorOpt] <;> omega) ?_ ?_
  · intro n hn
    simp [ParseState.advance, ParseState.declareAnchorOpt, ParseState.declareAnchor, hn]
  · intro j n hj1 hj2 hj
    simp only [ParseState.advance, ParseState.declareAnchorOpt, ParseState.declareAnchor_pos] at hj2
    first
      | (exfalso; omega)
      | (have hj' : j = ps.pos ∨ j = ps.pos + 1 := by omega
         rcases hj' with rfl | rfl <;>
           first
             | (exfalso; omega)
             | (simp_all [ParseState.advance, ParseState.declareAnchorOpt, ParseState.declareAnchor]; done))))

/-- A branch of `props_spec` refused with 39. -/
local macro "p39" : tactic =>
  `(tactic| exact ⟨fun e h => by cases h; simp [ScanError.ctorIdx], fun a h => by simp at h⟩)

set_option maxHeartbeats 3200000 in
/-- The properties stage: no 41, and `Tab` again one or two properties on. -/
lemma props_spec (hP : PropsShaped ts) {ps : ParseState} (hk : Tab ts ps) :
    Ok (fun a => Tab ts a.2) (parseNodeProperties ps) := by
  have ht := hk.1
  have hpk1 : ps.peek? = tok ts ps.pos := peek_tok ht
  have hpk2 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  have hA := (hP ps.pos).1
  unfold parseNodeProperties
  dsimp only []
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = [0, 1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
  rw [hpk1]
  cases h1 : tok ts ps.pos with
  | none => pfin
  | some t =>
    cases t
    case anchor n =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2]
      cases h2 : tok ts (ps.pos + 1) with
      | none => pfin
      | some t2 =>
        cases t2
        case anchor => exact absurd ⟨by simp [h1, isAnchor], by simp [h2, isAnchor]⟩ hA
        case tag hd2 sf2 =>
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte]
          · rcases Decidable.em ((!ps.advance.tagHandles.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
              simp only [hany2, Bool.false_eq_true, ↓reduceIte]
            · p39
            · pfin
          · pfin
        all_goals pfin
    case tag hd1 sf =>
      rcases Decidable.em ((hd1 != "" && hd1 != "!" && hd1 != "!!") = true) with hb1 | hb1 <;>
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      · rcases Decidable.em ((!ps.tagHandles.any fun x => x.fst == hd1) = true) with hany1 | hany1 <;>
          simp only [hany1, Bool.false_eq_true, ↓reduceIte]
        · p39
        · simp only [hpk2]
          cases h2 : tok ts (ps.pos + 1) with
          | none => pfin
          | some t2 =>
            cases t2
            case anchor => pfin
            case tag hd2 sf2 =>
              rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
                simp only [hb2, Bool.false_eq_true, ↓reduceIte]
              · rcases Decidable.em ((!ps.advance.tagHandles.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
                  simp only [hany2, Bool.false_eq_true, ↓reduceIte]
                · p39
                · pfin
              · pfin
            all_goals pfin
      · simp only [hpk2]
        cases h2 : tok ts (ps.pos + 1) with
        | none => pfin
        | some t2 =>
          cases t2
          case anchor => pfin
          case tag hd2 sf2 =>
            rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
              simp only [hb2, Bool.false_eq_true, ↓reduceIte]
            · rcases Decidable.em ((!ps.advance.tagHandles.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
                simp only [hany2, Bool.false_eq_true, ↓reduceIte]
              · p39
              · pfin
            · pfin
          all_goals pfin
    all_goals pfin

/-- The parse state a result ends in. -/
class Last (α : Type) where
  st : α → ParseState
instance : Last ParseState := ⟨id⟩
instance {α β : Type} [Last β] : Last (α × β) := ⟨fun p => Last.st p.2⟩

/-- The result's state is a state of the walk. -/
def K {α : Type} [Last α] (ts : Toks) (a : α) : Prop := Tab ts (Last.st a)

lemma ok_ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok Q (Except.ok a) :=
  ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩
lemma ok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok Q (pure a : Except ScanError α) := ok_ok h
lemma ok_err {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ 41) :
    Ok Q (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩
lemma ok_throw {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ 41) :
    Ok Q (throw e : Except ScanError α) := ok_err h
lemma ok_bind {α β : Type} {Q' : α → Prop} {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok Q' f) (hg : ∀ a, f = .ok a → Q' a → Ok Q (g a)) :
    Ok Q (f >>= g) := by
  cases f with
  | error e => exact ⟨fun _ h => (by cases h; exact hf.err _ rfl), fun _ h => (by cases h)⟩
  | ok a => exact hg a rfl (hf.post a rfl)
lemma ok_bindK {α β : Type} [Last α] (ts : Toks) {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok (K ts) f) (hg : ∀ a, f = .ok a → K ts a → Ok Q (g a)) :
    Ok Q (f >>= g) :=
  ok_bind hf hg
lemma ok_of_eq {α β : Type} {Q' : α → Prop} {Q : β → Prop} {r : Except ScanError α} {e : ScanError}
    (h : r = .error e) (hr : Ok Q' r) : Ok Q (Except.error e : Except ScanError β) :=
  ⟨fun _ h' => (by cases h'; exact hr.err e h), fun _ h' => (by cases h')⟩

/-- A `for` over a list whose body raises no 41. -/
lemma ok_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β))
    (hf : ∀ a b, Ok (fun _ => True) (f a b)) :
    ∀ (l : List α) (init : β), Ok (fun _ => True) (forIn l init f)
  | [], init => by rw [List.forIn_nil]; exact ok_pure trivial
  | a :: l, init => by
    rw [List.forIn_cons]
    refine ok_bind (hf a init) fun r _ _ => ?_
    cases r with
    | done b => exact ok_pure trivial
    | yield b => exact ok_forIn_list f hf l b

lemma ok_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, Ok (fun _ => True) (f a b)) : Ok (fun _ => True) (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ok_forIn_list f hf _ _

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out (its states are covered), any other value is put in -/
elab "dok_have " t:ident : tactic => do
  let cE ← elabTerm t none
  liftMetaTactic fun g => g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``Ok 3 do throwError "dok_have: not `Ok`"
    let okf := tgt.appFn!
    let arg := tgt.appArg!.consumeMData
    if arg.isHeadBetaTarget then
      return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
    let .letE n t v b _ := arg | throwError "dok_have: no `have`"
    let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
    unless isJp do
      return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
    let claim (f : Expr) : MetaM Expr := forallTelescope t fun xs _ => do
      let mut body := mkApp okf (mkAppN f xs).headBeta
      for x in xs.reverse do
        try
          let k ← mkAppOptM ``K #[none, none, cE, x]
          body ← mkArrow k body
        catch _ => pure ()
      mkForallFVars xs body
    let hT ← claim v
    let g1 ← mkFreshExprSyntheticOpaqueMVar hT
    let newT ← withLocalDeclD n t fun jp => do
      mkForallFVars #[jp] (← mkArrow (← claim jp) (mkApp okf (b.instantiate1 jp)))
    let g2 ← mkFreshExprSyntheticOpaqueMVar newT
    g.assign (mkApp2 g2 v g1)
    return [g1.mvarId!, g2.mvarId!]

open Lean Elab Tactic Meta in
/-- every `peek? = some _` and `tryConsume _ = _` of the context, read as a step of the walk -/
elab "kfacts" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.appFn!.appArg!
      if lhs.isAppOf ``ParseState.peek? then
        try evalTactic (← `(tactic| have := @advance_ks ‹Toks› _ _ $(mkIdent d.userName) rfl)) catch _ => pure ()
      else if lhs.isAppOf ``ParseState.tryConsume then
        try evalTactic (← `(tactic| have := @tryConsume_ks ‹Toks› _ _ _ _ $(mkIdent d.userName) rfl)) catch _ => pure ()

/-- A state is covered: off the hypotheses, through `advance`, `tryConsume`, a field update, the finalization. -/
macro "ktok" : tactic => `(tactic| (
  try simp only [K, Last.st, id] at *
  repeat' split
  all_goals first
    | trivial
    | assumption
    | (kfacts; have htry := @tryConsume_snd ‹Toks›; simp_all [finalize_ks, isAnchor]; done)
    | (kfacts; have htry := @tryConsume_snd ‹Toks›; have hfin := @finalize_ks ‹Toks›
       simp_all [Tab, isAnchor]; done)))

/-- One step per shape of the term under `Ok`, to the end. -/
macro "dokw" c:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $c
    | ((with_reducible refine ok_ok ?_) <;> ktok)
    | ((with_reducible refine ok_pure ?_) <;> ktok)
    | ((with_reducible refine ok_err ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | ((with_reducible refine ok_throw ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (exfalso; simp only [K, Last.st, id] at *; exact absurd ‹(!_) = true› (by rw [Tab.alias ‹Tab _ _› ‹_›]; simp); done)
    | (apply_assumption <;> ktok)
    | ((with_reducible refine @ok_bindK _ _ ?inst $c _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

lemma props_ok (hP : PropsShaped ts) {ps : ParseState} (hk : K ts ps) : Ok (K ts) (parseNodeProperties ps) :=
  ⟨(props_spec hP hk).1, (props_spec hP hk).2⟩

lemma validate_ok (_ts : Toks) {ps : ParseState} (pre : Nat) (props : NodeProperties) :
    Ok (fun _ => True) (validateNodeProps ps pre props) := by
  unfold validateNodeProps; dokw _ts

/-- The claim for the eighteen functions of the `mutual` block at one fuel, at covered states; the seven
that advance on their caller's match take that match as a premise. -/
structure AllOk (ts : Toks) (fuel : Nat) : Prop where
  node : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps fuel)
  content : ∀ (ps : ParseState) props b, K ts ps → Ok (K ts) (parseNodeContent ps fuel props b)
  bseq : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockSequenceStart → Ok (K ts) (parseBlockSequence ps fuel)
  bseqLoop : ∀ (ps : ParseState) items, K ts ps → Ok (K ts) (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ (ps : ParseState) items, K ts ps → Ok (K ts) (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockMappingStart → Ok (K ts) (parseBlockMapping ps fuel)
  entryValue : ∀ (ps : ParseState) b l k, K ts ps → Ok (K ts) (parseBlockMappingEntryValue ps fuel b l k)
  keyEntry : ∀ (ps : ParseState) i, K ts ps → ps.peek? = some .key → Ok (K ts) (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ (ps : ParseState) i, K ts ps → ps.peek? = some .value → Ok (K ts) (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ (ps : ParseState) pairs, K ts ps → Ok (K ts) (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowSequenceStart → Ok (K ts) (parseFlowSequence ps fuel)
  fseqLoop : ∀ (ps : ParseState) items, K ts ps → Ok (K ts) (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowMappingStart → Ok (K ts) (parseFlowMapping ps fuel)
  fmapValue : ∀ (ps : ParseState) p k, K ts ps → Ok (K ts) (parseFlowMappingValue ps fuel p k)
  explicitKey : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseExplicitKey ps fuel)
  fmapLoop : ∀ (ps : ParseState) pairs, K ts ps → Ok (K ts) (parseFlowMappingLoop ps fuel pairs)
  single : ∀ (ps : ParseState), K ts ps → ps.peek? = some .key → Ok (K ts) (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockSequenceStart → Ok (K ts) (parseBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockMappingStart → Ok (K ts) (parseBlockMapping ps fuel)) (_ : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseImplicitBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowSequenceStart → Ok (K ts) (parseFlowSequence ps fuel)) (_ : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowMappingStart → Ok (K ts) (parseFlowMapping ps fuel)) :
    ∀ (ps : ParseState) props b, K ts ps → Ok (K ts) (parseNodeContent ps fuel props b) := by
  intros; unfold parseNodeContent; dokw ts
lemma entryValue_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) b l k, K ts ps → Ok (K ts) (parseBlockMappingEntryValue ps fuel b l k) := by
  intros; unfold parseBlockMappingEntryValue; dokw ts
lemma keyEntry_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps fuel)) (_ : ∀ (ps : ParseState) b l k, K ts ps → Ok (K ts) (parseBlockMappingEntryValue ps fuel b l k)) :
    ∀ (ps : ParseState) i, K ts ps → ps.peek? = some .key → Ok (K ts) (handleBlockMappingKeyEntry ps fuel i) := by
  intros; unfold handleBlockMappingKeyEntry; dokw ts
lemma valueEntry_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, K ts ps → ps.peek? = some .value → Ok (K ts) (handleBlockMappingValueEntry ps fuel i) := by
  intros; unfold handleBlockMappingValueEntry; dokw ts
lemma fmapValue_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) p k, K ts ps → Ok (K ts) (parseFlowMappingValue ps fuel p k) := by
  intros; unfold parseFlowMappingValue; dokw ts
lemma explicitKey_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseExplicitKey ps fuel) := by
  intros; unfold parseExplicitKey; dokw ts

set_option maxHeartbeats 1600000 in
/-- The joint induction on fuel. -/
lemma all_ok (hP : PropsShaped ts) : ∀ fuel, AllOk ts fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have props := fun (ps : ParseState) (h : K ts ps) => props_ok hP h
    have validate := fun (ps : ParseState) pre props => validate_ok ts (ps := ps) pre props
    have node : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps 0) := by
      intros; unfold parseNode; dokw ts
    have bseq : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockSequenceStart → Ok (K ts) (parseBlockSequence ps 0) := by
      intros; unfold parseBlockSequence; dokw ts
    have iseq : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseImplicitBlockSequence ps 0) := by
      intros; unfold parseImplicitBlockSequence; dokw ts
    have bmap : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockMappingStart → Ok (K ts) (parseBlockMapping ps 0) := by
      intros; unfold parseBlockMapping; dokw ts
    have fseq : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowSequenceStart → Ok (K ts) (parseFlowSequence ps 0) := by
      intros; unfold parseFlowSequence; dokw ts
    have fmap : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowMappingStart → Ok (K ts) (parseFlowMapping ps 0) := by
      intros; unfold parseFlowMapping; dokw ts
    have entryValue := entryValue_ok hP node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok hP bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok hP node entryValue
        valueEntry := valueEntry_ok hP node
        fmapValue := fmapValue_ok hP node
        explicitKey := explicitKey_ok hP node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw ts
        bmapLoop := by intros; unfold parseBlockMappingLoop; dokw ts
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw ts
        single := by intros; unfold parseSinglePairMapping; dokw ts }
  | succ n ih =>
    have props := fun (ps : ParseState) (h : K ts ps) => props_ok hP h
    have validate := fun (ps : ParseState) pre props => validate_ok ts (ps := ps) pre props
    have n_node := ih.node
    have n_content := ih.content
    have n_bseqLoop := ih.bseqLoop
    have n_iseqLoop := ih.iseqLoop
    have n_keyEntry := ih.keyEntry
    have n_valueEntry := ih.valueEntry
    have n_bmapLoop := ih.bmapLoop
    have n_fseqLoop := ih.fseqLoop
    have n_fmapValue := ih.fmapValue
    have n_explicitKey := ih.explicitKey
    have n_fmapLoop := ih.fmapLoop
    have n_single := ih.single
    have node : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseNode ps (n + 1)) := by
      intros; unfold parseNode; dokw ts
    have bseq : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockSequenceStart → Ok (K ts) (parseBlockSequence ps (n + 1)) := by
      intros; unfold parseBlockSequence; dokw ts
    have iseq : ∀ (ps : ParseState), K ts ps → Ok (K ts) (parseImplicitBlockSequence ps (n + 1)) := by
      intros; unfold parseImplicitBlockSequence; dokw ts
    have bmap : ∀ (ps : ParseState), K ts ps → ps.peek? = some .blockMappingStart → Ok (K ts) (parseBlockMapping ps (n + 1)) := by
      intros; unfold parseBlockMapping; dokw ts
    have fseq : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowSequenceStart → Ok (K ts) (parseFlowSequence ps (n + 1)) := by
      intros; unfold parseFlowSequence; dokw ts
    have fmap : ∀ (ps : ParseState), K ts ps → ps.peek? = some .flowMappingStart → Ok (K ts) (parseFlowMapping ps (n + 1)) := by
      intros; unfold parseFlowMapping; dokw ts
    have entryValue := entryValue_ok hP node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok hP bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok hP node entryValue
        valueEntry := valueEntry_ok hP node
        fmapValue := fmapValue_ok hP node
        explicitKey := explicitKey_ok hP node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw ts
        bmapLoop := by intros; unfold parseBlockMappingLoop; dokw ts
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw ts
        single := by intros; unfold parseSinglePairMapping; dokw ts }

/-- **The node line**: from a covered state on an array of the anchor shape, `parseNode` raises no 41. -/
lemma node_unraised (hP : PropsShaped ts) {ps : ParseState} {fuel : Nat} {e : ScanError} (hk : Tab ts ps)
    (h : parseNode ps fuel = .error e) : e.ctorIdx ≠ 41 :=
  ((all_ok hP fuel).node ps hk).err e h

/-- An accepted node ends in a covered state. -/
lemma node_ok (hP : PropsShaped ts) {ps ps' : ParseState} {fuel : Nat} {v : YamlValue} (hk : Tab ts ps)
    (h : parseNode ps fuel = .ok (v, ps')) : Tab ts ps' :=
  ((all_ok hP fuel).node ps hk).post _ h

end L4YAML.Tests.Guards.UndefinedAliasUnraisedNode
