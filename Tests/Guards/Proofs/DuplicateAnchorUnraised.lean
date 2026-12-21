import L4YAML.Proofs.Parser.StreamShapeScan

/-!
# `duplicateAnchor` is not raised on scanned tokens (item 833)

`validateNodeProps` raises `duplicateAnchor` only under `hadDuplicateAnchor`, and `parseNodeProperties`,
a loop of two steps, sets that flag only when both tokens it reads are anchors (`flag_adjacent`).
`PropsShaped` (no two adjacent anchors, which `scanFiltered_PropsShaped` gives of every scan) refuses
that, so `unraised` holds at every `PropsShaped` token array.  The walk is `ParseRaised`'s, carrying
`ps.tokens = ts` through the eighteen functions of the `mutual` block so the fact reaches every node.
-/

namespace L4YAML.Tests.Guards.DuplicateAnchorUnraised
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar L4YAML.Proofs.StreamShape

/-- The parse state a result ends in. -/
class Last (α : Type) where
  st : α → ParseState
instance : Last ParseState := ⟨id⟩
instance {α β : Type} [Last β] : Last (α × β) := ⟨fun p => Last.st p.2⟩

/-- The result's state reads the token array `ts`. -/
def K {α : Type} [Last α] (ts : Toks) (a : α) : Prop := (Last.st a).tokens = ts

/-- No error of `r` is `duplicateAnchor` (constructor 31), and a result of `r` has `Q`. -/
structure Ok {α : Type} (Q : α → Prop) (r : Except ScanError α) : Prop where
  err : ∀ e, r = .error e → e.ctorIdx ≠ 31
  post : ∀ a, r = .ok a → Q a

lemma ok_ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok Q (Except.ok a) :=
  ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩
lemma ok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok Q (pure a : Except ScanError α) := ok_ok h
lemma ok_err {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ 31) :
    Ok Q (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩
lemma ok_throw {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ 31) :
    Ok Q (throw e : Except ScanError α) := ok_err h
lemma ok_bind {α β : Type} {Q' : α → Prop} {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok Q' f) (hg : ∀ a, f = .ok a → Q' a → Ok Q (g a)) : Ok Q (f >>= g) := by
  cases f with
  | error e => exact ⟨fun _ h => (by cases h; exact hf.err _ rfl), fun _ h => (by cases h)⟩
  | ok a => exact hg a rfl (hf.post a rfl)
lemma ok_bindK {α β : Type} [Last α] (ts : Toks) {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok (K ts) f) (hg : ∀ a, f = .ok a → K ts a → Ok Q (g a)) : Ok Q (f >>= g) :=
  ok_bind hf hg
lemma ok_of_eq {α β : Type} {Q' : α → Prop} {Q : β → Prop} {r : Except ScanError α} {e : ScanError}
    (h : r = .error e) (hr : Ok Q' r) : Ok Q (Except.error e : Except ScanError β) := ok_err (hr.err e h)
lemma Ok.weaken {α : Type} {Q : α → Prop} {r : Except ScanError α} (h : Ok Q r) : Ok (fun _ => True) r :=
  ⟨h.err, fun _ _ => trivial⟩

/-- A `for` over a list whose body raises no 31. -/
lemma ok_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β))
    (hf : ∀ a b, Ok (fun _ => True) (f a b)) : ∀ (l : List α) (init : β), Ok (fun _ => True) (forIn l init f)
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

lemma tryConsume_tok {ps ps' : ParseState} {t : YamlToken} {c : Bool} (h : ps.tryConsume t = (c, ps')) :
    ps'.tokens = ps.tokens := by
  have := Proofs.ParserWellBehaved.tryConsume_tokens ps t
  rw [h] at this; exact this

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out (its states read `ts`), any other value is put in -/
elab "dok_have " t:ident : tactic => do
  let tsE ← elabTerm t none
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
          let k ← mkAppOptM ``K #[none, none, tsE, x]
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

/-- A state reads `ts`: off the hypotheses, through `advance`, `tryConsume`, a field update, the finalization. -/
macro "ktok" : tactic => `(tactic| (
  repeat (have := tryConsume_tok ‹ParseState.tryConsume _ _ = _›; clear ‹ParseState.tryConsume _ _ = _›)
  try simp only [K, Last.st, id] at *
  repeat' split
  all_goals first
    | trivial
    | assumption
    | (simp_all [ParseState.advance, Proofs.ParserWellBehaved.tryConsume_tokens,
        Proofs.ParserWellBehaved.applyNodeFinalization_tokens]; done)))

/-- One step per shape of the term under `Ok`, to the end; a state's tokens are closed by `ktok`. -/
macro "dokw0" ts:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $ts
    | ((with_reducible refine ok_ok ?_) <;> ktok)
    | ((with_reducible refine ok_pure ?_) <;> ktok)
    | ((with_reducible refine ok_err ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | ((with_reducible refine ok_throw ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> ktok)
    | ((with_reducible refine @ok_bindK _ _ ?inst $ts _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

variable {ts : Toks}

lemma expect_ok {ps : ParseState} (ht : ps.tokens = ts) (tok : YamlToken) (desc : String) :
    Ok (K ts) (ps.expect tok desc) := by
  unfold ParseState.expect; dokw0 ts

lemma props_ok {ps : ParseState} (ht : ps.tokens = ts) : Ok (K ts) (parseNodeProperties ps) := by
  have h : Ok (fun _ => True) (parseNodeProperties ps) := by unfold parseNodeProperties; dokw0 ts
  exact ⟨h.err, fun a ha => (Proofs.ParserWellBehaved.parseNodeProperties_tokens ps a.1 a.2 ha).trans ht⟩

/-- The flag is set only when both tokens the loop reads are anchors. -/
lemma flag_adjacent {ps ps' : ParseState} {props : NodeProperties}
    (h : parseNodeProperties ps = .ok (props, ps')) (ht : ps.tokens = ts) (hd : props.hadDuplicateAnchor = true) :
    Proofs.StreamShape.isAnchor (tok ts ps.pos) = true ∧ Proofs.StreamShape.isAnchor (tok ts (ps.pos + 1)) = true := by
  have hpk1 : ps.peek? = tok ts ps.pos := peek_tok ht
  have hpk2 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  unfold parseNodeProperties at h
  dsimp only [] at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = [0, 1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure] at h
  rw [hpk1] at h
  cases h1 : tok ts ps.pos with
  | none =>
    simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp at hd
  | some t =>
    cases t <;> simp only [h1] at h
    case anchor n =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2] at h
      cases h2 : tok ts (ps.pos + 1) with
      | none =>
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp at hd
      | some t2 =>
        cases t2 <;> simp only [h2] at h
        case anchor => simp [Proofs.StreamShape.isAnchor]
        case tag hd2 sf2 =>
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
              with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
            · simp at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp at hd
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp at hd
        all_goals
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp at hd
    case tag hd1 sf =>
      rcases Decidable.em ((hd1 != "" && hd1 != "!" && hd1 != "!!") = true) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      · rcases Decidable.em ((!ps.tagHandles.any fun x => x.fst == hd1) = true) with hany | hany <;>
          simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        · simp only [hpk2] at h
          cases h2 : tok ts (ps.pos + 1) with
          | none =>
            simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp at hd
          | some t2 =>
            cases t2 <;> simp only [h2, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at h
            case tag hd2 sf2 =>
              rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
                simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
              · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
                  with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
                · simp at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  simp at hd
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp at hd
            all_goals
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp at hd
      · simp only [hpk2] at h
        cases h2 : tok ts (ps.pos + 1) with
        | none =>
          simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp at hd
        | some t2 =>
          cases t2 <;> simp only [h2, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte] at h
          case tag hd2 sf2 =>
            rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
              simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
            · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
                with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
              · simp at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp at hd
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp at hd
          all_goals
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp at hd
    all_goals
      simp only [ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hd

/-- Behind the properties of a `PropsShaped` array, `validateNodeProps` does not raise 31. -/
lemma validate_ok (hP : PropsShaped ts) {ps ps' : ParseState} {props : NodeProperties} (ht : ps.tokens = ts)
    (h : parseNodeProperties ps = .ok (props, ps')) (pre : Nat) :
    Ok (fun _ => True) (validateNodeProps ps' pre props) := by
  have hd : ¬ props.hadDuplicateAnchor = true := fun hd => (hP ps.pos).1 (flag_adjacent h ht hd)
  unfold validateNodeProps; dokw0 ts

/-- One step per shape of the term under `Ok`, to the end; a state's tokens are closed by `ktok`. -/
macro "dokw" ts:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $ts
    | ((with_reducible refine ok_ok ?_) <;> ktok)
    | ((with_reducible refine ok_pure ?_) <;> ktok)
    | ((with_reducible refine ok_err ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | ((with_reducible refine ok_throw ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> ktok)
    | ((with_reducible refine props_ok ?_) <;> ktok)
    | ((with_reducible refine expect_ok ?_ _ _) <;> ktok)
    | (with_reducible refine validate_ok ‹PropsShaped _› (ps := _) ?_ ‹_› _ <;> ktok)
    | ((with_reducible refine @ok_bindK _ _ ?inst $ts _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

/-- The claim for the eighteen functions of the `mutual` block at one fuel, at states reading `ts`. -/
structure AllOk (ts : Toks) (fuel : Nat) : Prop where
  node : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps fuel)
  content : ∀ (ps : ParseState) props b, ps.tokens = ts → Ok (K ts) (parseNodeContent ps fuel props b)
  bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockSequence ps fuel)
  bseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok (K ts) (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok (K ts) (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockMapping ps fuel)
  entryValue : ∀ (ps : ParseState) b l c, ps.tokens = ts → Ok (K ts) (parseBlockMappingEntryValue ps fuel b l c)
  keyEntry : ∀ (ps : ParseState) i, ps.tokens = ts → Ok (K ts) (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ (ps : ParseState) i, ps.tokens = ts → Ok (K ts) (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ (ps : ParseState) pairs, ps.tokens = ts → Ok (K ts) (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowSequence ps fuel)
  fseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok (K ts) (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowMapping ps fuel)
  fmapValue : ∀ (ps : ParseState) p k, ps.tokens = ts → Ok (K ts) (parseFlowMappingValue ps fuel p k)
  explicitKey : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseExplicitKey ps fuel)
  fmapLoop : ∀ (ps : ParseState) pairs, ps.tokens = ts → Ok (K ts) (parseFlowMappingLoop ps fuel pairs)
  single : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockMapping ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseImplicitBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowMapping ps fuel)) :
    ∀ (ps : ParseState) props b, ps.tokens = ts → Ok (K ts) (parseNodeContent ps fuel props b) := by
  intros; unfold parseNodeContent; dokw ts
lemma entryValue_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) b l c, ps.tokens = ts → Ok (K ts) (parseBlockMappingEntryValue ps fuel b l c) := by
  intros; unfold parseBlockMappingEntryValue; dokw ts
lemma keyEntry_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps fuel)) (_ : ∀ (ps : ParseState) b l c, ps.tokens = ts → Ok (K ts) (parseBlockMappingEntryValue ps fuel b l c)) :
    ∀ (ps : ParseState) i, ps.tokens = ts → Ok (K ts) (handleBlockMappingKeyEntry ps fuel i) := by
  intros; unfold handleBlockMappingKeyEntry; dokw ts
lemma valueEntry_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, ps.tokens = ts → Ok (K ts) (handleBlockMappingValueEntry ps fuel i) := by
  intros; unfold handleBlockMappingValueEntry; dokw ts
lemma fmapValue_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) p k, ps.tokens = ts → Ok (K ts) (parseFlowMappingValue ps fuel p k) := by
  intros; unfold parseFlowMappingValue; dokw ts
lemma explicitKey_ok (_ : PropsShaped ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseExplicitKey ps fuel) := by
  intros; unfold parseExplicitKey; dokw ts

/-- The joint induction on fuel. -/
lemma all_ok (hP : PropsShaped ts) : ∀ fuel, AllOk ts fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps 0) := by
      intros; unfold parseNode; dokw ts
    have bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockSequence ps 0) := by
      intros; unfold parseBlockSequence; dokw ts
    have iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseImplicitBlockSequence ps 0) := by
      intros; unfold parseImplicitBlockSequence; dokw ts
    have bmap : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockMapping ps 0) := by
      intros; unfold parseBlockMapping; dokw ts
    have fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowSequence ps 0) := by
      intros; unfold parseFlowSequence; dokw ts
    have fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowMapping ps 0) := by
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
    have node : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseNode ps (n + 1)) := by
      intros; unfold parseNode; dokw ts
    have bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockSequence ps (n + 1)) := by
      intros; unfold parseBlockSequence; dokw ts
    have iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseImplicitBlockSequence ps (n + 1)) := by
      intros; unfold parseImplicitBlockSequence; dokw ts
    have bmap : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseBlockMapping ps (n + 1)) := by
      intros; unfold parseBlockMapping; dokw ts
    have fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowSequence ps (n + 1)) := by
      intros; unfold parseFlowSequence; dokw ts
    have fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok (K ts) (parseFlowMapping ps (n + 1)) := by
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

lemma prepare_ok {ps : ParseState} (ht : ps.tokens = ts) : Ok (K ts) (prepareDocumentState ps) := by
  have hd : (parseDirectives ps).2.tokens = ts := (Proofs.ParserWellBehaved.parseDirectives_tokens ps).trans ht
  unfold prepareDocumentState; dokw0 ts

lemma document_ok (hP : PropsShaped ts) {ps : ParseState} (ht : ps.tokens = ts) : Ok (K ts) (parseDocument ps) := by
  have node := fun fuel => (all_ok hP fuel).node
  have prep := fun (ps : ParseState) (h : ps.tokens = ts) => prepare_ok h
  unfold parseDocument; dokw0 ts

lemma loop_ok (hP : PropsShaped ts) (ps : ParseState) (docs : Array YamlDocument) (st : StreamState) (fuel : Nat)
    (ht : ps.tokens = ts) : Ok (fun _ => True) (parseStreamLoop ps docs st fuel) := by
  have doc := fun (ps : ParseState) (h : ps.tokens = ts) => document_ok hP h
  induction fuel generalizing ps docs st with
  | zero => unfold parseStreamLoop; dokw0 ts
  | succ n ih =>
    have hdoc := doc ps ht
    unfold parseStreamLoop; dokw0 ts
    all_goals first
      | exact ok_err (hdoc.err _ ‹_›)
      | (refine ih _ _ _ ?_
         have h1 : K ts _ := hdoc.post _ ‹parseDocument ps = .ok _›
         have h2 := tryConsume_tok ‹_ = (_, _)›
         exact h2.trans h1)

/-- The parser does not raise `duplicateAnchor` (constructor 31) on a `PropsShaped` token array. -/
lemma unraised {tokens : Toks} (hP : PropsShaped tokens) {e : ScanError}
    (h : parseStream tokens = .error e) : e.ctorIdx ≠ 31 := by
  have ex := fun (ps : ParseState) (h : ps.tokens = tokens) tok desc => expect_ok h tok desc
  have loop := loop_ok hP
  have : Ok (fun _ => True) (parseStream tokens) := by unfold parseStream; dokw0 tokens
  exact this.err e h

end L4YAML.Tests.Guards.DuplicateAnchorUnraised

