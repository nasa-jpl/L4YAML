module
public import L4YAML.Proofs.Parser.StreamShapeScan

@[expose] public section

/-!
# A node refused with `undeclaredTagHandle` stops at an undeclared tag of its own document (item 843)

The refused twin of `ParseCheckFrom.parseNode_cf`, on the token side.  `C` fixes a token array, a handle
table, a start `i` and a stop `B` that reads a document marker or nothing (`Stop`).  From a state inside
`[i, B]` reading that array and table (`KS`), `parseNode` refused with constructor 39 gives `Ref`: a
`.tag h _` at some `q` in `[i, B)` whose handle is not built in and is absent from the table; an accepted
`parseNode` ends in such a state again (`node_ok`).  The second half is what lets the first reach a tag
behind accepted siblings: no node function steps over `---` or `...`, since each `advance` is behind a
`peek?` it or its caller matched.  The walk is `DuplicateAnchorUnraised`'s with the invariant grown from
`tokens = ts` to `KS`; seven functions advance on their caller's match and take it as a premise.

`node_refused_check` is the checker's half: when the stop is the first document marker behind `i`, the
state machine `ParseCheckFrom.runToks`, started at `i` with no handle the table lacks, fails on every
segment reaching the stop.  Placing the frame in a refused `parseStream` is left to the stream walk.
-/

namespace L4YAML.Tests.Guards.UndeclaredTagHandleRefusedNode
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar L4YAML.Proofs.StreamShape

/-- A document marker. -/
def isDoc : Option YamlToken → Bool
  | some .documentStart | some .documentEnd => true
  | _ => false

/-- The frame of one document's node: its tokens, its handle table, where it starts, where it must stop. -/
structure C where
  ts : Toks
  H : Array (String × String)
  i : Nat
  B : Nat

/-- The stop reads a document marker or lies past the array. -/
def Stop (c : C) : Prop := isDoc (tok c.ts c.B) = true ∨ tok c.ts c.B = none

/-- A state of the frame. -/
def KS (c : C) (ps : ParseState) : Prop :=
  ps.tokens = c.ts ∧ ps.tagHandles = c.H ∧ c.i ≤ ps.pos ∧ ps.pos ≤ c.B

/-- The parser's guard, as it reads the handle. -/
def Undeclared (H : Array (String × String)) (h : String) : Prop :=
  (h != "" && h != "!" && h != "!!") = true ∧ (!H.any (·.1 == h)) = true

/-- A tag inside the frame whose handle the table does not declare. -/
def Ref (c : C) : Prop :=
  ∃ q h suf, c.i ≤ q ∧ q < c.B ∧ tok c.ts q = some (.tag h suf) ∧ Undeclared c.H h

variable {c : C}

lemma peek_lt (hS : Stop c) {ps : ParseState} {t : YamlToken} (hp : ps.peek? = some t)
    (hd : isDoc (some t) = false) (ht : ps.tokens = c.ts) (hb : ps.pos ≤ c.B) : ps.pos < c.B := by
  rw [peek_tok ht] at hp
  rcases Nat.lt_or_ge ps.pos c.B with h | h
  · exact h
  · have : ps.pos = c.B := Nat.le_antisymm hb h
    rw [this] at hp
    rcases hS with h | h <;> simp [hp, hd] at h

lemma KS.declare (p : ParseState) (o : Option String) (h1 : p.tokens = c.ts) (h2 : p.tagHandles = c.H)
    (h3 : c.i ≤ p.pos) (h4 : p.pos ≤ c.B) : KS c (p.declareAnchorOpt o) := by
  cases o <;> exact ⟨h1, h2, h3, h4⟩

/-- An accepted branch of `props_spec`: the result is the start moved by at most two properties. -/
local macro "pfin" : tactic => `(tactic| (
  refine ⟨fun e h => by simp at h, fun a h => ?_⟩
  simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
  subst h
  apply KS.declare <;> first | assumption | (simp [ParseState.advance] <;> first | assumption | omega)))

set_option maxHeartbeats 3200000 in
/-- The properties stage: refused with 39 at its first or second token, or one or two properties on. -/
lemma props_spec (hS : Stop c) {ps : ParseState} (hk : KS c ps) :
    (∀ e, parseNodeProperties ps = .error e → e.ctorIdx = 39 → Ref c) ∧
    (∀ a, parseNodeProperties ps = .ok a → KS c a.2) := by
  obtain ⟨ht, hH, hi, hb⟩ := hk
  have hpk1 : ps.peek? = tok c.ts ps.pos := peek_tok ht
  have hpk2 : ps.advance.peek? = tok c.ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  have hlt1 : ∀ t, tok c.ts ps.pos = some t → isDoc (some t) = false → ps.pos < c.B :=
    fun t h hd => peek_lt hS (hpk1.trans h) hd ht hb
  have hlt2 : ∀ t, tok c.ts (ps.pos + 1) = some t → isDoc (some t) = false → ps.pos + 1 ≤ c.B →
      ps.pos + 1 < c.B :=
    fun t h hd hb' => peek_lt hS (ps := ps.advance) (hpk2.trans h) hd ht hb'
  have hH2 : ps.advance.tagHandles = c.H := hH
  unfold parseNodeProperties
  dsimp only []
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = [0, 1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
  rw [hpk1]
  have key : ∀ q hd sf, c.i ≤ q → q < c.B → tok c.ts q = some (.tag hd sf) →
      (hd != "" && hd != "!" && hd != "!!") = true → (!c.H.any fun x => x.fst == hd) = true → Ref c :=
    fun q hd sf h1 h2 h3 h4 h5 => ⟨q, hd, sf, h1, h2, h3, h4, h5⟩
  cases h1 : tok c.ts ps.pos with
  | none => pfin
  | some t =>
    cases t
    case anchor n =>
      have hl := hlt1 _ h1 rfl
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2, hH2]
      cases h2 : tok c.ts (ps.pos + 1) with
      | none => pfin
      | some t2 =>
        cases t2
        case anchor => have hl2 := hlt2 _ h2 rfl hl; pfin
        case tag hd2 sf2 =>
          have hl2 := hlt2 _ h2 rfl hl
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte]
          · rcases Decidable.em ((!c.H.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
              simp only [hany2, Bool.false_eq_true, ↓reduceIte]
            · exact ⟨fun _ _ _ => key _ _ _ (by omega) hl2 h2 hb2 hany2, fun a h => by simp at h⟩
            · pfin
          · pfin
        all_goals pfin
    case tag hd1 sf =>
      have hl := hlt1 _ h1 rfl
      simp only [hH]
      rcases Decidable.em ((hd1 != "" && hd1 != "!" && hd1 != "!!") = true) with hb1 | hb1 <;>
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      · rcases Decidable.em ((!c.H.any fun x => x.fst == hd1) = true) with hany1 | hany1 <;>
          simp only [hany1, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨fun _ _ _ => key _ _ _ hi hl h1 hb1 hany1, fun a h => by simp at h⟩
        · simp only [hpk2, hH2]
          cases h2 : tok c.ts (ps.pos + 1) with
          | none => pfin
          | some t2 =>
            cases t2
            case anchor => have hl2 := hlt2 _ h2 rfl hl; pfin
            case tag hd2 sf2 =>
              have hl2 := hlt2 _ h2 rfl hl
              rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
                simp only [hb2, Bool.false_eq_true, ↓reduceIte]
              · rcases Decidable.em ((!c.H.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
                  simp only [hany2, Bool.false_eq_true, ↓reduceIte]
                · exact ⟨fun _ _ _ => key _ _ _ (by omega) hl2 h2 hb2 hany2, fun a h => by simp at h⟩
                · pfin
              · pfin
            all_goals pfin
      · simp only [hpk2, hH2]
        cases h2 : tok c.ts (ps.pos + 1) with
        | none => pfin
        | some t2 =>
          cases t2
          case anchor => have hl2 := hlt2 _ h2 rfl hl; pfin
          case tag hd2 sf2 =>
            have hl2 := hlt2 _ h2 rfl hl
            rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
              simp only [hb2, Bool.false_eq_true, ↓reduceIte]
            · rcases Decidable.em ((!c.H.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
                simp only [hany2, Bool.false_eq_true, ↓reduceIte]
              · exact ⟨fun _ _ _ => key _ _ _ (by omega) hl2 h2 hb2 hany2, fun a h => by simp at h⟩
              · pfin
            · pfin
          all_goals pfin
    all_goals pfin

/-- The parse state a result ends in. -/
class Last (α : Type) where
  st : α → ParseState
instance : Last ParseState := ⟨id⟩
instance {α β : Type} [Last β] : Last (α × β) := ⟨fun p => Last.st p.2⟩

/-- The result's state is a state of the frame. -/
def K {α : Type} [Last α] (c : C) (a : α) : Prop := KS c (Last.st a)

/-- An error of `r` with constructor 39 gives `Ref c`, and a result of `r` has `Q`. -/
structure Ok {α : Type} (c : C) (Q : α → Prop) (r : Except ScanError α) : Prop where
  err : ∀ e, r = .error e → e.ctorIdx = 39 → Ref c
  post : ∀ a, r = .ok a → Q a

lemma ok_ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok c Q (Except.ok a) :=
  ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩
lemma ok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok c Q (pure a : Except ScanError α) := ok_ok h
lemma ok_err {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ 39) :
    Ok c Q (Except.error e : Except ScanError α) :=
  ⟨fun _ h' h39 => (by cases h'; exact absurd h39 h), fun _ h' => (by cases h')⟩
lemma ok_throw {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ 39) :
    Ok c Q (throw e : Except ScanError α) := ok_err h
lemma ok_bind {α β : Type} {Q' : α → Prop} {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok c Q' f) (hg : ∀ a, f = .ok a → Q' a → Ok c Q (g a)) :
    Ok c Q (f >>= g) := by
  cases f with
  | error e => exact ⟨fun _ h => (by cases h; exact hf.err _ rfl), fun _ h => (by cases h)⟩
  | ok a => exact hg a rfl (hf.post a rfl)
lemma ok_bindK {α β : Type} [Last α] (c : C) {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok c (K c) f) (hg : ∀ a, f = .ok a → K c a → Ok c Q (g a)) :
    Ok c Q (f >>= g) :=
  ok_bind hf hg
lemma ok_of_eq {α β : Type} {Q' : α → Prop} {Q : β → Prop} {r : Except ScanError α} {e : ScanError}
    (h : r = .error e) (hr : Ok c Q' r) : Ok c Q (Except.error e : Except ScanError β) :=
  ⟨fun _ h' h39 => (by cases h'; exact hr.err e h h39), fun _ h' => (by cases h')⟩

/-- A `for` over a list whose body gives `Ref c` at a 39. -/
lemma ok_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β))
    (hf : ∀ a b, Ok c (fun _ => True) (f a b)) :
    ∀ (l : List α) (init : β), Ok c (fun _ => True) (forIn l init f)
  | [], init => by rw [List.forIn_nil]; exact ok_pure trivial
  | a :: l, init => by
    rw [List.forIn_cons]
    refine ok_bind (hf a init) fun r _ _ => ?_
    cases r with
    | done b => exact ok_pure trivial
    | yield b => exact ok_forIn_list f hf l b

lemma ok_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, Ok c (fun _ => True) (f a b)) : Ok c (fun _ => True) (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ok_forIn_list f hf _ _

lemma tryConsume_ks (hS : Stop c) {ps ps' : ParseState} {t : YamlToken} {b : Bool}
    (h : ps.tryConsume t = (b, ps')) (hd : isDoc (some t) = false) : KS c ps → KS c ps' := by
  intro hk
  rcases Proofs.Serialization.ParseCheckFrom.tryConsume_eq ps t b ps' h with ⟨-, rfl, -⟩ | ⟨-, hp, rfl⟩
  · exact hk
  · exact ⟨hk.1, hk.2.1, Nat.le_succ_of_le hk.2.2.1, peek_lt hS hp hd hk.1 hk.2.2.2⟩

lemma tryConsume_snd (hS : Stop c) (ps : ParseState) (t : YamlToken) (hd : isDoc (some t) = false)
    (hk : KS c ps) : KS c (ps.tryConsume t).2 := tryConsume_ks hS rfl hd hk

lemma advance_ks (hS : Stop c) {ps : ParseState} {t : YamlToken} (hp : ps.peek? = some t)
    (hd : isDoc (some t) = false) : KS c ps → KS c ps.advance :=
  fun hk => ⟨hk.1, hk.2.1, Nat.le_succ_of_le hk.2.2.1, peek_lt hS hp hd hk.1 hk.2.2.2⟩

lemma finalize_tagHandles (val : YamlValue) (ps : ParseState) (props : NodeProperties) (p : YamlPos) :
    (applyNodeFinalization val ps props p).2.tagHandles = ps.tagHandles := by
  simp only [applyNodeFinalization]
  split <;> (try split) <;> simp_all [ParseState.addAnchor]

lemma finalize_ks {ps : ParseState} (val : YamlValue) (props : NodeProperties) (p : YamlPos) :
    KS c ps → KS c (applyNodeFinalization val ps props p).2 := fun hk =>
  ⟨(Proofs.ParserWellBehaved.applyNodeFinalization_tokens ..).trans hk.1,
   (finalize_tagHandles ..).trans hk.2.1,
   by rw [Proofs.ParserWellBehaved.applyNodeFinalization_pos]; exact hk.2.2.1,
   by rw [Proofs.ParserWellBehaved.applyNodeFinalization_pos]; exact hk.2.2.2⟩

@[simp] lemma peek_path (ps : ParseState) (p : YamlPath) : ({ ps with currentPath := p } : ParseState).peek? = ps.peek? := rfl
@[simp] lemma ks_path (ps : ParseState) (p : YamlPath) : KS c { ps with currentPath := p } ↔ KS c ps := Iff.rfl
@[simp] lemma ks_nodePositions (ps : ParseState) p : KS c { ps with nodePositions := p } ↔ KS c ps := Iff.rfl

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out (its states are of the frame), any other value is put in -/
elab "dok_have " t:ident : tactic => do
  let cE ← elabTerm t none
  liftMetaTactic fun g => g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``Ok 4 do throwError "dok_have: not `Ok`"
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
/-- every `peek? = some _` and `tryConsume _ = _` of the context, read as a step of the frame -/
elab "kfacts" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.appFn!.appArg!
      if lhs.isAppOf ``ParseState.peek? then
        try evalTactic (← `(tactic| have := advance_ks ‹Stop _› $(mkIdent d.userName) rfl)) catch _ => pure ()
      else if lhs.isAppOf ``ParseState.tryConsume then
        try evalTactic (← `(tactic| have := tryConsume_ks ‹Stop _› $(mkIdent d.userName) rfl)) catch _ => pure ()

/-- A state is of the frame: off the hypotheses, through `advance`, `tryConsume`, a field update, the finalization. -/
macro "ktok" : tactic => `(tactic| (
  try simp only [K, Last.st, id] at *
  repeat' split
  all_goals first
    | trivial
    | assumption
    | (kfacts; have htry := @tryConsume_snd _ ‹Stop _›; simp_all [finalize_ks, isDoc]; done)
    | (kfacts; have htry := @tryConsume_snd _ ‹Stop _›; have hfin := @finalize_ks ‹C›
       simp_all [KS, isDoc]; done)))

/-- One step per shape of the term under `Ok`, to the end. -/
macro "dokw" c:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $c
    | ((with_reducible refine ok_ok ?_) <;> ktok)
    | ((with_reducible refine ok_pure ?_) <;> ktok)
    | ((with_reducible refine ok_err ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | ((with_reducible refine ok_throw ?_) <;> first | (simp [ScanError.ctorIdx]; done) | contradiction)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> ktok)
    | ((with_reducible refine @ok_bindK _ _ ?inst $c _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

lemma props_ok (hS : Stop c) {ps : ParseState} (hk : K c ps) : Ok c (K c) (parseNodeProperties ps) :=
  ⟨(props_spec hS hk).1, (props_spec hS hk).2⟩

lemma validate_ok {ps : ParseState} (pre : Nat) (props : NodeProperties) :
    Ok c (fun _ => True) (validateNodeProps ps pre props) := by
  unfold validateNodeProps; dokw c

/-- The claim for the eighteen functions of the `mutual` block at one fuel, at states of the frame; the seven
that advance on their caller's match take that match as a premise. -/
structure AllOk (c : C) (fuel : Nat) : Prop where
  node : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps fuel)
  content : ∀ (ps : ParseState) props b, K c ps → Ok c (K c) (parseNodeContent ps fuel props b)
  bseq : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockSequenceStart → Ok c (K c) (parseBlockSequence ps fuel)
  bseqLoop : ∀ (ps : ParseState) items, K c ps → Ok c (K c) (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ (ps : ParseState) items, K c ps → Ok c (K c) (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockMappingStart → Ok c (K c) (parseBlockMapping ps fuel)
  entryValue : ∀ (ps : ParseState) b l k, K c ps → Ok c (K c) (parseBlockMappingEntryValue ps fuel b l k)
  keyEntry : ∀ (ps : ParseState) i, K c ps → ps.peek? = some .key → Ok c (K c) (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ (ps : ParseState) i, K c ps → ps.peek? = some .value → Ok c (K c) (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ (ps : ParseState) pairs, K c ps → Ok c (K c) (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowSequenceStart → Ok c (K c) (parseFlowSequence ps fuel)
  fseqLoop : ∀ (ps : ParseState) items, K c ps → Ok c (K c) (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowMappingStart → Ok c (K c) (parseFlowMapping ps fuel)
  fmapValue : ∀ (ps : ParseState) p k, K c ps → Ok c (K c) (parseFlowMappingValue ps fuel p k)
  explicitKey : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseExplicitKey ps fuel)
  fmapLoop : ∀ (ps : ParseState) pairs, K c ps → Ok c (K c) (parseFlowMappingLoop ps fuel pairs)
  single : ∀ (ps : ParseState), K c ps → ps.peek? = some .key → Ok c (K c) (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok (hS : Stop c) {fuel : Nat} (_ : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockSequenceStart → Ok c (K c) (parseBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockMappingStart → Ok c (K c) (parseBlockMapping ps fuel)) (_ : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseImplicitBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowSequenceStart → Ok c (K c) (parseFlowSequence ps fuel)) (_ : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowMappingStart → Ok c (K c) (parseFlowMapping ps fuel)) :
    ∀ (ps : ParseState) props b, K c ps → Ok c (K c) (parseNodeContent ps fuel props b) := by
  intros; unfold parseNodeContent; dokw c
lemma entryValue_ok (hS : Stop c) {fuel : Nat} (_ : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps fuel)) :
    ∀ (ps : ParseState) b l k, K c ps → Ok c (K c) (parseBlockMappingEntryValue ps fuel b l k) := by
  intros; unfold parseBlockMappingEntryValue; dokw c
lemma keyEntry_ok (hS : Stop c) {fuel : Nat} (_ : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps fuel)) (_ : ∀ (ps : ParseState) b l k, K c ps → Ok c (K c) (parseBlockMappingEntryValue ps fuel b l k)) :
    ∀ (ps : ParseState) i, K c ps → ps.peek? = some .key → Ok c (K c) (handleBlockMappingKeyEntry ps fuel i) := by
  intros; unfold handleBlockMappingKeyEntry; dokw c
lemma valueEntry_ok (hS : Stop c) {fuel : Nat} (_ : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, K c ps → ps.peek? = some .value → Ok c (K c) (handleBlockMappingValueEntry ps fuel i) := by
  intros; unfold handleBlockMappingValueEntry; dokw c
lemma fmapValue_ok (hS : Stop c) {fuel : Nat} (_ : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps fuel)) :
    ∀ (ps : ParseState) p k, K c ps → Ok c (K c) (parseFlowMappingValue ps fuel p k) := by
  intros; unfold parseFlowMappingValue; dokw c
lemma explicitKey_ok (_ : Stop c) {fuel : Nat} (_ : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps fuel)) :
    ∀ (ps : ParseState), K c ps → Ok c (K c) (parseExplicitKey ps fuel) := by
  intros; unfold parseExplicitKey; dokw c

set_option maxHeartbeats 1600000 in
/-- The joint induction on fuel. -/
lemma all_ok (hS : Stop c) : ∀ fuel, AllOk c fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have props := fun (ps : ParseState) (h : K c ps) => props_ok hS h
    have validate := fun (ps : ParseState) pre props => validate_ok (c := c) (ps := ps) pre props
    have node : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps 0) := by
      intros; unfold parseNode; dokw c
    have bseq : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockSequenceStart → Ok c (K c) (parseBlockSequence ps 0) := by
      intros; unfold parseBlockSequence; dokw c
    have iseq : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseImplicitBlockSequence ps 0) := by
      intros; unfold parseImplicitBlockSequence; dokw c
    have bmap : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockMappingStart → Ok c (K c) (parseBlockMapping ps 0) := by
      intros; unfold parseBlockMapping; dokw c
    have fseq : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowSequenceStart → Ok c (K c) (parseFlowSequence ps 0) := by
      intros; unfold parseFlowSequence; dokw c
    have fmap : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowMappingStart → Ok c (K c) (parseFlowMapping ps 0) := by
      intros; unfold parseFlowMapping; dokw c
    have entryValue := entryValue_ok hS node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok hS bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok hS node entryValue
        valueEntry := valueEntry_ok hS node
        fmapValue := fmapValue_ok hS node
        explicitKey := explicitKey_ok hS node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw c
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw c
        bmapLoop := by intros; unfold parseBlockMappingLoop; dokw c
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw c
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw c
        single := by intros; unfold parseSinglePairMapping; dokw c }
  | succ n ih =>
    have props := fun (ps : ParseState) (h : K c ps) => props_ok hS h
    have validate := fun (ps : ParseState) pre props => validate_ok (c := c) (ps := ps) pre props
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
    have node : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseNode ps (n + 1)) := by
      intros; unfold parseNode; dokw c
    have bseq : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockSequenceStart → Ok c (K c) (parseBlockSequence ps (n + 1)) := by
      intros; unfold parseBlockSequence; dokw c
    have iseq : ∀ (ps : ParseState), K c ps → Ok c (K c) (parseImplicitBlockSequence ps (n + 1)) := by
      intros; unfold parseImplicitBlockSequence; dokw c
    have bmap : ∀ (ps : ParseState), K c ps → ps.peek? = some .blockMappingStart → Ok c (K c) (parseBlockMapping ps (n + 1)) := by
      intros; unfold parseBlockMapping; dokw c
    have fseq : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowSequenceStart → Ok c (K c) (parseFlowSequence ps (n + 1)) := by
      intros; unfold parseFlowSequence; dokw c
    have fmap : ∀ (ps : ParseState), K c ps → ps.peek? = some .flowMappingStart → Ok c (K c) (parseFlowMapping ps (n + 1)) := by
      intros; unfold parseFlowMapping; dokw c
    have entryValue := entryValue_ok hS node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok hS bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok hS node entryValue
        valueEntry := valueEntry_ok hS node
        fmapValue := fmapValue_ok hS node
        explicitKey := explicitKey_ok hS node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw c
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw c
        bmapLoop := by intros; unfold parseBlockMappingLoop; dokw c
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw c
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw c
        single := by intros; unfold parseSinglePairMapping; dokw c }

/-- The refused twin of `parseNode_cf`: a node refused with 39 stops at an undeclared tag of the frame. -/
lemma node_refused (hS : Stop c) {ps : ParseState} {fuel : Nat} {e : ScanError} (hk : KS c ps)
    (h : parseNode ps fuel = .error e) (he : e.ctorIdx = 39) : Ref c :=
  ((all_ok hS fuel).node ps hk).err e h he

/-- An accepted node ends inside the frame: it steps over no document marker. -/
lemma node_ok (hS : Stop c) {ps ps' : ParseState} {fuel : Nat} {v : YamlValue} (hk : KS c ps)
    (h : parseNode ps fuel = .ok (v, ps')) : KS c ps' :=
  ((all_ok hS fuel).node ps hk).post _ h

open L4YAML.Proofs.Serialization.ParseCheckFrom (CS stepTok runToks seg runToks_append seg_append seg_one)
open L4YAML.Proofs.Serialization.SerializationWellFormed

/-! ### The checker beside the refused node -/

/-- A token that is no document marker leaves the checker's handles as they were. -/
lemma stepTok_handles {s s' : CS} {t : YamlToken} (h : stepTok s t = some s') (hd : isDoc (some t) = false) :
    s'.1.tagHandles = s.1.tagHandles := by
  cases t <;> simp only [stepTok, isDoc, Option.some.injEq, Bool.true_eq_false] at h hd
  all_goals first
    | (subst h; rfl)
    | (split at h <;> first | (cases h; rfl) | (split at h <;> first | (cases h; rfl) | cases h) | cases h)

/-- The checker run over a span with no document marker fails or keeps its handles. -/
lemma runToks_handles {ts : Toks} {i : Nat} (s : CS) : ∀ (d : Nat),
    (∀ k, i ≤ k → k < i + d → isDoc (tok ts k) = false) → i + d ≤ ts.size →
    runToks (seg ts i (i + d)) s = none ∨
      ∃ s', runToks (seg ts i (i + d)) s = some s' ∧ s'.1.tagHandles = s.1.tagHandles := by
  intro d
  induction d with
  | zero => intro _ _; exact Or.inr ⟨s, by simp [runToks], rfl⟩
  | succ d ih =>
    intro hF hsz
    rcases ih (fun k h1 h2 => hF k h1 (by omega)) (by omega) with h | ⟨s1, h1, h2⟩
    · left
      rw [seg_append ts (Nat.le_add_right i d) (by omega : i + d ≤ i + (d + 1)), runToks_append, h]; rfl
    · have hlt : i + d < ts.size := by omega
      have hp : ts[i + d]? = some ts[i + d] := Array.getElem?_eq_getElem hlt
      rw [seg_append ts (Nat.le_add_right i d) (by omega : i + d ≤ i + (d + 1)), runToks_append, h1,
        show i + (d + 1) = i + d + 1 from rfl, seg_one ts hp]
      simp only [Option.bind_some, runToks]
      have hd : isDoc (some ts[i + d].val) = false := by
        have := hF (i + d) (by omega) (by omega)
        simpa [tok, hp] using this
      cases hst : stepTok s1 ts[i + d].val with
      | none => left; rfl
      | some s2 => right; exact ⟨s2, by simp, (stepTok_handles hst hd).trans h2⟩

/-- **The refused twin of `parseNode_cf`.**  Where `parseNode` is refused with 39 inside a frame whose
stop is the first document marker, the checker, started beside it with no handle the table lacks, fails
before the stop. -/
lemma node_refused_check (hS : Stop c) (hF : ∀ k, c.i ≤ k → k < c.B → isDoc (tok c.ts k) = false)
    {ps : ParseState} {fuel : Nat} {e : ScanError} (hk : KS c ps)
    (h : parseNode ps fuel = .error e) (he : e.ctorIdx = 39) (s : CS)
    (hs : ∀ x ∈ s.1.tagHandles, ∃ p ∈ c.H, p.1 = x) {n : Nat} (hn : c.B ≤ n) :
    runToks (seg c.ts c.i n) s = none := by
  obtain ⟨q, hd, sf, hq1, hq2, htok, ⟨hb, hany⟩⟩ := node_refused hS hk h he
  have hlt : q < c.ts.size := tok_lt htok
  have hp : c.ts[q]? = some c.ts[q] := Array.getElem?_eq_getElem hlt
  have hv : c.ts[q].val = .tag hd sf := by simpa [tok, hp] using htok
  rw [seg_append c.ts hq1 (by omega : q ≤ n), runToks_append]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq1
  rcases runToks_handles s d (fun k h1 h2 => hF k h1 (by omega)) (by omega) with h0 | ⟨s1, h1, h2⟩
  · rw [h0]; rfl
  · rw [h1, seg_append c.ts (Nat.le_succ _) (by omega : c.i + d + 1 ≤ n), seg_one c.ts hp]
    simp only [Option.bind_some, List.singleton_append, runToks, hv, stepTok]
    have hne : hd ≠ "" := by intro h0; subst h0; simp at hb
    have hna : ¬ TagHandleAllowed s1.1 hd := by
      rintro (hbi | hmem)
      · rcases hbi with rfl | rfl | rfl <;> simp at hb
      · rw [h2] at hmem
        obtain ⟨p, hp1, hp2⟩ := hs hd hmem
        have : c.H.any (fun x => x.1 == hd) = true := Array.any_eq_true'.mpr ⟨p, hp1, by simp [hp2]⟩
        simp [this] at hany
    simp [hne, hna]

end L4YAML.Tests.Guards.UndeclaredTagHandleRefusedNode
