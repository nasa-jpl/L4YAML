module
public import L4YAML.Parser.TokenParser
public import L4YAML.Proofs.Parser.TokenGrammar
public import L4YAML.Proofs.Parser.ParserWellBehaved

@[expose] public section

/-!
# The walk of the node functions, for one error constructor (item 863)

`Ok k Q r`: no error of `r` is constructor `k`, and a result of `r` has `Q`.  `all_ok` carries it, with
`ps.tokens = ts`, through the eighteen functions of the parser's `mutual` block, for the constructors in
`walked`.  The one step it does not decide is `validateNodeProps` behind `parseNodeProperties`
(`ValidateOk`): it raises `duplicateAnchor`, so that caller supplies it from a fact about `ts`;
`validate_free` gives it for any other walked constructor.
-/

namespace L4YAML.Tests.Guards.NodeWalk
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar

/-- The constructors the walk serves: `duplicateTagDirective`, `duplicateAnchor`, `contentOnDocumentStartLine`. -/
def walked : List Nat := [11, 31, 32]
/-- `k` is a walked constructor. -/
class Walked (k : Nat) : Prop where
  mem : k ∈ walked
instance : Walked 11 := ⟨by decide⟩
instance : Walked 31 := ⟨by decide⟩
instance : Walked 32 := ⟨by decide⟩


/-- The parse state a result ends in. -/
class Last (α : Type) where
  st : α → ParseState
instance : Last ParseState := ⟨id⟩
instance {α β : Type} [Last β] : Last (α × β) := ⟨fun p => Last.st p.2⟩

/-- The result's state reads the token array `ts`. -/
def K {α : Type} [Last α] (ts : Toks) (a : α) : Prop := (Last.st a).tokens = ts

variable {k : Nat}

/-- No error of `r` is constructor `k`, and a result of `r` has `Q`. -/
structure Ok {α : Type} (k : Nat) (Q : α → Prop) (r : Except ScanError α) : Prop where
  err : ∀ e, r = .error e → e.ctorIdx ≠ k
  post : ∀ a, r = .ok a → Q a

lemma ok_ok {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok k Q (Except.ok a) :=
  ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h)⟩
lemma ok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok k Q (pure a : Except ScanError α) := ok_ok h
lemma ok_err {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ k) :
    Ok k Q (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => (by cases h'; exact h), fun _ h' => (by cases h')⟩
lemma ok_throw {α : Type} {Q : α → Prop} {e : ScanError} (h : e.ctorIdx ≠ k) :
    Ok k Q (throw e : Except ScanError α) := ok_err h
lemma ok_bind {α β : Type} {Q' : α → Prop} {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok k Q' f) (hg : ∀ a, f = .ok a → Q' a → Ok k Q (g a)) : Ok k Q (f >>= g) := by
  cases f with
  | error e => exact ⟨fun _ h => (by cases h; exact hf.err _ rfl), fun _ h => (by cases h)⟩
  | ok a => exact hg a rfl (hf.post a rfl)
lemma ok_bindK {α β : Type} [Last α] (ts : Toks) {Q : β → Prop} {f : Except ScanError α}
    {g : α → Except ScanError β} (hf : Ok k (K ts) f) (hg : ∀ a, f = .ok a → K ts a → Ok k Q (g a)) : Ok k Q (f >>= g) :=
  ok_bind hf hg
lemma ok_of_eq {α β : Type} {Q' : α → Prop} {Q : β → Prop} {r : Except ScanError α} {e : ScanError}
    (h : r = .error e) (hr : Ok k Q' r) : Ok k Q (Except.error e : Except ScanError β) := ok_err (hr.err e h)
lemma Ok.weaken {α : Type} {Q : α → Prop} {r : Except ScanError α} (h : Ok k Q r) : Ok k (fun _ => True) r :=
  ⟨h.err, fun _ _ => trivial⟩

/-- A `for` over a list whose body raises no `k`. -/
lemma ok_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β))
    (hf : ∀ a b, Ok k (fun _ => True) (f a b)) : ∀ (l : List α) (init : β), Ok k (fun _ => True) (forIn l init f)
  | [], init => by rw [List.forIn_nil]; exact ok_pure trivial
  | a :: l, init => by
    rw [List.forIn_cons]
    refine ok_bind (hf a init) fun r _ _ => ?_
    cases r with
    | done b => exact ok_pure trivial
    | yield b => exact ok_forIn_list f hf l b

lemma ok_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, Ok k (fun _ => True) (f a b)) : Ok k (fun _ => True) (forIn r init f) := by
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

/-- a `throw` of a constructor that is not `k`: `k` a numeral, or a variable with `Walked k` -/
macro "walk_ne" : tactic => `(tactic| first
  | (simp [ScanError.ctorIdx]; done)
  | contradiction
  | (have hw := ‹Walked _›.mem
     simp only [walked, List.mem_cons, List.mem_nil_iff, or_false] at hw
     rcases hw with hw | hw | hw <;> subst hw <;> first | contradiction | (simp [ScanError.ctorIdx]; done)))

/-- One step per shape of the term under `Ok`, to the end; a state's tokens are closed by `ktok`. -/
macro "dokw0" ts:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $ts
    | ((with_reducible refine ok_ok ?_) <;> ktok)
    | ((with_reducible refine ok_pure ?_) <;> ktok)
    | ((with_reducible refine ok_err ?_) <;> walk_ne)
    | ((with_reducible refine ok_throw ?_) <;> walk_ne)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> ktok)
    | ((with_reducible refine @ok_bindK _ _ _ ?inst $ts _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))


variable {ts : Toks}

/-- Behind the properties read off `ts`, `validateNodeProps` does not raise `k`. -/
def ValidateOk (k : Nat) (ts : Toks) : Prop :=
  ∀ {ps ps' : ParseState} {props : NodeProperties}, ps.tokens = ts →
    parseNodeProperties ps = .ok (props, ps') → ∀ pre : Nat, Ok k (fun _ => True) (validateNodeProps ps' pre props)
lemma ValidateOk.app (hV : ValidateOk k ts) {ps ps' : ParseState} {props : NodeProperties} (ht : ps.tokens = ts)
    (h : parseNodeProperties ps = .ok (props, ps')) (pre : Nat) :
    Ok k (fun _ => True) (validateNodeProps ps' pre props) := hV ht h pre

variable [Walked k]

lemma expect_ok {ps : ParseState} (ht : ps.tokens = ts) (tok : YamlToken) (desc : String) :
    Ok k (K ts) (ps.expect tok desc) := by
  unfold ParseState.expect; dokw0 ts
lemma props_ok {ps : ParseState} (ht : ps.tokens = ts) : Ok k (K ts) (parseNodeProperties ps) := by
  have h : Ok k (fun _ => True) (parseNodeProperties ps) := by unfold parseNodeProperties; dokw0 ts
  exact ⟨h.err, fun a ha => (Proofs.ParserWellBehaved.parseNodeProperties_tokens ps a.1 a.2 ha).trans ht⟩

/-- A walked constructor other than `duplicateAnchor` is not raised by `validateNodeProps` at all. -/
lemma validate_free (_ : k ≠ 31) : ValidateOk k ts := by
  intro ps ps' props _ _ pre
  unfold validateNodeProps; dokw0 ts

/-- One step per shape of the term under `Ok`, to the end; a state's tokens are closed by `ktok`. -/
macro "dokw" ts:ident : tactic => `(tactic| (
  repeat' first
    | dok_have $ts
    | ((with_reducible refine ok_ok ?_) <;> ktok)
    | ((with_reducible refine ok_pure ?_) <;> ktok)
    | ((with_reducible refine ok_err ?_) <;> walk_ne)
    | ((with_reducible refine ok_throw ?_) <;> walk_ne)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> ktok)
    | ((with_reducible refine props_ok ?_) <;> ktok)
    | ((with_reducible refine expect_ok ?_ _ _) <;> ktok)
    | (with_reducible refine ValidateOk.app ‹ValidateOk _ _› (ps := _) ?_ ‹_› _ <;> ktok)
    | ((with_reducible refine @ok_bindK _ _ _ ?inst $ts _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

/-- The claim for the eighteen functions of the `mutual` block at one fuel, at states reading `ts`. -/
structure AllOk (k : Nat) (ts : Toks) (fuel : Nat) : Prop where
  node : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps fuel)
  content : ∀ (ps : ParseState) props b, ps.tokens = ts → Ok k (K ts) (parseNodeContent ps fuel props b)
  bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockSequence ps fuel)
  bseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok k (K ts) (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok k (K ts) (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockMapping ps fuel)
  entryValue : ∀ (ps : ParseState) b l c, ps.tokens = ts → Ok k (K ts) (parseBlockMappingEntryValue ps fuel b l c)
  keyEntry : ∀ (ps : ParseState) i, ps.tokens = ts → Ok k (K ts) (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ (ps : ParseState) i, ps.tokens = ts → Ok k (K ts) (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ (ps : ParseState) pairs, ps.tokens = ts → Ok k (K ts) (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowSequence ps fuel)
  fseqLoop : ∀ (ps : ParseState) items, ps.tokens = ts → Ok k (K ts) (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowMapping ps fuel)
  fmapValue : ∀ (ps : ParseState) p key, ps.tokens = ts → Ok k (K ts) (parseFlowMappingValue ps fuel p key)
  explicitKey : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseExplicitKey ps fuel)
  fmapLoop : ∀ (ps : ParseState) pairs, ps.tokens = ts → Ok k (K ts) (parseFlowMappingLoop ps fuel pairs)
  single : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

omit [Walked k] in
lemma content_ok (_ : ValidateOk k ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockMapping ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseImplicitBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowMapping ps fuel)) :
    ∀ (ps : ParseState) props b, ps.tokens = ts → Ok k (K ts) (parseNodeContent ps fuel props b) := by
  intros; unfold parseNodeContent; dokw ts
lemma entryValue_ok (_ : ValidateOk k ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) b l c, ps.tokens = ts → Ok k (K ts) (parseBlockMappingEntryValue ps fuel b l c) := by
  intros; unfold parseBlockMappingEntryValue; dokw ts
omit [Walked k] in
lemma keyEntry_ok (_ : ValidateOk k ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps fuel)) (_ : ∀ (ps : ParseState) b l c, ps.tokens = ts → Ok k (K ts) (parseBlockMappingEntryValue ps fuel b l c)) :
    ∀ (ps : ParseState) i, ps.tokens = ts → Ok k (K ts) (handleBlockMappingKeyEntry ps fuel i) := by
  intros; unfold handleBlockMappingKeyEntry; dokw ts
omit [Walked k] in
lemma valueEntry_ok (_ : ValidateOk k ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, ps.tokens = ts → Ok k (K ts) (handleBlockMappingValueEntry ps fuel i) := by
  intros; unfold handleBlockMappingValueEntry; dokw ts
omit [Walked k] in
lemma fmapValue_ok (_ : ValidateOk k ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) p key, ps.tokens = ts → Ok k (K ts) (parseFlowMappingValue ps fuel p key) := by
  intros; unfold parseFlowMappingValue; dokw ts
omit [Walked k] in
lemma explicitKey_ok (_ : ValidateOk k ts) {fuel : Nat} (_ : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseExplicitKey ps fuel) := by
  intros; unfold parseExplicitKey; dokw ts

/-- The joint induction on fuel. -/
lemma all_ok (hV : ValidateOk k ts) : ∀ fuel, AllOk k ts fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps 0) := by
      intros; unfold parseNode; dokw ts
    have bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockSequence ps 0) := by
      intros; unfold parseBlockSequence; dokw ts
    have iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseImplicitBlockSequence ps 0) := by
      intros; unfold parseImplicitBlockSequence; dokw ts
    have bmap : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockMapping ps 0) := by
      intros; unfold parseBlockMapping; dokw ts
    have fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowSequence ps 0) := by
      intros; unfold parseFlowSequence; dokw ts
    have fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowMapping ps 0) := by
      intros; unfold parseFlowMapping; dokw ts
    have entryValue := entryValue_ok hV node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok hV bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok hV node entryValue
        valueEntry := valueEntry_ok hV node
        fmapValue := fmapValue_ok hV node
        explicitKey := explicitKey_ok hV node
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
    have node : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseNode ps (n + 1)) := by
      intros; unfold parseNode; dokw ts
    have bseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockSequence ps (n + 1)) := by
      intros; unfold parseBlockSequence; dokw ts
    have iseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseImplicitBlockSequence ps (n + 1)) := by
      intros; unfold parseImplicitBlockSequence; dokw ts
    have bmap : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseBlockMapping ps (n + 1)) := by
      intros; unfold parseBlockMapping; dokw ts
    have fseq : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowSequence ps (n + 1)) := by
      intros; unfold parseFlowSequence; dokw ts
    have fmap : ∀ (ps : ParseState), ps.tokens = ts → Ok k (K ts) (parseFlowMapping ps (n + 1)) := by
      intros; unfold parseFlowMapping; dokw ts
    have entryValue := entryValue_ok hV node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok hV bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok hV node entryValue
        valueEntry := valueEntry_ok hV node
        fmapValue := fmapValue_ok hV node
        explicitKey := explicitKey_ok hV node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; dokw ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; dokw ts
        bmapLoop := by intros; unfold parseBlockMappingLoop; dokw ts
        fseqLoop := by intros; unfold parseFlowSequenceLoop; dokw ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; dokw ts
        single := by intros; unfold parseSinglePairMapping; dokw ts }

end L4YAML.Tests.Guards.NodeWalk
