module
public import L4YAML.Parser.TokenParser

@[expose] public section

/-!
# The constructors `parseStream` returns (item 825)

`ScanError` has 47 constructors; the legacy parser returns nine of them at most.  `raised` proves it:
an error of `parseStream` is `nestingDepthExceeded`, `undefinedAlias`, `trailingContent`,
`expectedToken`, `duplicateTagDirective`, `contentOnDocumentStartLine`, `invalidBareDocument`,
`undeclaredTagHandle` or `duplicateAnchor`.  The proof walks every function of the parser that returns
`Except ScanError`, as `ScanRaised` walks the scanner's.  The node functions are one `mutual` block
recursing on fuel: `AllOk fuel` states the claim for all eighteen at one fuel, by induction on it.
-/

namespace L4YAML.Tests.Guards.ParseRaised
open L4YAML L4YAML.TokenParser

/-- One of the nine constructors the parser's source raises. -/
def Raised : ScanError → Prop
  | .nestingDepthExceeded .. | .undefinedAlias .. | .trailingContent .. | .expectedToken ..
  | .duplicateTagDirective .. | .contentOnDocumentStartLine .. | .invalidBareDocument ..
  | .undeclaredTagHandle .. | .duplicateAnchor .. => True
  | _ => False

/-- Every error of `r` is `Raised`.  A class, so the walk finds a callee's lemma by instance. -/
class Ok {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → Raised e

lemma ok_ok {α : Type} (a : α) : Ok (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma ok_pure {α : Type} (a : α) : Ok (pure a : Except ScanError α) := ok_ok a
lemma ok_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok f) (hg : ∀ a, Ok (g a)) : Ok (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma ok_err {α : Type} {e : ScanError} (h : Raised e) : Ok (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma ok_throw {α : Type} {e : ScanError} (h : Raised e) : Ok (throw e : Except ScanError α) := ok_err h
lemma ok_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Ok r) :
    Ok (Except.error e : Except ScanError β) := ok_err (hr.ok e h)

/-- A `for` over a list: the body's errors are the loop's. -/
lemma ok_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β)) (hf : ∀ a b, Ok (f a b)) :
    ∀ (l : List α) (init : β), Ok (forIn l init f)
  | [], init => by rw [List.forIn_nil]; exact ok_pure _
  | a :: l, init => by
    rw [List.forIn_cons]
    refine ok_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact ok_pure _
    | yield b => exact ok_forIn_list f hf l b

/-- A `for` over a range. -/
lemma ok_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, Ok (f a b)) : Ok (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ok_forIn_list f hf _ _

open Lean Elab Term Meta in
elab "pok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[mkAppN (mkConst c) xs])

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "pok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 2 do throwError "pok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "pok_have: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Ok #[mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Ok`, to the end: a result, a bind, a loop, a branch, a callee. -/
macro "pokw" : tactic => `(tactic| (
  repeat' first
    | pok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> exact True.intro)
    | ((with_reducible refine ok_throw ?_) <;> exact True.intro)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

instance expect_ok : pok_type% ParseState.expect := by
  intros; unfold ParseState.expect; pokw
instance parseNodeProperties_ok : pok_type% parseNodeProperties := by
  intros; unfold parseNodeProperties; pokw
instance validateNodeProps_ok : pok_type% validateNodeProps := by
  intros; unfold validateNodeProps; pokw

/-- The claim for the eighteen functions of the `mutual` block at one fuel. -/
structure AllOk (fuel : Nat) : Prop where
  node : ∀ ps, Ok (parseNode ps fuel)
  content : ∀ ps props b, Ok (parseNodeContent ps fuel props b)
  bseq : ∀ ps, Ok (parseBlockSequence ps fuel)
  bseqLoop : ∀ ps items, Ok (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ ps, Ok (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ ps items, Ok (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ ps, Ok (parseBlockMapping ps fuel)
  entryValue : ∀ ps b l c, Ok (parseBlockMappingEntryValue ps fuel b l c)
  keyEntry : ∀ ps i, Ok (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ ps i, Ok (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ ps pairs, Ok (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ ps, Ok (parseFlowSequence ps fuel)
  fseqLoop : ∀ ps items, Ok (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ ps, Ok (parseFlowMapping ps fuel)
  fmapValue : ∀ ps p k, Ok (parseFlowMappingValue ps fuel p k)
  explicitKey : ∀ ps, Ok (parseExplicitKey ps fuel)
  fmapLoop : ∀ ps pairs, Ok (parseFlowMappingLoop ps fuel pairs)
  single : ∀ ps, Ok (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok {fuel : Nat} (_ : ∀ ps, Ok (parseBlockSequence ps fuel)) (_ : ∀ ps, Ok (parseBlockMapping ps fuel))
    (_ : ∀ ps, Ok (parseImplicitBlockSequence ps fuel)) (_ : ∀ ps, Ok (parseFlowSequence ps fuel))
    (_ : ∀ ps, Ok (parseFlowMapping ps fuel)) (ps : ParseState) (props : NodeProperties) (b : Bool) :
    Ok (parseNodeContent ps fuel props b) := by
  unfold parseNodeContent; pokw
lemma entryValue_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (b : Bool) (l c : Nat) :
    Ok (parseBlockMappingEntryValue ps fuel b l c) := by
  unfold parseBlockMappingEntryValue; pokw
lemma keyEntry_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel))
    (_ : ∀ ps b l c, Ok (parseBlockMappingEntryValue ps fuel b l c)) (ps : ParseState) (i : Nat) :
    Ok (handleBlockMappingKeyEntry ps fuel i) := by
  unfold handleBlockMappingKeyEntry; pokw
lemma valueEntry_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (i : Nat) :
    Ok (handleBlockMappingValueEntry ps fuel i) := by
  unfold handleBlockMappingValueEntry; pokw
lemma fmapValue_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (p : YamlPath) (k : String) :
    Ok (parseFlowMappingValue ps fuel p k) := by
  unfold parseFlowMappingValue; pokw
lemma explicitKey_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) :
    Ok (parseExplicitKey ps fuel) := by
  unfold parseExplicitKey; pokw

/-- The joint induction on fuel. -/
lemma all_ok : ∀ fuel, AllOk fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ ps, Ok (parseNode ps 0) := by intro ps; unfold parseNode; pokw
    have bseq : ∀ ps, Ok (parseBlockSequence ps 0) := by intro ps; unfold parseBlockSequence; pokw
    have iseq : ∀ ps, Ok (parseImplicitBlockSequence ps 0) := by intro ps; unfold parseImplicitBlockSequence; pokw
    have bmap : ∀ ps, Ok (parseBlockMapping ps 0) := by intro ps; unfold parseBlockMapping; pokw
    have fseq : ∀ ps, Ok (parseFlowSequence ps 0) := by intro ps; unfold parseFlowSequence; pokw
    have fmap : ∀ ps, Ok (parseFlowMapping ps 0) := by intro ps; unfold parseFlowMapping; pokw
    have entryValue := fun ps b l c => entryValue_ok node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; pokw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; pokw
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        bmapLoop := by intros; unfold parseBlockMappingLoop; pokw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; pokw
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        fmapLoop := by intros; unfold parseFlowMappingLoop; pokw
        single := by intros; unfold parseSinglePairMapping; pokw }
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
    have node : ∀ ps, Ok (parseNode ps (n + 1)) := by intro ps; unfold parseNode; pokw
    have bseq : ∀ ps, Ok (parseBlockSequence ps (n + 1)) := by intro ps; unfold parseBlockSequence; pokw
    have iseq : ∀ ps, Ok (parseImplicitBlockSequence ps (n + 1)) := by
      intro ps; unfold parseImplicitBlockSequence; pokw
    have bmap : ∀ ps, Ok (parseBlockMapping ps (n + 1)) := by intro ps; unfold parseBlockMapping; pokw
    have fseq : ∀ ps, Ok (parseFlowSequence ps (n + 1)) := by intro ps; unfold parseFlowSequence; pokw
    have fmap : ∀ ps, Ok (parseFlowMapping ps (n + 1)) := by intro ps; unfold parseFlowMapping; pokw
    have entryValue := fun ps b l c => entryValue_ok node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; pokw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; pokw
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        bmapLoop := by intros; unfold parseBlockMappingLoop; pokw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; pokw
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        fmapLoop := by intros; unfold parseFlowMappingLoop; pokw
        single := by intros; unfold parseSinglePairMapping; pokw }

instance parseNode_ok : pok_type% parseNode := fun ps fuel => (all_ok fuel).node ps
instance prepareDocumentState_ok : pok_type% prepareDocumentState := by
  intros; unfold prepareDocumentState; pokw
instance parseDocument_ok : pok_type% parseDocument := by
  intros; unfold parseDocument; pokw
instance parseStreamLoop_ok : pok_type% parseStreamLoop := by
  intro ps docs st fuel
  induction fuel generalizing ps docs st with
  | zero => unfold parseStreamLoop; pokw
  | succ n ih => unfold parseStreamLoop; pokw
instance parseStream_ok : pok_type% parseStream := by
  intros; unfold parseStream; pokw

/-- An error of `parseStream` is one of the nine constructors the parser's source raises. -/
lemma raised {tokens : Array (Positioned YamlToken)} {e : ScanError}
    (h : parseStream tokens = .error e) : Raised e :=
  (parseStream_ok tokens false).ok e h
end L4YAML.Tests.Guards.ParseRaised
