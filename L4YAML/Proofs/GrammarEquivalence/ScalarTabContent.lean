module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutPlainFloor

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.ScalarTabContent

/-- Scalar and property content cannot raise the tab indentation refusal on original source. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .tabInIndentation .. => False
  | _ => True


/-- Every error of `r` is `RaisedBut b`.  A class, so the walk finds a callee's lemma by instance. -/
class Ok (b : Bool) {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → RaisedBut b e

variable {tc : Bool}

lemma ok_ok {α : Type} (a : α) : Ok tc (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma ok_pure {α : Type} (a : α) : Ok tc (pure a : Except ScanError α) := ok_ok a
lemma ok_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok tc f) (hg : ∀ a, Ok tc (g a)) : Ok tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma ok_err {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma ok_throw {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (throw e : Except ScanError α) := ok_err h
lemma ok_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Ok tc r) :
    Ok tc (Except.error e : Except ScanError β) := ok_err (hr.ok e h)

open Lean Elab Term Meta in
elab "stcok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(← getLocalDeclFromUserName `tc).toExpr, mkAppN (mkConst c) xs])

lemma propErr_raised (c : Char) (s : ScannerState) (r : Except ScanError ScannerState) :
    RaisedBut tc (propertyScanErr c s r) := by
  unfold propertyScanErr; split <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "stcok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "stcok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "stcok_have: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[tgt.getArg! 0, (mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Ok #[tgt.getArg! 0, mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Ok`, to the end: a result, a bind, a branch, a callee. -/
macro "stcokw" : tactic => `(tactic| (
  repeat' first
    | stcok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact propErr_raised _ _ _)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

lemma block_plain_loop_ok (s : ScannerState) (content spaces : String) (fuel ci ie : Nat) :
    Ok tc (collectPlainScalarLoop s content spaces fuel false ci ie) := by
  induction fuel generalizing s content spaces with
  | zero => unfold collectPlainScalarLoop; stcokw
  | succ fuel ih =>
    unfold collectPlainScalarLoop; stcokw
    all_goals contradiction

lemma block_plain_ok (s : ScannerState) (h : s.inFlow=false) : Ok tc (scanPlainScalar s) := by
  unfold scanPlainScalar; simp only [h]; stcokw
  all_goals exact block_plain_loop_ok _ _ _ _ _ _

instance scanAnchorOrAlias_ok : stcok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; stcokw
instance scanVerbatimTag_ok : stcok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; stcokw
instance scanTag_ok : stcok_type% scanTag := by
  intros; unfold scanTag; stcokw
instance validateTrailingContent_ok : stcok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; stcokw
instance validateAliasClose_ok : stcok_type% validateAliasClose := by
  intros; unfold validateAliasClose; stcokw
lemma nonScalarContent_ok (s : ScannerState) (c : Char) (hc : c ≠ '"') (hs : c≠'\'')
    (hl : c≠'|') (hf : c≠'>')
    (hplain : canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true → Ok tc (scanPlainScalar s)) :
    Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; stcokw
  all_goals first | simp_all | exact hplain (by assumption)

open L4YAML.Tests.Guards.GrammarLayoutQuoteFloor (member_quote_safe)
open L4YAML.Tests.Guards.GrammarLayoutPlainFloor (member_flow_plain_accept)
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.CharPredicates

lemma content_ok {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none) :
    Ok tc (scanNextToken_dispatchContent (adOf p) c) := by
  by_cases hq : c='"' ∨ c='\''
  · refine ⟨fun e he => ?_⟩
    have hn := (member_quote_safe hm path hp hq e he).2
    cases e <;> first | exact True.intro | exact (hn rfl).elim
  · by_cases hheader : c='|' ∨ c='>'
    · obtain ⟨t,ht⟩ := L4YAML.Tests.Guards.GrammarRenewalScalarAccept.native_scalar_accept hm path hp hheader
      rcases hheader with rfl|rfl <;> unfold scanNextToken_dispatchContent <;> simp [ht,bind,Except.bind,pure,Except.pure] <;> stcokw
    · have hl : c≠'|' := fun h => hheader (.inl h)
      have hf : c≠'>' := fun h => hheader (.inr h)
      have hd : c≠'"' := fun h => hq (.inl h)
      have hs : c≠'\'' := fun h => hq (.inr h)
      by_cases hflow : s.inFlow=true
      · by_cases hcan : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true
        · obtain ⟨t,ht⟩ := member_flow_plain_accept hm path hflow hp hb hcan
          rw [ht]; exact ok_ok _
        · exact nonScalarContent_ok _ _ hd hs hl hf (fun he => (hcan he).elim)
      · have hp0 : (adOf p).inFlow=false := by
          have he := preprocess_preserves_flowLevel _ _ _ hp
          unfold adOf; split <;> simp [ScannerState.inFlow,he] at *
          all_goals simp_all
        exact nonScalarContent_ok _ _ hd hs hl hf fun _ => block_plain_ok _ hp0
end L4YAML.Tests.Guards.ScalarTabContent
