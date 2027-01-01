module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutAliasBare

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarLayoutAliasBare
namespace L4YAML.Tests.Guards.BareDocumentAtStep

/-- A legal source action cannot fall through every native dispatch arm. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .invalidBareDocument .. => False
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
lemma ok_bind_eq {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok tc f) (hg : ∀ a, f = .ok a → Ok tc (g a)) : Ok tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a rfl).ok e h
lemma ok_err {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma ok_throw {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (throw e : Except ScanError α) := ok_err h
lemma ok_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Ok tc r) :
    Ok tc (Except.error e : Except ScanError β) := ok_err (hr.ok e h)

open Lean Elab Term Meta in
elab "bdok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(← getLocalDeclFromUserName `tc).toExpr, mkAppN (mkConst c) xs])

lemma autoLoop_raised (fuel : Nat) : ∀ (probe : ScannerState) (a b m ie : Nat) (e : ScanError),
    (autoDetectBlockScalarIndentLoop probe a b m fuel ie).2.2.2 = some e → RaisedBut tc e := by
  induction fuel with
  | zero => intro probe a b m ie e h; unfold autoDetectBlockScalarIndentLoop at h; split at h <;> cases h
  | succ n ih =>
    intro probe a b m ie e h
    unfold autoDetectBlockScalarIndentLoop at h
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact True.intro) | exact ih _ _ _ _ _ _ h

lemma auto_raised {s : ScannerState} {m ie : Nat} {e : ScanError}
    (h : (autoDetectBlockScalarIndent s m ie).2 = some e) : RaisedBut tc e := by
  unfold autoDetectBlockScalarIndent at h
  exact autoLoop_raised _ _ _ _ _ _ _ h

lemma propErr_raised (c : Char) (s : ScannerState) (r : Except ScanError ScannerState) :
    RaisedBut tc (propertyScanErr c s r) := by
  unfold propertyScanErr; split <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "bdok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "bdok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "bdok_have: no `have`"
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
macro "bdokw" : tactic => `(tactic| (
  repeat' first
    | bdok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact auto_raised ‹_› | exact propErr_raised _ _ _)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

instance skipToContentWs_ok : bdok_type% skipToContentWs := by
  intros; unfold skipToContentWs; bdokw
instance skipToContentLoop_ok : bdok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> bdokw
instance skipToContent_ok : bdok_type% skipToContent := by
  intros; unfold skipToContent; bdokw
instance foldQuotedNewlines_ok : bdok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; bdokw
instance validateTrailingContent_ok : bdok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; bdokw
instance collectPlainScalarLoop_ok : bdok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> bdokw
  all_goals try simp (config := { zetaDelta := true }) only [] at * <;> bdokw
instance scanPlainScalar_ok : bdok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; bdokw
instance parseHexEscape_ok : bdok_type% parseHexEscape := by
  intros; unfold parseHexEscape; bdokw
instance processEscape_ok : bdok_type% processEscape := by
  intros; unfold processEscape; bdokw
instance collectDoubleQuotedLoop_ok : bdok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; bdokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; bdokw
instance scanDoubleQuoted_ok : bdok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; bdokw
instance collectSingleQuotedLoop_ok : bdok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> bdokw
instance scanSingleQuoted_ok : bdok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; bdokw
instance scanBlockScalarConsumeNewline_ok : bdok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; bdokw
instance scanBlockScalarBody_ok : bdok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; bdokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : bdok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; bdokw
instance scanAnchorOrAlias_ok : bdok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; bdokw
instance scanVerbatimTag_ok : bdok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; bdokw
instance scanTag_ok : bdok_type% scanTag := by
  intros; unfold scanTag; bdokw
instance scanYamlDirective_ok : bdok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; bdokw
instance scanTagDirective_ok : bdok_type% scanTagDirective := by
  intros; unfold scanTagDirective; bdokw
instance scanDirective_ok : bdok_type% scanDirective := by
  intros; unfold scanDirective; bdokw
instance scanDocumentEnd_ok : bdok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; bdokw
instance scanKeyValidate_ok : bdok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; bdokw
instance scanKey_ok : bdok_type% scanKey := by
  intros; unfold scanKey; bdokw
instance scanValueValidate_ok : bdok_type% scanValueValidate := by
  intros; unfold scanValueValidate; bdokw
instance scanValueIndentTabCheck_ok : bdok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; bdokw
instance scanValueTabCheck_ok : bdok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; bdokw
instance scanValue_ok : bdok_type% scanValue := by
  intros; unfold scanValue; bdokw
instance validateFlowClose_ok : bdok_type% validateFlowClose := by
  intros; unfold validateFlowClose; bdokw
instance scanFlowEntry_ok : bdok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; bdokw
instance scanNextToken_checkFlowAdjacency_ok : bdok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; bdokw
instance scanNextToken_preprocess_ok : bdok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; bdokw
instance scanNextToken_dispatchStructural_ok : bdok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; bdokw
instance scanNextToken_dispatchFlowIndicators_ok : bdok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; bdokw
lemma content_head_ok (s : ScannerState) (c : Char)
    (h : c='*' → Ok tc (scanNextToken_dispatchContent s c)) :
    Ok tc (scanNextToken_dispatchContent s c) := by
  by_cases hc : c='*'
  · exact h hc
  · unfold scanNextToken_dispatchContent
    simp only [bind,Except.bind,pure,Except.pure]
    bdokw
    all_goals simp_all

lemma block_head_ok (s : ScannerState) (c : Char)
    (h : c='-' → Ok tc (scanNextToken_dispatchBlockIndicators s c)) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  by_cases hc : c='-'
  · exact h hc
  · unfold scanNextToken_dispatchBlockIndicators
    bdokw
    all_goals simp_all

instance scanNextToken_checkFlowValueIndent_ok : bdok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; bdokw
instance scanLoop_checkFlowValueIndent_ok : bdok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; bdokw
instance scanNextToken_checkNoPendingDirectives_ok : bdok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; bdokw
instance scanNextToken_checkAdjacentValue_ok : bdok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; bdokw


lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s)
    (hbare : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken_dispatchStructural p c=.ok none → Ok tc (scanNextToken_checkBareDocument p))
    (hdangling : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → Ok tc (scanNextToken_checkDanglingNode s p))
    (hdash : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken_dispatchStructural p c=.ok none → c='-' → Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c)) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => bdokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hguard : c='*' → Ok tc (scanNextToken_dispatchContent (adOf s2) c) := by
      intro hc
      constructor
      intro e he
      have hn := member_alias_bare_safe hm path hr hc e he
      cases e <;> first | exact True.intro | exact (hn rfl).elim
    refine ok_bind (hdangling _ _ hr) fun _ => ?_
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind_eq inferInstance fun r hr1 => ?_
    cases r with
    | some t => exact ok_pure _
    | none =>
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind (hbare _ _ hr hr1) fun _ => ?_
      refine ok_bind_eq inferInstance fun r hr2 => ?_
      cases r with
      | some t => exact ok_pure _
      | none =>
        refine ok_bind_eq (block_head_ok _ _ (hdash _ _ hr hr1)) fun r hr3 => ?_
        cases r with
        | some t => exact ok_pure _
        | none =>
          refine ok_bind inferInstance fun _ => ?_
          refine ok_bind (content_head_ok (adOf s2) c hguard) fun t => ?_
          exact ok_pure _

lemma end_safe {s : ScannerState} {e : ScanError} (h : EndError s e) (hd : Ok false (scanLoop_checkDanglingNode s)) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact hd.ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

lemma leaf36_reduces
    (hbare : ∀ {i : String} {s p : ScannerState} {c : Char}, Member i → ScanPrefix i s →
      scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken_dispatchStructural p c=.ok none → Ok false (scanNextToken_checkBareDocument p))
    (hdangling : ∀ {i : String} {s p : ScannerState} {c : Char}, Member i → ScanPrefix i s →
      scanNextToken_preprocess s=.ok (some (p,c)) → Ok false (scanNextToken_checkDanglingNode s p))
    (hdash : ∀ {i : String} {s p : ScannerState} {c : Char}, Member i → ScanPrefix i s →
      scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken_dispatchStructural p c=.ok none → c='-' → Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c))
    (hend : ∀ {i : String} {s : ScannerState}, Member i → ScanPrefix i s →
      scanNextToken s=.ok none → Ok false (scanLoop_checkDanglingNode s)) : ScansAt 36 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨hn,hendErr⟩
    · exact (step_ok hm path (fun p c hp hstr => hbare hm path hp hstr) (fun p c hp => hdangling hm path hp) (fun p c hp hstr hc => hdash hm path hp hstr hc)).ok e hx
    · exact end_safe hendErr (hend hm path hn)
  have hn : e.ctorIdx≠36 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he
end L4YAML.Tests.Guards.BareDocumentAtStep
