module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyGuardAll

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarFlowPropertyGuard L4YAML.Tests.Guards.GrammarPropertyGuardAll
namespace L4YAML.Tests.Guards.NodePropertyAtStep

/-- A legal source action cannot fall through every native dispatch arm. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .invalidNodeProperties .. => False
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
elab "npok_type% " f:ident : term => do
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

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "npok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "npok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "npok_have: no `have`"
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
macro "npokw" : tactic => `(tactic| (
  repeat' first
    | npok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact auto_raised ‹_›)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

instance skipToContentWs_ok : npok_type% skipToContentWs := by
  intros; unfold skipToContentWs; npokw
instance skipToContentLoop_ok : npok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> npokw
instance skipToContent_ok : npok_type% skipToContent := by
  intros; unfold skipToContent; npokw
instance foldQuotedNewlines_ok : npok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; npokw
instance validateTrailingContent_ok : npok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; npokw
instance collectPlainScalarLoop_ok : npok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> npokw
  all_goals try simp (config := { zetaDelta := true }) only [] at * <;> npokw
instance scanPlainScalar_ok : npok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; npokw
instance parseHexEscape_ok : npok_type% parseHexEscape := by
  intros; unfold parseHexEscape; npokw
instance processEscape_ok : npok_type% processEscape := by
  intros; unfold processEscape; npokw
instance collectDoubleQuotedLoop_ok : npok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; npokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; npokw
instance scanDoubleQuoted_ok : npok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; npokw
instance collectSingleQuotedLoop_ok : npok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> npokw
instance scanSingleQuoted_ok : npok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; npokw
instance scanBlockScalarConsumeNewline_ok : npok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; npokw
instance scanBlockScalarBody_ok : npok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; npokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : npok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; npokw
instance scanAnchorOrAlias_ok : npok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; npokw
instance scanVerbatimTag_ok : npok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; npokw
instance scanTag_ok : npok_type% scanTag := by
  intros; unfold scanTag; npokw
instance scanYamlDirective_ok : npok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; npokw
instance scanTagDirective_ok : npok_type% scanTagDirective := by
  intros; unfold scanTagDirective; npokw
instance scanDirective_ok : npok_type% scanDirective := by
  intros; unfold scanDirective; npokw
instance scanDocumentEnd_ok : npok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; npokw
instance scanBlockEntryValidate_ok : npok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; npokw
instance scanBlockEntry_ok : npok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; npokw
instance scanKeyValidate_ok : npok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; npokw
instance scanKey_ok : npok_type% scanKey := by
  intros; unfold scanKey; npokw
instance scanValueValidate_ok : npok_type% scanValueValidate := by
  intros; unfold scanValueValidate; npokw
instance scanValueIndentTabCheck_ok : npok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; npokw
instance scanValueTabCheck_ok : npok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; npokw
instance scanValue_ok : npok_type% scanValue := by
  intros; unfold scanValue; npokw
instance validateFlowClose_ok : npok_type% validateFlowClose := by
  intros; unfold validateFlowClose; npokw
instance scanFlowEntry_ok : npok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; npokw
instance scanNextToken_checkFlowAdjacency_ok : npok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; npokw
instance scanNextToken_preprocess_ok : npok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; npokw
instance scanNextToken_dispatchStructural_ok : npok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; npokw
instance scanNextToken_dispatchFlowIndicators_ok : npok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; npokw
instance scanNextToken_dispatchBlockIndicators_ok : npok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; npokw
instance validateAliasClose_ok : npok_type% validateAliasClose := by
  intros; unfold validateAliasClose; npokw
lemma content_head_ok (s : ScannerState) (c : Char)
    (h : Ready s c) : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent
  simp only [bind,Except.bind,pure,Except.pure]
  npokw
  · rename_i hc hg
    obtain ⟨ha,hf,hfoll⟩ := h.1 (beq_iff_eq.mp hc)
    simp [ha,hf,hfoll] at hg
  · rename_i hc hg
    obtain ⟨ha,hfoll⟩ := h.2.2 (beq_iff_eq.mp hc)
    simp [ha,hfoll] at hg
  · rename_i hc hg
    obtain ⟨ha,hf,hfoll⟩ := h.2.1 (beq_iff_eq.mp hc)
    refine ok_err ?_
    unfold propertyScanErr
    split
    · rename_i hesc
      simp [propertyScanOk,ha,hf,hfoll,hesc] at hg
    · exact True.intro

instance scanNextToken_checkFlowValueIndent_ok : npok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; npokw
instance scanLoop_checkFlowValueIndent_ok : npok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; npokw
instance scanNextToken_checkNoPendingDirectives_ok : npok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; npokw
instance scanNextToken_checkBareDocument_ok : npok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; npokw
instance scanNextToken_checkDanglingNode_ok : npok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; npokw
instance scanLoop_checkDanglingNode_ok : npok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; npokw
instance scanNextToken_checkAdjacentValue_ok : npok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; npokw


lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => npokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hguard := member_property_ready hm path hr
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind_eq inferInstance fun r hr1 => ?_
    cases r with
    | some t => exact ok_pure _
    | none =>
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind_eq inferInstance fun r hr2 => ?_
      cases r with
      | some t => exact ok_pure _
      | none =>
        refine ok_bind_eq inferInstance fun r hr3 => ?_
        cases r with
        | some t => exact ok_pure _
        | none =>
          refine ok_bind inferInstance fun _ => ?_
          refine ok_bind (content_head_ok (adOf s2) c hguard) fun t => ?_
          exact ok_pure _

lemma end_safe {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

lemma leaf19_universal : ScansAt 19 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · exact (step_ok hm path).ok e hx
    · exact end_safe hend
  have hn : e.ctorIdx≠19 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he
end L4YAML.Tests.Guards.NodePropertyAtStep
