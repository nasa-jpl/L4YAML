module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalAliasGuard

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarJournalAliasGuard
namespace L4YAML.Tests.Guards.UndefinedAliasAtStep

/-- A legal source action cannot fall through every native dispatch arm. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .undefinedAlias .. => False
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
elab "uaok_type% " f:ident : term => do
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
elab "uaok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "uaok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "uaok_have: no `have`"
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
macro "uaokw" : tactic => `(tactic| (
  repeat' first
    | uaok_have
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

instance skipToContentWs_ok : uaok_type% skipToContentWs := by
  intros; unfold skipToContentWs; uaokw
instance skipToContentLoop_ok : uaok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> uaokw
instance skipToContent_ok : uaok_type% skipToContent := by
  intros; unfold skipToContent; uaokw
instance foldQuotedNewlines_ok : uaok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; uaokw
instance validateTrailingContent_ok : uaok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; uaokw
instance collectPlainScalarLoop_ok : uaok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> uaokw
  all_goals try simp (config := { zetaDelta := true }) only [] at * <;> uaokw
instance scanPlainScalar_ok : uaok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; uaokw
instance parseHexEscape_ok : uaok_type% parseHexEscape := by
  intros; unfold parseHexEscape; uaokw
instance processEscape_ok : uaok_type% processEscape := by
  intros; unfold processEscape; uaokw
instance collectDoubleQuotedLoop_ok : uaok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; uaokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; uaokw
instance scanDoubleQuoted_ok : uaok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; uaokw
instance collectSingleQuotedLoop_ok : uaok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> uaokw
instance scanSingleQuoted_ok : uaok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; uaokw
instance scanBlockScalarConsumeNewline_ok : uaok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; uaokw
instance scanBlockScalarBody_ok : uaok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; uaokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : uaok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; uaokw
instance scanAnchorOrAlias_ok : uaok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; uaokw
instance scanVerbatimTag_ok : uaok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; uaokw
instance scanTag_ok : uaok_type% scanTag := by
  intros; unfold scanTag; uaokw
instance scanYamlDirective_ok : uaok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; uaokw
instance scanTagDirective_ok : uaok_type% scanTagDirective := by
  intros; unfold scanTagDirective; uaokw
instance scanDirective_ok : uaok_type% scanDirective := by
  intros; unfold scanDirective; uaokw
instance scanDocumentEnd_ok : uaok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; uaokw
instance scanBlockEntryValidate_ok : uaok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; uaokw
instance scanBlockEntry_ok : uaok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; uaokw
instance scanKeyValidate_ok : uaok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; uaokw
instance scanKey_ok : uaok_type% scanKey := by
  intros; unfold scanKey; uaokw
instance scanValueValidate_ok : uaok_type% scanValueValidate := by
  intros; unfold scanValueValidate; uaokw
instance scanValueIndentTabCheck_ok : uaok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; uaokw
instance scanValueTabCheck_ok : uaok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; uaokw
instance scanValue_ok : uaok_type% scanValue := by
  intros; unfold scanValue; uaokw
instance validateFlowClose_ok : uaok_type% validateFlowClose := by
  intros; unfold validateFlowClose; uaokw
instance scanFlowEntry_ok : uaok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; uaokw
instance scanNextToken_checkFlowAdjacency_ok : uaok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; uaokw
instance scanNextToken_preprocess_ok : uaok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; uaokw
instance scanNextToken_dispatchStructural_ok : uaok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; uaokw
instance scanNextToken_dispatchFlowIndicators_ok : uaok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; uaokw
instance scanNextToken_dispatchBlockIndicators_ok : uaok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; uaokw
instance validateAliasClose_ok : uaok_type% validateAliasClose := by
  intros; unfold validateAliasClose; uaokw
lemma content_head_ok (s : ScannerState) (c : Char)
    (h : c='*' → s.definedAnchors.any (· == nativeName s)=true) :
    Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent
  simp only [bind,Except.bind,pure,Except.pure]
  uaokw
  all_goals simp_all [nativeName]
instance scanNextToken_checkFlowValueIndent_ok : uaok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; uaokw
instance scanLoop_checkFlowValueIndent_ok : uaok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; uaokw
instance scanNextToken_checkNoPendingDirectives_ok : uaok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; uaokw
instance scanNextToken_checkBareDocument_ok : uaok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; uaokw
instance scanNextToken_checkDanglingNode_ok : uaok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; uaokw
instance scanLoop_checkDanglingNode_ok : uaok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; uaokw
instance scanNextToken_checkAdjacentValue_ok : uaok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; uaokw


lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => uaokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hguard : c='*' → (adOf s2).definedAnchors.any (· == nativeName (adOf s2))=true := by
      intro he; subst c; exact alias_guard_universal hm path hr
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

lemma leaf41_universal : ScansAt 41 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · exact (step_ok hm path).ok e hx
    · exact end_safe hend
  have hn : e.ctorIdx≠41 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he
end L4YAML.Tests.Guards.UndefinedAliasAtStep
