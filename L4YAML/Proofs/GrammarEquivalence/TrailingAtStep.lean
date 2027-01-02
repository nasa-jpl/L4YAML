module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowCloseTrailing
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutQuoteTrailing

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarFlowCloseTrailing
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Proofs.FlowSync
namespace L4YAML.Tests.Guards.TrailingAtStep
set_option maxHeartbeats 3000000

/-- A legal source action cannot fall through every native dispatch arm. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .trailingContent .. => False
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
elab "trok_type% " f:ident : term => do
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
elab "trok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "trok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "trok_have: no `have`"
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
macro "trokw" : tactic => `(tactic| (
  repeat' first
    | trok_have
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

instance skipToContentWs_ok : trok_type% skipToContentWs := by
  intros; unfold skipToContentWs; trokw
instance skipToContentLoop_ok : trok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> trokw
instance skipToContent_ok : trok_type% skipToContent := by
  intros; unfold skipToContent; trokw
instance foldQuotedNewlines_ok : trok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; trokw
instance collectPlainScalarLoop_ok : trok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> trokw
  all_goals try simp (config := { zetaDelta := true }) only [] at * <;> trokw
instance scanPlainScalar_ok : trok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; trokw
instance parseHexEscape_ok : trok_type% parseHexEscape := by
  intros; unfold parseHexEscape; trokw
instance processEscape_ok : trok_type% processEscape := by
  intros; unfold processEscape; trokw
instance collectDoubleQuotedLoop_ok : trok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; trokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; trokw
instance collectSingleQuotedLoop_ok : trok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> trokw
instance scanBlockScalarConsumeNewline_ok : trok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; trokw
instance scanBlockScalarBody_ok : trok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; trokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : trok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; trokw
instance scanAnchorOrAlias_ok : trok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; trokw
instance scanVerbatimTag_ok : trok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; trokw
instance scanTag_ok : trok_type% scanTag := by
  intros; unfold scanTag; trokw
instance scanYamlDirective_ok : trok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; trokw
instance scanTagDirective_ok : trok_type% scanTagDirective := by
  intros; unfold scanTagDirective; trokw
instance scanDirective_ok : trok_type% scanDirective := by
  intros; unfold scanDirective; trokw
instance scanDocumentEnd_ok : trok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; trokw
instance scanBlockEntryValidate_ok : trok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; trokw
instance scanBlockEntry_ok : trok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; trokw
instance scanValueIndentTabCheck_ok : trok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; trokw
instance scanValueTabCheck_ok : trok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; trokw
instance scanFlowEntry_ok : trok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; trokw
instance scanNextToken_checkFlowAdjacency_ok : trok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; trokw
instance scanNextToken_dispatchStructural_ok : trok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; trokw
lemma content_head_ok (s : ScannerState) (c : Char)
    (h : c='*' ∨ c='"' ∨ c='\'' → Ok tc (scanNextToken_dispatchContent s c)) :
    Ok tc (scanNextToken_dispatchContent s c) := by
  by_cases hc : c='*' ∨ c='"' ∨ c='\''
  · exact h hc
  · unfold scanNextToken_dispatchContent
    simp only [bind,Except.bind,pure,Except.pure]
    trokw
    all_goals simp_all

lemma flow_head_ok (s : ScannerState) (c : Char)
    (h : CloseChar c → s.flowLevel≠0 → Ok tc (scanNextToken_dispatchFlowIndicators s c)) :
    Ok tc (scanNextToken_dispatchFlowIndicators s c) := by
  by_cases hc : CloseChar c
  · by_cases hz : s.flowLevel=0
    · unfold scanNextToken_dispatchFlowIndicators
      refine ok_bind inferInstance fun _ => ?_
      rcases hc with rfl|rfl <;> trokw <;> simp_all [hz]
    · exact h hc hz
  · unfold scanNextToken_dispatchFlowIndicators
    trokw
    all_goals simp_all [CloseChar]

instance scanNextToken_checkFlowValueIndent_ok : trok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; trokw
instance scanLoop_checkFlowValueIndent_ok : trok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; trokw
instance scanNextToken_checkNoPendingDirectives_ok : trok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; trokw
instance scanNextToken_checkBareDocument_ok : trok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; trokw
instance scanNextToken_checkDanglingNode_ok : trok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; trokw
instance scanLoop_checkDanglingNode_ok : trok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; trokw
instance scanNextToken_checkAdjacentValue_ok : trok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; trokw


lemma block_head_ok (s : ScannerState) (c : Char)
    (h : c='?' ∨ c=':' → Ok tc (scanNextToken_dispatchBlockIndicators s c)) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  by_cases hc : c='?' ∨ c=':'
  · exact h hc
  · unfold scanNextToken_dispatchBlockIndicators
    trokw
    all_goals simp_all

lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) (hprep : Ok tc (scanNextToken_preprocess s))
    (hblock : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → (c='?' ∨ c=':') → Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c)) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq hprep fun r hr => ?_
  cases r with
  | none => trokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hguard : c='*' ∨ c='"' ∨ c='\'' → Ok tc (scanNextToken_dispatchContent (adOf s2) c) := by
      intro hc
      constructor
      intro e he
      have hn : e.ctorIdx≠30 := by
        rcases hc with ha|hq|hq
        · exact GrammarLayoutAliasTrailing.member_alias_safe hm path hr ha e he
        · exact GrammarLayoutQuoteTrailing.member_quote_safe hm path hr (.inl hq) e he
        · exact GrammarLayoutQuoteTrailing.member_quote_safe hm path hr (.inr hq) e he
      cases e <;> first | exact True.intro | exact (hn rfl).elim
    have hflow : CloseChar c → (adOf s2).flowLevel≠0 → Ok tc (scanNextToken_dispatchFlowIndicators (adOf s2) c) := by
      intro hc hf
      have hfl : s.inFlow=true := by
        rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hr] at hf
        simp [ScannerState.inFlow]; omega
      obtain ⟨t,ht⟩ := member_close_receipt hm path hfl hr hc
      rw [ht]; exact ok_ok _
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind_eq inferInstance fun r hr1 => ?_
    cases r with
    | some t => exact ok_pure _
    | none =>
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind_eq (flow_head_ok _ _ hflow) fun r hr2 => ?_
      cases r with
      | some t => exact ok_pure _
      | none =>
        refine ok_bind_eq (block_head_ok _ _ (hblock _ _ hr)) fun r hr3 => ?_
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

/-- All original scan sites except preprocessing and block key/value indicators have
been discharged. These are the two remaining conditions for leaf 30. -/
lemma leaf30_reduces (h : ∀ {i : String} {s : ScannerState}, Member i → ScanPrefix i s →
    Ok false (scanNextToken_preprocess s))
    (hb : ∀ {i : String} {s : ScannerState} p c, Member i → ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,c)) → (c='?' ∨ c=':') → Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c)) : ScansAt 30 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · exact (step_ok hm path (h hm path) (fun p c hp hc => hb p c hm path hp hc)).ok e hx
    · exact end_safe hend
  have hn : e.ctorIdx≠30 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he
end L4YAML.Tests.Guards.TrailingAtStep
