module
public import L4YAML.Proofs.GrammarEquivalence.StreamSites

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.GrammarBlockKeyParkedStep L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Proofs.DirectiveReplay
open L4YAML.Tests.Guards.StreamSites L4YAML.Tests.Guards.StreamGuardWalk
open L4YAML.Tests.Guards.PositionalStepProofs L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.StreamLast

def Face (s : ScannerState) : Prop :=
  ∃ (ts : Array (Positioned YamlToken)) (p : Positioned YamlToken), s.tokens=ts.push p ∧ (opensNode p.val=true ∨ p.val.completesFlowValue=true)

lemma denied {i : String} {s : ScannerState} (path : ScanPrefix i s) (h : Face s) :
    s.allowDirectives=false := by
  obtain ⟨ts,p,ht,ho⟩ := h
  rw [(inv_of_prefix path).allow,vals,ht,toks_push,allowRun_snoc]
  cases he : p.val <;> first | rfl | rw [he] at ho; cases ho <;> contradiction

lemma entry {s t : ScannerState} (h : scanBlockEntry s=.ok t) : Face t := by
  unfold scanBlockEntry at h
  simp only [bind,Except.bind] at h
  repeat' split at h
  all_goals first | contradiction | (injection h with h; subst h; unfold Face; simp only [advance_preserves_tokens, ScannerState.emit]; exact ⟨_,_,rfl,.inl rfl⟩)

lemma key {s t : ScannerState} (h : scanKey s=.ok t) : Face t := by
  unfold scanKey at h
  simp only [bind,Except.bind] at h
  repeat' split at h
  all_goals first | contradiction | (injection h with h; subst h; unfold Face; simp only [advance_preserves_tokens, ScannerState.emit]; exact ⟨_,_,rfl,.inl rfl⟩)

lemma seed (i : String) : (scanSeed i).explicitKeyLine=none ∧ KeysBehindCursor (scanSeed i) := by
  have adv (s : ScannerState) : s.advance.explicitKeyLine=s.explicitKeyLine ∧
      s.advance.simpleKey=s.simpleKey ∧ s.advance.simpleKeyStack=s.simpleKeyStack := by
    unfold ScannerState.advance
    split
    · dsimp only; split <;> first | exact ⟨rfl,rfl,rfl⟩ | split <;> exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  unfold scanSeed
  split
  · have a := adv ((ScannerState.mk' i).emit .streamStart)
    exact ⟨a.1, KeysBehindCursor_of_key_stack_eq (.initial i) a.2.1 a.2.2 (Nat.zero_le _)⟩
  · exact ⟨rfl,KeysBehindCursor_of_key_stack_eq (.initial i) rfl rfl (Nat.zero_le _)⟩

lemma behind {i : String} {s : ScannerState} (path : ScanPrefix i s) : KeysBehindCursor s := by
  induction path with
  | seed => exact (seed _).2
  | step _ hs ih => exact scanNextToken_preserves_KeysBehindCursor _ _ hs ih

lemma face {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (hz : s.flowLevel=0) (hl : s.explicitKeyLine≠none) : Face s := by
  induction path with
  | seed => exact (hl (seed _).1).elim
  | @step s t path hs ih =>
    by_cases h0 : s.flowLevel=0
    case neg =>
      obtain ⟨p,c,hp,h1,hend⟩ := actual_outer_close hs (by omega) hz
      rcases hend with rfl|rfl
      · exact ⟨_,_,scanFlowSequenceEnd_tokens _,.inr rfl⟩
      · exact ⟨_,_,scanFlowMappingEnd_tokens _,.inr rfl⟩
    cases recipe_of_success hs with
    | structural hp hg h =>
      rename_i p c
      rcases structural_elim h with ⟨_,_,rfl⟩|he|he
      · exact (hl rfl).elim
      · exact (hl (ExplicitKeyCoupling.scanDocumentEnd_explicitKeyLine he)).elim
      · have ha := ScannerAllowDirectives.scanDirective_allowDirectives he
        rw [ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp] at ha
        have hh : s.explicitKeyLine≠none := fun h => hl ((PendingKeySound.scanDirective_explicitKeyLine he).trans
          (ExplicitKeyCoupling.preprocess_explicitKeyLine_none _ _ _ hp h))
        rw [denied path (ih h0 hh)] at ha
        cases ha
    | content hp _ _ _ _ _ _ hd =>
      obtain ⟨tk,htk,ht⟩ := dispatchContent_tokens_push_node hd
      refine ⟨_,_,ht,?_⟩
      rcases htk with h|h <;> cases tk <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty,opensNode,YamlToken.completesFlowValue]
    | indicator hp _ _ _ _ hd =>
      rcases PropsAdjacent.dispatchBlock_elim hd with ⟨_,hh⟩|⟨_,hh⟩|⟨_,hh⟩
      · exact entry hh
      · exact key hh
      · exact ⟨_,_,ValueTail.scanValue_tokens _ _ hh,.inl rfl⟩
    | flow hp hg hstr hcg hd =>
      rename_i p c
      have hf : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,FlowSync.preprocess_preserves_flowLevel _ _ _ hp,h0]
      have h := FlowAdjacency.peel_flowAdj hd
      simp only [hf,beq_self_eq_true,ite_true,bind,Except.bind,pure,Except.pure] at h
      repeat' split at h
      all_goals try contradiction
      all_goals simp only [Except.ok.injEq,Option.some.injEq] at h
      all_goals first | contradiction | subst t; simp [ScannerContracts.scanFlowSequenceStart_flowLevel,ScannerContracts.scanFlowMappingStart_flowLevel] at hz
end L4YAML.Tests.Guards.StreamLast
