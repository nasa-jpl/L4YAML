module
public import L4YAML.Proofs.GrammarEquivalence.StreamShield

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.GrammarBlockKeyParkedStep L4YAML.Tests.Guards.GrammarSuccessfulRecipe
namespace L4YAML.Tests.Guards.StreamTail

lemma pushed {s : ScannerState} {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken}
    (ht : s.tokens=ts.push p) (hp : p.val≠.placeholder) (hc : p.val.isFlowClose=false) :
    underIndentedFlowValuePos? s=none := by
  simp [underIndentedFlowValuePos?,ht,prevRealIdx?_push_top hp,hc]

lemma offered {s : ScannerState} (h : OfferPred s.tokens) : underIndentedFlowValuePos? s=none := by
  obtain ⟨j,hj,ho⟩ := h
  have hc : s.tokens[j]!.val.isFlowClose=false := by
    generalize s.tokens[j]!.val=v at *
    cases v <;> first | rfl | cases ho
  simp [underIndentedFlowValuePos?,hj,hc]

open L4YAML.Proofs.DirectiveReplay

lemma allow_last (ts : Array (Positioned YamlToken)) (ha : allowRun false (toks ts)=true)
    {j : Nat} (hj : prevRealIdx? ts ts.size=some j) : ts[j]!.val.isFlowClose=false := by
  cases ts with | mk l =>
  obtain ⟨u,rfl⟩ : ∃ u, u.reverse=l := ⟨l.reverse,List.reverse_reverse _⟩
  induction u with
  | nil => cases hj
  | cons p u ih =>
    rw [List.reverse_cons] at *
    let ts := Array.mk u.reverse
    have hx : Array.mk (u.reverse ++ [p]) = ts.push p := by apply Array.toList_inj.mp; simp [ts]
    rw [hx] at ha hj ⊢
    rw [toks_push,allowRun_snoc] at ha
    by_cases he : p.val=.placeholder
    · rw [Array.size_push,prevRealIdx?,push_getElem!_top,he,beq_self_eq_true,if_pos rfl,
        prevRealIdx?_push _ (Nat.le_refl _)] at hj
      rw [push_getElem!_below _ (prevRealIdx?_lt hj)]
      rw [he] at ha
      exact ih ha hj
    · rw [Array.size_push,prevRealIdx?_push_top he] at hj
      cases hj
      rw [push_getElem!_top]
      cases h : p.val <;> first | rfl | rw [h] at ha; cases ha

lemma allowed {i : String} {s : ScannerState} (path : ScanPrefix i s) (ha : s.allowDirectives=true) :
    underIndentedFlowValuePos? s=none := by
  rw [(inv_of_prefix path).allow] at ha
  unfold underIndentedFlowValuePos?
  split
  · rfl
  cases hj : prevRealIdx? s.tokens s.tokens.size with
  | none => rfl
  | some j => simp [allow_last s.tokens ha hj]

lemma document (p : ScannerState) : underIndentedFlowValuePos? (scanDocumentStart p)=none := by
  have ht : (scanDocumentStart p).tokens=(unwindIndents p (-1)).tokens.push
      {pos:=(unwindIndents p (-1)).currentPos,val:=.documentStart} := by
    unfold scanDocumentStart
    simp only [advanceN_preserves_tokens,ScannerState.emit]
    rfl
  exact pushed ht (by simp) rfl

lemma outside {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t)) : underIndentedFlowValuePos? t=none := by
  cases recipe_of_success hs with
  | structural hp hg h =>
    rename_i p c
    unfold scanNextToken_dispatchStructural at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals try contradiction
    all_goals simp only [Except.ok.injEq, Option.some.injEq] at h
    all_goals try contradiction
    all_goals subst_vars
    all_goals first
      | exact document _
      | exact offered (scanDocumentEnd_offerPred (by assumption))
      | exact allowed (.step path hs) ((scanDirective_fields p _ (by assumption)).2.2.trans
          (ScannerAllowDirectives.scanDirective_allowDirectives (by assumption)))
  | content hp _ _ _ _ _ _ hd =>
    obtain ⟨tk,htk,ht⟩ := dispatchContent_tokens_push_node hd
    apply pushed ht <;> rcases htk with h|h <;> cases tk <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty,YamlToken.isFlowClose]
  | indicator hp _ _ _ _ hd =>
    unfold scanNextToken_dispatchBlockIndicators at hd
    simp only [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals try contradiction
    all_goals simp only [Except.ok.injEq,Option.some.injEq] at hd
    all_goals first | contradiction | subst_vars; apply offered; first
      | exact scanBlockEntry_offerPred (by assumption)
      | exact scanKey_offerPred (by assumption)
      | exact scanValue_offerPred (by assumption)
  | flow hp hg hstr hcg hd =>
    rename_i p c
    have h0 : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hz]
    have h := FlowAdjacency.peel_flowAdj hd
    simp only [h0,beq_self_eq_true,ite_true,bind,Except.bind,pure,Except.pure] at h
    repeat' split at h
    all_goals try contradiction
    all_goals simp only [Except.ok.injEq,Option.some.injEq] at h
    all_goals first
      | contradiction
      | subst t; exact pushed (scanFlowSequenceStart_tokens _) (by simp) rfl
      | subst t; exact pushed (scanFlowMappingStart_tokens _) (by simp) rfl
end L4YAML.Tests.Guards.StreamTail
