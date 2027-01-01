module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutAliasTrailing
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleFlowSeek

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarRoleFlowSeek L4YAML.Tests.Guards.GrammarRoleFlowPlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFlowCloseTrailing

def CloseChar (c : Char) : Prop := c=']' ∨ c='}'

lemma member_close_receipt {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : CloseChar c) :
    ∃ t, scanNextToken_dispatchFlowIndicators (adOf p) c=.ok (some t) := by
  obtain ⟨f,hl⟩ := native_layout hm path hf
  obtain ⟨sel⟩ := selected path hf hl hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := sel
  have had := adOf_flow_prep path hf hp
  rw [had]
  have hstack : agrees p s.flowStack.toList.reverse := by
    unfold agrees; rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
  have hsync := FlowSync_preprocess s p c hp (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hpr : nativeRole p=u := (role_prepare_preserves hf hreal hp).trans hrole
  generalize hsrcstack : s.flowStack.toList.reverse=stack at hfrag hstack
  cases hfrag with
  | seqOpen hl _ | mapOpen hl _ => cases hl; simp at hbyte; subst c; simp [CloseChar] at hc
  | seqClose hl ht =>
    have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ']' from by cases hl; rfl))
    subst c
    obtain ⟨t,hd,_⟩ := piece_receipt (.closeSeq hl ht) hcorr hstack hsync (Or.inr hpr)
    exact ⟨t,hd⟩
  | mapClose hl ht =>
    have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '}' from by cases hl; rfl))
    subst c
    obtain ⟨t,hd,_⟩ := piece_receipt (.closeMap hl ht) hcorr hstack hsync (Or.inr hpr)
    exact ⟨t,hd⟩
  | neutral hr hn hsig =>
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | plain h _ _ =>
      obtain ⟨d,cs,hq,hfacts⟩ := plain_facts h
      rw [hq] at hbyte; simp at hbyte; subst c
      exact (hc.elim hfacts.noFlow.2.1 hfacts.noFlow.2.2.2.1).elim
    | comma hl | question hl _ | colon hl _ | gluedColon hl =>
      cases hl; simp at hbyte; subst c; simp [CloseChar] at hc
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte; subst c; simp [CloseChar] at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte; subst c; simp [CloseChar] at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte; subst c; simp [CloseChar] at hc
    | quotedSingle h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hbyte; cases hbyte; simp [CloseChar] at hc
    | quotedDouble h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hbyte; cases hbyte; simp [CloseChar] at hc

end L4YAML.Tests.Guards.GrammarFlowCloseTrailing
