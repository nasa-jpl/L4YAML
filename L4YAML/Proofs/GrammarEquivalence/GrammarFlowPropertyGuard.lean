module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyStreamRun
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFollower

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarPropertyFlowPhase L4YAML.Tests.Guards.GrammarPropertyFlowNext
open L4YAML.Tests.Guards.GrammarNativePropertyPhase L4YAML.Tests.Guards.GrammarPropertyNativeFlow
open L4YAML.Tests.Guards.GrammarPropertyFollower
open L4YAML.Tests.Guards.GrammarLayoutNativeCut (layout_prepared native_nonempty)
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFlowPropertyGuard

def PropertyChar (c : Char) : Prop := c='&' ∨ c='!' ∨ c='*'

def Ready (p : ScannerState) (c : Char) : Prop :=
  (c='&' → propertyRunHasAnchor p=false ∧ propertyRunFull p=false ∧ propertyFollowerOk (anchorNameEnd p)=true) ∧
  (c='!' → propertyRunHasTag p=false ∧ propertyRunFull p=false ∧ propertyScanFollowerOk (scanTag p)=true) ∧
  (c='*' → lastTokenIsNodeProperty p=false ∧ propertyFollowerOk (anchorNameEnd p)=true)

lemma triv_ready {p : ScannerState} {c : Char} (h : ¬ PropertyChar c) : Ready p c := by
  exact ⟨fun h' => (h (.inl h')).elim,fun h' => (h (.inr (.inl h'))).elim,fun h' => (h (.inr (.inr h'))).elim⟩

lemma member_flow_property_ready {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : Ready p c := by
  obtain ⟨f,ev,h⟩ := GrammarPropertyStreamRun.native_layout hm path hf
  obtain ⟨hhash,hfloor⟩ := layout_prepared path hf (layout_erase h) hp
  obtain ⟨n,q0,u,w,ph,endPh,hi,hq0,hsub,hw,hrole,hreal,hph,ht⟩ := h
  have hne := native_nonempty path hf
  rcases next ht hq0 with ⟨he,_,_,_,_⟩|⟨r,k,v,now,later,nextPhase,hq,hev,hfrag,hrest⟩
  · exact (hne he).elim
  have halign : skipSep q0=skipSep (surf i s) := gstar_sswhite_skip hw
  obtain ⟨hcorr,hbyte⟩ := source_landing path halign hp hhash
  generalize hqe : skipSep q0=q at hq hfrag hcorr hbyte halign
  have hphPrep := prepared hf hreal hp hph
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  generalize hsrcstack : s.flowStack.toList.reverse=stack at hfrag hne
  cases hfrag with
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ =>
    cases hl; simp at hbyte; subst c; exact triv_ready (by simp [PropertyChar])
  | neutral hr hn hsig =>
    have hmode : (!k.isEmpty)=true := by cases k with | nil => exact (hne rfl).elim | cons => rfl
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | plain h _ _ =>
      obtain ⟨d,cs,hq,hfacts⟩ := plain_facts h
      rw [hq] at hbyte; simp at hbyte; subst c
      exact triv_ready (by exact fun h => h.elim hfacts.noAnchor (fun h => h.elim hfacts.noTag hfacts.noAlias))
    | comma hl | question hl _ | colon hl _ | gluedColon hl =>
      cases hl; simp at hbyte; subst c; exact triv_ready (by simp [PropertyChar])
    | quotedSingle h _ _ =>
      have hh : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [hh] at hbyte; cases hbyte; exact triv_ready (by simp [PropertyChar])
    | quotedDouble h _ =>
      have hh : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [hh] at hbyte; cases hbyte; exact triv_ready (by simp [PropertyChar])
    | anchor hlex hEnd hallow =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '&' from by obtain ⟨_,_,rfl⟩ := anchor_head hlex; rfl))
      subst c
      have hr := anchor_ready hphPrep hallow
      refine ⟨fun _ => ⟨hr.1,hr.2,?_⟩,by simp,by simp⟩
      exact anchor_follower hcorr hlex (by rw [hpf]; exact (hmode ▸ hEnd) (by have := anchor_col hlex; omega))
    | tag hlex ht hEnd hallow =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '!' from by obtain ⟨_,_,rfl⟩ := tag_head hlex; rfl))
      subst c
      have hr := tag_ready hphPrep hallow
      refine ⟨by simp,fun _ => ⟨hr.1,hr.2,?_⟩,by simp⟩
      exact tag_follower hcorr hlex ht (by rw [hpf]; exact (hmode ▸ hEnd) (by have := tag_col hlex; omega))
    | alias hlex ht hEnd =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '*' from by obtain ⟨_,_,rfl⟩ := alias_head hlex; rfl))
      subst c
      refine ⟨by simp,by simp,fun _ => ⟨alias_ready hphPrep,?_⟩⟩
      exact alias_follower hcorr hlex (by rw [hpf]; exact (hmode ▸ hEnd) (L4YAML.Proofs.StreamAccum.aliasNode_col_pos hlex))

end L4YAML.Tests.Guards.GrammarFlowPropertyGuard
