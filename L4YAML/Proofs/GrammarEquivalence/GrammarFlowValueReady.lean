module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower adOf_flow_prep colon_adjacency colon_dispatch_value)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOwnedColonCut
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (QuietAt)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedCut (NativeLiteralReceipt)


open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.ScannerEkStack
open L4YAML.Tests.Guards.GrammarSpanColonAccept (LineGuard)

open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal


open L4YAML.Tests.Guards.GrammarFloorUntil
namespace L4YAML.Tests.Guards.GrammarFlowValueReady
lemma floor_value_ready {i : String} {s p : ScannerState} {e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (ht : FloorUntil i s e endStack endPS minDepth locked) (hf : s.inFlow = true)
    (hnend : skipSep (surf i s)≠skipSep e)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hselect : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,hq,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p ':' hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq.1,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hnonempty : s.flowStack.toList.reverse ≠ [] := by
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    intro he
    simp [he,hf] at hh
  have hrole' := hrole.resolve_left hnonempty
  have had := adOf_flow_prep path hf hp
  have hselect0 : (p.peekAt? 1).all (fun c => isBlankBool c || isFlowIndicatorBool c) = true ∨ nativeRole s=.json := by
    rw [had] at hselect
    cases hnext : p.peekAt? 1 with
    | none => exact .inl rfl
    | some n =>
      cases hblank : isBlankBool n || isFlowIndicatorBool n
      · exact .inr ((L4YAML.Tests.Guards.GrammarFlowGlued.glued_candidate_iff path hf (hreal hnonempty) hp hnext hblank).mp hselect).1
      · exact .inl (by simp [hnext,hblank])
  have hselect' : SourceColonFollower landing ∨ u = .json := by
    rcases hselect0 with he | he
    · exact .inl (by unfold SourceColonFollower; rwa [peekAt_of_corr hcl] at he)
    · exact .inr (hrole'.symm.trans he)
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next hTape with ⟨hzero,_,_,hempty,_,_⟩ | ⟨r,k,x,y,rs,nextLive,nextEx,hrel,hn,hfrag,hrest,hdelta,hex,hquiet,hnotes,henotes,hown⟩
  · exact (hnend (hq.1.symm.trans hempty)).elim
  · have he := hrel.resolve_left hnonempty
    subst x
    rw [hland] at hfrag hdelta hex hown
    obtain ⟨tail,hps,hrs,hk,hy,hpiece,hfol⟩ := significant_colon hfrag hnonempty hhead hselect'
    subst ps; subst rs; subst k; subst y
    have hmark : activeMark s = false := by
      have hh := hphase.active hf
      simpa using hh.symm
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hstack : agrees p s.flowStack.toList.reverse := by
      unfold agrees
      rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have hfollow : OrdinaryColonFollow r.chars ∨ (LastTokenReal s.tokens ∧ nativeRole s = .json) := by
      rcases hfol with he | he
      · exact .inl he
      · exact .inr ⟨hreal hnonempty,hrole'.trans he⟩
    have halen : s.flowStack.toList.reverse.length = s.flowLevel := by
      have h := agreesSize hstack (FlowSync_preprocess s p ':' hp hsync)
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at h
      exact h.symm
    have hline : LineGuard p := by
      intro hposs hseq hstamp
      have hseqhead : s.flowStack.toList.reverse.head?=some true := by
        simp only [ScannerState.isInFlowSequence,Bool.and_eq_true,beq_iff_eq] at hseq
        have hs := hseq.2
        rw [List.head?_reverse]
        rw [←L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
        simpa [Array.back?,List.getLast?_eq_getElem?] using hs
      rcases hown hseqhead rfl rfl rfl with hfr | ⟨n,hm,hd,hn⟩ | ⟨n,hm,hd,hn⟩
      · have hfresh' : nativeRole s=.fresh := hrole'.trans hfr
        obtain ⟨ha,he⟩ := hfresh hf hfresh'
        exact fresh_empty_key_line hf ha he hp hcl
      · obtain ⟨_,_,_,_,hspan,hline⟩ := hTape.erase.erase.live_bounds n hm
        rw [←hn] at hcl
        exact prepared_colon_line hAlign hm (hd.trans halen) hf hp hcl hspan hline
      · exact explicit_line_guard hExplicit hm (hd.trans halen) hf hp hposs hseq hstamp
    have hv := (prepared_value_iff_one_line path hf hp hcl hpiece hfollow (hreal hnonempty) hmark).mpr hline
    simpa [had] using hv

end L4YAML.Tests.Guards.GrammarFlowValueReady
