module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedFlowSeek
public import L4YAML.Proofs.GrammarEquivalence.GrammarDualFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedFlowSeek
public import L4YAML.Proofs.GrammarEquivalence.GrammarDualFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan (FlowReceipt)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar read_seek_flow)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedCut (NativeLiteralReceipt)
open L4YAML.Tests.Guards.GrammarTrackedFlowAccept (aligned_piece)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarOwnedFlowSeek (seek)

open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarOriginLedger
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarPhaseFlowAccept (Piece piece_sync)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)

open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal


open L4YAML.Tests.Guards.GrammarFloorUntil
namespace L4YAML.Tests.Guards.GrammarFloorFlow
open L4YAML.Tests.Guards.GrammarDualFlowAccept (aligned_explicit_piece)
private lemma piece_literal {c : Char} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : L4YAML.Tests.Guards.GrammarRoleFlowSeek.Piece c q r a b u v) : GLit c q r := by
  cases h <;> assumption

lemma accept_floor_flow {i : String} {s p : ScannerState} {e : SurfPos} {c : Char}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (ht : FloorUntil i s e endStack endPS minDepth locked)
    (hnend : skipSep (surf i s) ≠ skipSep e)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hf : FlowChar c)
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hcontent : ContentGuards p) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t c ∧ FloorUntil i t e endStack endPS minDepth locked := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,⟨hq,_⟩,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r =>
      simp at hhead
      subst x
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases seek hTape hf hland hhead with ⟨_,_,_,hempty,_,_⟩ | ⟨r,k,x,y,qs,nextLive,nextEx,hrel,hpiece,hrest,hdelta,hex,hlock,hquiet,henotes⟩
  · exact (hnend (hq.symm.trans (hland.trans hempty.symm))).elim
  · have hcorr : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
    have hstack : agrees (adOf p) s.flowStack.toList.reverse := by
      unfold agrees
      have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
      rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hsyncp := FlowSync_preprocess s p c hp hsync
    have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsyncp
    have hrol : RoleRel s.flowStack.toList.reverse (nativeRole (adOf p)) x := by
      rcases hrole.trans hrel with hnil | hx
      · exact .inl hnil
      · by_cases hnil : s.flowStack.toList.reverse = []
        · exact .inl hnil
        · have hflow : s.inFlow = true := by
            have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
            rw [hh]
            cases hz : s.flowStack.toList.reverse <;> simp_all
          have hprep := role_prepare_preserves hflow (hreal hnil) hp
          have had : nativeRole (adOf p) = nativeRole p := by unfold adOf nativeRole; split <;> rfl
          exact .inr (had.trans (hprep.trans hx))
    have hpr : s.inFlow = true → LastTokenReal s.tokens := by
      intro hf
      apply hreal
      intro he
      have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
      simp [he,hf] at hfa
    have hpsync := prep_sync path hphase hpr hp
    have hpsyncad : Sync (adOf p) ps (keyMark (adOf p).tokens (adOf p).simpleKey) := by
      unfold adOf
      split <;> exact ⟨hpsync.length,hpsync.base,hpsync.active,hpsync.parked⟩
    obtain ⟨t,hd,htcorr,htstack,htrole,htreal⟩ :=
      L4YAML.Tests.Guards.GrammarRoleFlowSeek.piece_receipt hpiece.erase hcorr hstack hsyncad hrol
    have hrecipe : Recipe s (some t) := .flow hp hg hstruct hcontent hd
    have htsync := piece_sync hpiece hpsyncad hsyncad hd
    have halen : s.flowStack.toList.reverse.length = s.flowLevel := by
      have h := agreesSize hstack hsyncad
      rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp] at h
      exact h.symm
    have hentry : s.inFlow=true → x=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none := by
      intro hf hx
      have hn : s.flowStack.toList.reverse ≠ [] := by
        intro he
        simp [he] at halen
        simp [ScannerState.inFlow,←halen] at hf
      exact hfresh hf ((hrole.trans hrel).resolve_left hn |>.trans hx)
    obtain ⟨ks',o',ha',hf'⟩ := aligned_piece path hp hcl hpiece halen hAlign
      (fun n hn => (hTape.erase.erase.live_bounds n hn).2.2.1)
      (fun n hn => ⟨(hrest.erase.erase.live_bounds n hn).2.1,(hrest.erase.erase.live_bounds n hn).2.2.1⟩)
      hdelta hquiet hentry hd
    have hex' := aligned_explicit_piece path hp hpiece halen hExplicit
      (fun n hn => (hTape.erase.explicit_bounds n hn).2.2.1)
      (fun n hn => ⟨(hrest.erase.explicit_bounds n hn).2.1,(hrest.erase.explicit_bounds n hn).2.2.1⟩)
      hex henotes hd
    refine ⟨t,hrecipe,?_,r,y,v,qs,nextLive,nextEx,ks',o',?_,Or.inr htrole,?_,htsync,ha',hex',fun _ => htreal,?_⟩
    · have hl : GLit c landing r := piece_literal hpiece.erase
      have hi := L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents hd
      have had : (adOf p).indents=p.indents := by unfold adOf; split <;> rfl
      exact ⟨landing,r,hcl,hl,htcorr,hi.trans had⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) htcorr]; exact ⟨rfl,.inl rfl⟩
    · rw [htstack]
      exact hrest
    · intro _ he
      exact hf' (htrole.symm.trans he)





end L4YAML.Tests.Guards.GrammarFloorFlow
