module
public import L4YAML.Proofs.GrammarEquivalence.GrammarAtomicPlan
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeSuccessAdvance
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeDirective

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarAtomicPlan
namespace L4YAML.Tests.Guards.GrammarAtomicBoundary

/-- At a real atomic source boundary, no synthetic native cursor is supplied. -/
lemma prepared_boundary {i : String} {s t : ScannerState} {q : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hq : skipSep q=q) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧ ScannerSurfCorr p q ∧ q.chars.head?=some c := by
  obtain ⟨p,c,hp⟩ := successful_preprocess hs
  have hhash : c≠'#' := by intro h; subst c; exact no_success_hash hp hs
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨landing,hcorr,hskip⟩ := land_skip hsp hp
  have he : skipSep (surf i s)=landing := by
    rw [surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hcorr hhash]
  have hq' : q=landing := hq.symm.trans (hstart.trans he)
  subst q
  exact ⟨p,c,hp,hcorr,(peek_eq_head_of_corr hcorr).symm.trans (preprocess_peek_eq s p c hp)⟩

lemma actual_structural {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hn : scanNextToken_dispatchStructural p c ≠ .ok none) :
    scanNextToken_dispatchStructural p c=.ok (some t) := by
  cases recipe_of_success hs with
  | structural hpre _ hr => rw [hp] at hpre; cases hpre; exact hr
  | flow hpre _ hr _ _ | indicator hpre _ hr _ _ _ | content hpre _ hr _ _ _ _ _ =>
    rw [hp] at hpre; cases hpre; exact (hn hr).elim

lemma marker_start_test {p : ScannerState} {rest : List Char}
    (hc : ScannerSurfCorr p ⟨'-'::'-'::'-'::rest,0⟩)
    (hb : rest.head?.all isBlankBool=true) : atDocumentStart p=true := by
  simp only [atDocumentStart, ←hc.col_eq, peekAt_of_corr hc]
  cases rest <;> simp_all

lemma marker_finish_test {p : ScannerState} {rest : List Char}
    (hc : ScannerSurfCorr p ⟨'.'::'.'::'.'::rest,0⟩)
    (hb : rest.head?.all isBlankBool=true) : atDocumentEnd p=true := by
  simp only [atDocumentEnd, ←hc.col_eq, peekAt_of_corr hc]
  cases rest <;> simp_all

lemma start_receipt {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDirectivesEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) :
    t.flowLevel=0 ∧ skipSep (surf i t)=skipSep r := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_start_test hcorr hb
    have hstr : scanNextToken_dispatchStructural p '-'=.ok (some (scanDocumentStart p)) := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,pure,Except.pure]
    have hr := actual_structural hp hs (by rw [hstr]; simp)
    rw [hstr] at hr
    cases hr
    obtain ⟨f,hm,hf'⟩ := L4YAML.Proofs.StructureProduction.scanDocumentStart_prod p _ hcorr rest rfl rfl
    cases hm
    exact ⟨(dispatchStructural_preserves_flowLevel _ _ _ hstr).trans hpz,
      by rw [surf_of_corr (prefix_input (.step path hs)) hf']⟩

lemma finish_receipt {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDocumentEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) :
    t.flowLevel=0 ∧ skipSep (surf i t)=skipSep r := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_finish_test hcorr hb
    have hnot : atDocumentStart p=false := by simp [atDocumentStart,peekAt_of_corr hcorr]
    have hstr : scanNextToken_dispatchStructural p '.'≠.ok none := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure]
      split <;> simp
    have hr := actual_structural hp hs hstr
    have hlevel := (dispatchStructural_preserves_flowLevel _ _ _ hr).trans hpz
    have hd : scanDocumentEnd p=.ok t := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure] at hr
      split at hr <;> simp_all
    obtain ⟨f,hm,hf'⟩ := L4YAML.Proofs.StructureProduction.scanDocumentEnd_prod p _ hcorr rest rfl rfl t hd
    cases hm
    exact ⟨hlevel,by rw [surf_of_corr (prefix_input (.step path hs)) hf']⟩

lemma directive_step {s p t : ScannerState}
    (hp : scanNextToken_preprocess s=.ok (some (p,'%')))
    (hs : scanNextToken s=.ok (some t)) (hz : p.flowLevel=0) :
    scanDirective p=.ok t := by
  have hpk := preprocess_peek_eq s p '%' hp
  have h0 : p.peekAt? 0=p.peek? := rfl
  have hm : atDocumentStart p=false ∧ atDocumentEnd p=false := by simp [atDocumentStart,atDocumentEnd,h0,hpk]
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,hz]
  cases recipe_of_success hs with
  | structural hpre _ hr =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchStructural,hf,hm.1,hm.2,bind,Except.bind,pure,Except.pure] at hr
    split at hr
    · split at hr <;> simp_all
    · cases hr
  | flow hpre _ _ _ hr =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure] at hr
    split at hr <;> cases hr
  | indicator hpre _ _ _ _ hr =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure] at hr
  | content hpre _ _ _ _ _ _ hr =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchContent,canStartPlainScalarBool,isIndicatorBool] at hr

lemma directive_receipt {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SLDirective q r) :
    t.flowLevel=0 ∧ skipSep (surf i t)=skipSep r := by
  obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
  subst d
  obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
  simp at hch; subst c
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hd := directive_step hp hs hpz
  obtain ⟨m,hcm,he⟩ := L4YAML.Tests.Guards.GrammarTapeDirective.directive_receipt hm hcorr (preprocess_peek_eq s p '%' hp) hd
  exact ⟨(scanDirective_preserves_flowLevel _ _ hd).trans hpz,
    by rw [surf_of_corr (prefix_input (.step path hs)) hcm]; exact he⟩

end L4YAML.Tests.Guards.GrammarAtomicBoundary
