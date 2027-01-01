module
public import L4YAML.Proofs.GrammarEquivalence.InheritedPropertyGate

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.InheritedPropertyGate L4YAML.Tests.Guards.FutureKeyOrigin
open L4YAML.Tests.Guards.ContentFrontierClosure
namespace L4YAML.Tests.Guards.InheritedRunComplete

/-- A nonfresh same-line property landing keeps the actual token run and
cannot cross the line or attach without separation. -/
lemma inherited_property_landing {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hdp : p.directivesPresent = false) (hPoss : p.simpleKey.possible = true)
    (hLine : p.simpleKey.pos.line = p.line) (hFresh : p.simpleKey.pos.offset ≠ p.offset)
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true))
    (hProp : lastTokenIsNodePropertyOnLine p.tokens p.line = true) :
    p.tokens = s.tokens ∧ p.line = s.line ∧ s.col ≠ 0 ∧ NextIsSep s := by
  obtain ⟨_,hl,hi,hFlag,_,_,_,_⟩ := inherited_prep_origin path h0 hp hPoss hLine hFresh hnb
  have hpl := propLast_of_kept_property path hdp hp hi hProp
  have hsDir : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  obtain ⟨prev,q,d,pathPrev,hprev,hq,hstep,hcs,hChar⟩ :=
    L4YAML.Tests.Guards.IndicatorKindClosure.property_step_of_prefix path h0 hsDir hpl
  have hNext : NextIsSep s := by
    rcases hChar with rfl | rfl
    · exact dispatchContent_anchor_next hcs.2.2
    · exact dispatchContent_tag_next hcs.2.2
  have hCol : s.col ≠ 0 := by
    intro hc0
    have hflag := lineStart_of_content hprev hq hcs hc0
    have hsk := (property_flags_of_prefix path h0 hsDir hpl).2.1
    rw [hsk] at hflag; cases hflag
  have hFlags := property_flags_of_prefix path h0 hsDir hpl
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨_,_,_,hDisj,_,_,_,_,_⟩ := preprocess_some_ssl_comments_landing s sp p c hcorr hp (GStar.nil _)
    (fun _ _ => hNext.gate)
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  rcases hDisj with ⟨_,_,hCross⟩ | ⟨_,_,_,_,hKeep⟩
  · have hk := (hCross (by rw [hcorr.col_eq]; exact hCol) hnf).2.2.1
    rw [hFlag] at hk; cases hk
  · exact ⟨(hKeep hFlags.1 hFlags.2.1).2.1,hl,hCol,hNext⟩

/-- Use item 1017 at the actual preceding property, with the inherited key's gate. -/
lemma inherited_property_more_not_owed {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hcs : ContentStep p t c) (hc : c = '&' ∨ c = '!')
    (hPoss : p.simpleKey.possible = true)
    (hLine : p.simpleKey.pos.line = p.line) (hFresh : p.simpleKey.pos.offset ≠ p.offset) :
    ¬ PropRunOwed s p c := by
  have hnb := notBoundary_of_col0 hcs.not_boundary
  have hProp := (inherited_prep_property_or_colon path h0 hp hPoss hLine hFresh hnb
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)).resolve_right (by rcases hc with rfl | rfl <;> decide)
  obtain ⟨_,_,hi,ha,_,_,_,_⟩ := inherited_prep_origin path h0 hp hPoss hLine hFresh hnb
  have hpl := propLast_of_kept_property path hcs.1 hp hi hProp
  have hsDir : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hcs.1
  obtain ⟨prev,q,d,pr,hz,hq,hs,hd,hc'⟩ :=
    L4YAML.Tests.Guards.IndicatorKindClosure.property_step_of_prefix path h0 hsDir hpl
  have step : L4YAML.Proofs.Serialization.TraceOf.ContentTransports.PropStep input prev s :=
    ⟨pr,hs,hz,q,d,hq,hd,hc'⟩
  exact L4YAML.Proofs.Serialization.TraceOf.ContentTransports.not_runOwed step h0 hp hcs hc ha

/-- Follow the actual property producers backwards from a later confirmed
colon. The measure strictly decreases at each property dispatch. -/
lemma future_property_clear {input : String} {s t : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hsDir : s.directivesPresent = false) (hpl : PropLast s)
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hKey : t.simpleKey.pos = s.simpleKey.pos) (hStack : t.indents = s.indents)
    (hPoss : s.simpleKey.possible = true) (hLine : s.line = t.line)
    (hDoc : t.docStartLine = s.docStartLine) (hIv : t.implicitValueLine = s.implicitValueLine) :
    PropStepClear input s := by
  obtain ⟨prev,p,c,pathPrev,hPrev0,hp,hok,hcs,hc⟩ :=
    L4YAML.Tests.Guards.IndicatorKindClosure.property_step_of_prefix path h0 hsDir hpl
  have hpk : (adOf p).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hp
  have hsk : s.simpleKey = p.simpleKey := by
    have h : s.simpleKey = (adOf p).simpleKey := by
      rcases hc with rfl | rfl
      · exact (dispatchContent_anchor_simpleKey hcs.2.2).1
      · exact (dispatchContent_tag_simpleKey hcs.2.2).1
    rw [h]; unfold adOf; split <;> rfl
  have hi : s.indents = p.indents := by
    rw [L4YAML.Proofs.PreprocessIndentStable.dispatchContent_props_indents hc hcs.2.2]
    split <;> rfl
  have hl : s.line = p.line := by
    have h : s.line = (adOf p).line := by
      rcases hc with rfl | rfl
      · exact (dispatchContent_anchor_line_nic hpk hcs.2.2).1
      · exact (dispatchContent_tag_line_nic hpk hcs.2.2).1
    rw [h]; unfold adOf; split <;> rfl
  have hD : s.docStartLine = p.docStartLine := by
    rw [dispatchContent_docStartLine hcs.2.2]; split <;> rfl
  have hI : s.implicitValueLine = p.implicitValueLine := by
    rw [dispatchContent_implicitValueLine hcs.2.2]; split <;> rfl
  have hPos : p.simpleKey.possible = true := by rwa [hsk] at hPoss
  have hKl : p.simpleKey.pos.line = p.line := by
    obtain ⟨_,_,h⟩ := inherited_colon_same_line pathT ht hd
    rw [hKey,hsk] at h
    omega
  by_cases hFresh : p.simpleKey.pos.offset = p.offset
  · exact future_fresh_property_clear pathPrev hok hPrev0 hp hcs hc pathT ht hd
      (by rwa [hsk] at hKey) (hStack.trans hi) hPos (hl.symm.trans hLine)
      (hDoc.trans hD) (hIv.trans hI) hFresh
  · have hNo := inherited_property_more_not_owed pathPrev hPrev0 hp hcs hc hPos hKl hFresh
    have hnb := notBoundary_of_col0 hcs.not_boundary
    obtain ⟨hK,hL,hSt,_,_,_,hP,_⟩ := inherited_prep_origin pathPrev hPrev0 hp hPos hKl hFresh hnb
    have hProp := (inherited_prep_property_or_colon pathPrev hPrev0 hp hPos hKl hFresh hnb
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)).resolve_right (by rcases hc with rfl | rfl <;> decide)
    have hPrevProp := propLast_of_kept_property pathPrev hcs.1 hp hSt hProp
    have hPrevDir : prev.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact hcs.1
    have hLt : prev.offset < s.offset := by
      have hle := preprocess_offset_ge _ _ _ hp
      have hlt := L4YAML.Proofs.KeySlot.content_offset hp hcs
      omega
    have hClear := future_property_clear pathPrev hPrev0 hPrevDir hPrevProp pathT ht hd
      (by rw [hKey,hsk,hK]) (hStack.trans (hi.trans hSt)) hP (hL.symm.trans (hl.symm.trans hLine))
      (hDoc.trans (hD.trans (preprocess_preserves_docStartLine _ _ _ hp)))
      (hIv.trans (hI.trans (preprocess_preserves_implicitValueLine _ _ _ hp)))
    exact .more hClear pathPrev hok hPrev0 hp hcs hc hNo
termination_by s.offset

end L4YAML.Tests.Guards.InheritedRunComplete
