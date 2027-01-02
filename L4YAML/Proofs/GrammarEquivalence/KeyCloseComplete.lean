module
public import L4YAML.Proofs.GrammarEquivalence.InheritedRunComplete

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.InheritedPropertyGate L4YAML.Tests.Guards.InheritedRunComplete
open L4YAML.Tests.Guards.FlowMarkerGate L4YAML.Tests.Guards.FreshFlowComplete
open L4YAML.Tests.Guards.KeyDemandFrontier
namespace L4YAML.Tests.Guards.KeyCloseComplete
/-- A recorded owed flow-open is impossible if its actual matching close
has an inherited colon demand. No bound on nesting depth. -/
lemma owed_close_refuted {input : String} {s t : ScannerState} {P : ScannerState → Prop}
    (C : CloseStep input s t) (path : KeyOpenPathOn P input s) (hd : InheritedColon t) : False := by
  obtain ⟨p,hp,hbound⟩ := open_path_landing (retain_open_producer path)
  obtain ⟨a,q,c,h0,hpre,⟨heq,hP⟩,hk,hiv,hi⟩ := hp.close C.1 C.2.2.1
  have hdocS : s.docStartLine = p.docStartLine :=
    path_docStart hp (fun _ h => by rw [h.1])
  have hA : s.allowDirectives = false := by
    obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,_⟩ := hp.base
    exact ha
  have hdoc : t.docStartLine = q.docStartLine := by
    rw [heq]; exact (flow_step_docStart C.1 C.2.1 hA).trans hdocS
  have hbound' : q.line ≤ s.line := by rw [heq]; exact hbound
  have hle := step_line_le C.2.2.2.1 C.1
  obtain ⟨_,x,y,d,hPath,hOpen,h0X,h1Y,hpreX,hResid,hPR⟩ := hP
  have pathT := C.2.2.2.1.step C.1
  obtain ⟨_,hposs,hkl⟩ := inherited_colon_same_line pathT C.2.2.1 hd
  have hpossP : q.simpleKey.possible = true := by rw [← hk]; exact hposs
  have hf := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpreX (bundle_of_prefix hPath).cf
    (bundle_of_prefix hPath).base).key hpossP
  unfold L4YAML.Proofs.ColFloor.Behind at hf
  have hln : q.simpleKey.pos.line = t.line := by rw [← hk]; exact hkl
  have hqline : q.line = t.line := by omega
  have hKeyLine : q.simpleKey.pos.line = q.line := by omega
  by_cases hFresh : q.simpleKey.pos.offset = q.offset
  · exact fresh_flow_open_not_owed hPath hOpen h0X h1Y hpreX pathT C.2.2.1 hd hk hi hqline hdoc hiv hFresh hResid
  · have hnb := flow_open_not_boundary hOpen h0X h1Y hpreX
    have hbr := (open_step_bracket hOpen h0X h1Y).2 q d hpreX
    have hsDir := (open_step_bracket hOpen h0X h1Y).1
    have hdp : q.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hpreX]
      exact hsDir
    obtain ⟨hK,hL,hSt,_,_,_,hP0,hKl0⟩ := inherited_prep_origin hPath h0X hpreX hpossP hKeyLine hFresh hnb
    have hProp := (inherited_prep_property_or_colon hPath h0X hpreX hpossP hKeyLine hFresh hnb
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)).resolve_right (by rcases hbr with rfl | rfl <;> decide)
    have hpl := propLast_of_kept_property hPath hdp hpreX hSt hProp
    have hClear := future_property_clear hPath h0X hsDir hpl pathT C.2.2.1 hd
      (by rw [hk,hK]) (hi.trans hSt) hP0 (hL.symm.trans hqline)
      (hdoc.trans (preprocess_preserves_docStartLine _ _ _ hpreX))
      (hiv.trans (preprocess_preserves_implicitValueLine _ _ _ hpreX))
    obtain ⟨_,_,hC,hNext⟩ := inherited_property_landing hPath h0X hpreX hdp hpossP hKeyLine hFresh hnb hProp
    have hOff : q.offset ≠ x.offset := by
      intro h
      obtain ⟨sp,hcorr⟩ := corr_of_prefix hPath
      obtain ⟨spP,hcorrP⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcorr _ _ hpreX
      have he : x.peek? = q.peek? := L4YAML.Proofs.ScalarWalkColFloor.peek_congr
        (L4YAML.Proofs.TabIndentBridge.preprocess_input hpreX).symm h.symm (by
          rw [hcorr.end_eq,hcorrP.end_eq,L4YAML.Proofs.TabIndentBridge.preprocess_input hpreX])
      unfold NextIsSep at hNext
      rw [he,preprocess_some_peek hpreX] at hNext
      rcases hbr with rfl | rfl <;>
        simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hNext
    rcases hPR hClear with h | h | h | h
    · omega
    · exact hC h
    · exact hOff h
    · omega
end L4YAML.Tests.Guards.KeyCloseComplete
