module
public import L4YAML.Proofs.GrammarEquivalence.KeyCloseComplete

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.InheritedPropertyGate L4YAML.Tests.Guards.InheritedRunComplete
open L4YAML.Tests.Guards.FutureKeyOrigin L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.ContentFrontierClosure
open L4YAML.Tests.Guards.IndicatorKindClosure
namespace L4YAML.Tests.Guards.KeyAheadComplete
lemma property_step_actual {s u : ScannerState} (hok : scanNextToken s = .ok (some u))
    (h0 : s.flowLevel = 0) (hu0 : u.flowLevel = 0)
    (hdp : u.directivesPresent = false) (hpl : PropLast u) :
    ∃ q d, scanNextToken_preprocess s = .ok (some (q,d)) ∧ ContentStep q u d ∧ (d = '&' ∨ d = '!') := by
  obtain ⟨q,c,hq,hk⟩ := step_kind hok
  have hfl := preprocess_preserves_flowLevel _ _ _ hq
  rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
  · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
    cases hdp
  · exfalso
    rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
    · exact not_propLast_docStart q hpl
    · obtain ⟨ends,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q u hd
      obtain ⟨t,ht,hv⟩ := hpl
      have htoks : u.tokens = (q.tokens.toList ++ ends).toArray.push de := by
        apply Array.ext'
        simpa using htk
      rw [htoks,Array.back?_push] at ht
      obtain rfl := Option.some.inj ht
      rw [hde] at hv
      cases hv
  · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact h0)
    omega
  · exact (TPendingNode.not_propLast_dispatchBlock hi.2 hpl).elim
  · by_cases hpr : c = '&' ∨ c = '!'
    · exact ⟨q,c,hq,hc,hpr⟩
    · exact ((nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast hpl).elim

/-- The actual property look-ahead cannot be owed when its following
content really becomes a confirmed implicit key. -/
lemma owed_ahead_refuted {input : String} {s u p t : ScannerState} {c : Char}
    (B : BaseStep input s u) (hu0 : u.flowLevel = 0)
    (ho : ∀ q d, scanNextToken_preprocess s = .ok (some (q,d)) → ContentStep q u d →
        d = '&' ∨ d = '!' → KeyOwed ⟨input.toList,0⟩ s q u d ∧
        (PropStepClear input s → PropRunOwed s q d))
    (hp : scanNextToken_preprocess u = .ok (some (p,c))) (hc : ContentStep p t c)
    (ht : scanNextToken u = .ok (some t)) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hpl : PropLast u) (hNo : ¬ PropOwed u p t c) : False := by
  have pathU := B.2.2.1.step B.1
  have pathT := pathU.step ht
  obtain ⟨hpipe,hgt,hLine,hKeyLine,hPoss,_,_⟩ := content_demand_same_line pathU ht hp hc h0 hd
  have hsDir : u.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  have hFlags := property_flags_of_prefix pathU hu0 hsDir hpl
  have hLn : p.line = u.line := by
    have hle := preprocess_line_ge hp
    have hge : ¬ u.line < p.line := fun h => hNo (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    omega
  have hStay := preprocess_of_line_eq hp hLn
  have hi := hStay.1 ((bundle_of_prefix pathU).cf.floor hFlags.1)
  have hk := hStay.2 hFlags.2.1
  have hAmp : c ≠ '&' := fun h => hNo (.inl h)
  have hBang : c ≠ '!' := fun h => hNo (.inr (.inr (.inl h)))
  have hTKey : t.simpleKey.pos = u.simpleKey.pos := by
    rw [(dispatchContent_value_key_facts hc.2.2 hAmp hBang hpipe hgt).1.2.2]
    have h : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    rw [h,hk]
  have hTStack : t.indents = u.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc.2.2]
    have h : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
    rw [h,hi]
  have hTDoc : t.docStartLine = u.docStartLine := by
    rw [dispatchContent_docStartLine hc.2.2]
    have h : (adOf p).docStartLine = p.docStartLine := by unfold adOf; split <;> rfl
    rw [h,preprocess_preserves_docStartLine _ _ _ hp]
  have hTIv : t.implicitValueLine = u.implicitValueLine := by
    rw [dispatchContent_implicitValueLine hc.2.2,adOf_ivl,preprocess_preserves_implicitValueLine _ _ _ hp]
  have hULine : u.line = t.line := hLn.symm.trans hLine
  obtain ⟨q,d,hq,hcu,hChar⟩ := property_step_actual B.1 B.2.1 hu0 hsDir hpl
  have hqPeek : (adOf q).peek? = some d := by rw [adOf_peek]; exact preprocess_some_peek hq
  have hqKey : u.simpleKey = q.simpleKey := by
    have h : u.simpleKey = (adOf q).simpleKey := by
      rcases hChar with rfl | rfl
      · exact (dispatchContent_anchor_simpleKey hcu.2.2).1
      · exact (dispatchContent_tag_simpleKey hcu.2.2).1
    rw [h]; unfold adOf; split <;> rfl
  have hqStack : u.indents = q.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcu.2.2]
    split <;> rfl
  have hqLine : u.line = q.line := by
    have h : u.line = (adOf q).line := by
      rcases hChar with rfl | rfl
      · exact (dispatchContent_anchor_line_nic hqPeek hcu.2.2).1
      · exact (dispatchContent_tag_line_nic hqPeek hcu.2.2).1
    rw [h]; unfold adOf; split <;> rfl
  have hqDoc : u.docStartLine = q.docStartLine := by
    rw [dispatchContent_docStartLine hcu.2.2]; split <;> rfl
  have hqIv : u.implicitValueLine = q.implicitValueLine := by
    rw [dispatchContent_implicitValueLine hcu.2.2]; split <;> rfl
  have hqPoss : q.simpleKey.possible = true := by rwa [hk,hqKey] at hPoss
  have hqKeyLine : q.simpleKey.pos.line = q.line := by rw [hk,hqKey] at hKeyLine; omega
  obtain ⟨hoKey,hoRun⟩ := ho q d hq hcu hChar
  by_cases hFresh : q.simpleKey.pos.offset = q.offset
  · -- Spend the same fresh theorem directly at this producer, not an arbitrary history.
    have hNoKey := future_fresh_landing_not_owed B.2.2.1 B.1 B.2.1 hq pathT h0 hd
      (by rw [hTKey,hqKey]) (hTStack.trans hqStack) hqPoss (hqLine.symm.trans hULine)
      (hTDoc.trans hqDoc) (hTIv.trans hqIv) hFresh hcu.1 (notBoundary_of_col0 hcu.not_boundary)
      (block_step_bare B.1 hq
         (L4YAML.Tests.Guards.FinishedParkGate.content_actual_structural_none B.1 hq hcu
           ((preprocess_preserves_flowLevel _ _ _ hq).trans B.2.1)))
      (by rcases hChar with rfl | rfl <;> decide)
      (by rcases hChar with rfl | rfl <;> decide)
      (by rcases hChar with rfl | rfl <;> decide)
      (by rcases hChar with rfl | rfl <;> unfold L4YAML.Proofs.LineOpenGuard.OffLine <;> decide)
    exact hNoKey (key_owed_open_residue (by rcases hChar with rfl | rfl <;> decide)
       (by rcases hChar with rfl | rfl <;> decide) hqLine hoKey)
  · have hnb := notBoundary_of_col0 hcu.not_boundary
    obtain ⟨hK,hL,hSt,_,_,_,hP0,_⟩ := inherited_prep_origin B.2.2.1 B.2.1 hq hqPoss hqKeyLine hFresh hnb
    have hProp := (inherited_prep_property_or_colon B.2.2.1 B.2.1 hq hqPoss hqKeyLine hFresh hnb
        (by rcases hChar with rfl | rfl <;> decide)
        (by rcases hChar with rfl | rfl <;> decide)
        (by rcases hChar with rfl | rfl <;> decide)
        (by rcases hChar with rfl | rfl <;> decide)
        (by rcases hChar with rfl | rfl <;> decide)).resolve_right (by rcases hChar with rfl | rfl <;> decide)
    have hPropS := propLast_of_kept_property B.2.2.1 hcu.1 hq hSt hProp
    have hDirS : s.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hq]
      exact hcu.1
    have hClear := future_property_clear B.2.2.1 B.2.1 hDirS hPropS pathT h0 hd
      (by rw [hTKey,hqKey,hK]) (hTStack.trans (hqStack.trans hSt)) hP0
      (hL.symm.trans (hqLine.symm.trans hULine))
      (hTDoc.trans (hqDoc.trans (preprocess_preserves_docStartLine _ _ _ hq)))
      (hTIv.trans (hqIv.trans (preprocess_preserves_implicitValueLine _ _ _ hq)))
    exact inherited_property_more_not_owed B.2.2.1 B.2.1 hq hcu hChar hqPoss hqKeyLine hFresh (hoRun hClear)
end L4YAML.Tests.Guards.KeyAheadComplete
