module
public import L4YAML.Proofs.GrammarEquivalence.FreshFlowComplete

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.KeySeqGate L4YAML.Tests.Guards.FreshWhiteComplete
open L4YAML.Tests.Guards.FinishedParkGate L4YAML.Tests.Guards.FlowMarkerGate
namespace L4YAML.Tests.Guards.FutureKeyOrigin
/-- A fresh starting key on the same line as its eventual actual colon cannot
be owed at any successful content or flow-opening step. This is independent of
the scanner step at which the colon demand is eventually read. -/
lemma future_fresh_landing_not_owed {input : String} {s p b t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some b)) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hk : t.simpleKey.pos = p.simpleKey.pos) (hi : t.indents = p.indents)
    (hPoss : p.simpleKey.possible = true) (hline : p.line = t.line)
    (hDoc : t.docStartLine = p.docStartLine) (hIv : t.implicitValueLine = p.implicitValueLine)
    (hfresh : p.simpleKey.pos.offset = p.offset)
    (hdp : p.directivesPresent = false)
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true))
    (hbare : scanNextToken_checkBareDocument p = .ok ())
    (hnW : ¬ (c = ' ' ∨ c = '\t')) (hnB : isLineBreakBool c = false)
    (hnHash : c ≠ '#') (hOffLine : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c) :
    ¬ KeyOpenResidue ⟨input.toList,0⟩ s p := by
  intro ho
  have hdpS : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  obtain ⟨_,_,hKl⟩ := inherited_colon_same_line pathT ht hd
  have hpLine : p.simpleKey.pos.line = p.line := by rw [← hk,hline]; exact hKl
  have hFlag := fresh_flag_from_possible (bundle_of_prefix path).kbc hp hPoss hfresh
  have hOff : t.simpleKey.pos.offset = p.offset := by rw [hk,hfresh]
  have hTin : t.input = p.input := by
    rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hp,(cursorInv_of_prefix pathT).2,(cursorInv_of_prefix path).2]
  have ⟨hivT,hmT⟩ := inherited_colon_gates pathT ht hd
  have hiv : p.implicitValueLine ≠ some p.line := by rw [← hIv,hline]; exact hivT
  have hm : p.markerOnLine = false := by
    unfold ScannerState.markerOnLine at hmT ⊢
    rw [← hDoc,hline]; exact hmT
  have hcf := L4YAML.Proofs.ColFloor.preprocess_colfloor hp (bundle_of_prefix path).cf (bundle_of_prefix path).base
  have hleft := demanded_landing_map_or_seq pathT ht hd hi hk hPoss hpLine hcf
  have hRed := route_reduced (open_route_rest ho) hleft
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base
  have hmono := L4YAML.Proofs.IndentStackMono.preprocess_mono hp (bundle_of_prefix path).mono
  have atColumn := fresh_white_at_column_refuted path h0 hp pathT ht hd hOff hTin hPoss hfresh
    hm hdp hnW hnB hnHash hOffLine
  rcases hRed with ⟨⟨ks,hk⟩,hW⟩ | ⟨⟨ks,hk⟩,hW⟩ | ⟨hnMap,hnSeq,hf | hl | hw⟩
  · have hci := levelsOf_head_width hb hmono hk
    exact atColumn (by simpa using Int.le_of_eq hci) hW
  · have hci := levelsOf_head_width hb hmono hk
    exact atColumn (by simpa using Int.le_of_eq hci) hW
  · have hr : p.currentIndent < (p.col : Int) := by
      by_cases hr : p.currentIndent < (p.col : Int)
      · exact hr
      · exact ((hleft (by omega)).elim hnMap hnSeq).elim
    obtain ⟨_,_,_,_,_,_,hlast⟩ := hf
    rcases hlast with hNode | hStay
    · exact fresh_right_completed_refuted path h0 hp hnb hbare hFlag hr hNode
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨prior,q,d,_,hprev,hq,_,hcs,_⟩ :=
        L4YAML.Tests.Guards.IndicatorKindClosure.property_step_of_prefix path h0 hdpS hStay.1
      have hls := lineStart_of_content hprev hq hcs
      have hO := propOpen_of_stayProp hs h0 hp hcorr hls hStay
      have hfalse := hO.2.1
      rw [hFlag] at hfalse
      cases hfalse
  · have hr : p.currentIndent < (p.col : Int) := by
      by_cases hr : p.currentIndent < (p.col : Int)
      · exact hr
      · exact ((hleft (by omega)).elim hnMap hnSeq).elim
    obtain ⟨sp,hsp,hcol,hdir⟩ := hl
    have hn := closed_line_start_node path h0 (by rw [← hsp.col_eq]; exact hcol) hdir hdpS
    exact fresh_right_completed_refuted path h0 hp hnb hbare hFlag hr hn
  · exact fresh_white_compact_refuted path h0 hp pathT ht hd hOff hTin hPoss hfresh
      hm hdp hiv hnW hnB hnHash hOffLine hnMap hw

/-- The residue of a same-line content body is exactly the flow-open residue
after excluding block scalars and crossing. -/
lemma key_owed_open_residue {sp : SurfPos} {s p b : ScannerState} {c : Char}
    (hc1 : c ≠ '|') (hc2 : c ≠ '>') (hl : b.line = p.line)
    (h : KeyOwed sp s p b c) : KeyOpenResidue sp s p := by
  rcases h with h | h | ⟨_,h | ⟨_,hm | hR | hs⟩⟩
  · exact (hc1 h).elim
  · exact (hc2 h).elim
  · exact (h hl).elim
  · exact .inl ⟨.inl hm.1,hm.2⟩
  · exact .inr hR
  · exact .inl ⟨.inr hs.1,hs.2⟩

/-- Specialization to the first property of a key whose confirmed colon
may be after a later property, scalar or nested flow value. -/
lemma future_fresh_property_clear {input : String} {s p b t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some b)) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p b c) (hChar : c = '&' ∨ c = '!')
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hk : t.simpleKey.pos = p.simpleKey.pos) (hi : t.indents = p.indents)
    (hPoss : p.simpleKey.possible = true) (hline : p.line = t.line)
    (hDoc : t.docStartLine = p.docStartLine) (hIv : t.implicitValueLine = p.implicitValueLine)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    PropStepClear input b := by
  have h0p := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hbare := block_step_bare hs hp (content_actual_structural_none hs hp hc h0p)
  have hPeek : (adOf p).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hp
  have hlineB : b.line = p.line := by
    rcases hChar with rfl | rfl
    · have h := (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hPeek hc.2.2).1
      unfold adOf at h; split at h <;> exact h
    · have h := (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hPeek hc.2.2).1
      unfold adOf at h; split at h <;> exact h
  have hno := future_fresh_landing_not_owed path hs h0 hp pathT ht hd hk hi hPoss hline hDoc hIv hfresh
    hc.1 (notBoundary_of_col0 hc.not_boundary) hbare
    (by rcases hChar with rfl | rfl <;> decide)
    (by rcases hChar with rfl | rfl <;> decide)
    (by rcases hChar with rfl | rfl <;> decide)
    (by rcases hChar with rfl | rfl <;> unfold L4YAML.Proofs.LineOpenGuard.OffLine <;> decide)
  refine .first path hs h0 hp hc hChar (fun h => hno (key_owed_open_residue ?_ ?_ hlineB h))
  · rcases hChar with rfl | rfl <;> decide
  · rcases hChar with rfl | rfl <;> decide

end L4YAML.Tests.Guards.FutureKeyOrigin
