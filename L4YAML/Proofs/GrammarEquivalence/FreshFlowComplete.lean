module
public import L4YAML.Proofs.GrammarEquivalence.FlowMarkerGate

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
namespace L4YAML.Tests.Guards.FreshFlowComplete

/-- The live future colon of an arbitrarily nested collection is enough
to discharge ALL fresh-key flow-open residuals at its actual opening. -/
lemma fresh_flow_open_not_owed {input : String} {s p b t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some b))
    (h0 : s.flowLevel = 0) (h1 : 1 ≤ b.flowLevel)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hk : t.simpleKey = p.simpleKey) (hi : t.indents = p.indents)
    (hline : p.line = t.line) (hDoc : t.docStartLine = p.docStartLine)
    (hIv : t.implicitValueLine = p.implicitValueLine)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    ¬ KeyOpenResidue ⟨input.toList,0⟩ s p := by
  intro ho
  have hbr := (open_step_bracket hs h0 h1).2 p c hp
  have hdpS : s.directivesPresent = false := by
    cases h : s.directivesPresent with
    | false => rfl
    | true =>
      exact (open_no_residue (dirInv_of_prefix path).2 hs h0 h1 (.inl h)).elim
  have hdp : p.directivesPresent = false := by
    rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdpS
  have hnb := flow_open_not_boundary hs h0 h1 hp
  obtain ⟨hbare,_⟩ := open_step_parts hs h0 h1 hp
  obtain ⟨_,hposs,hKl⟩ := inherited_colon_same_line pathT ht hd
  have hPoss : p.simpleKey.possible = true := by rw [← hk]; exact hposs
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
  have hnW : ¬ (c = ' ' ∨ c = '\t') := by rcases hbr with rfl | rfl <;> decide
  have hnB : isLineBreakBool c = false := by rcases hbr with rfl | rfl <;> decide
  have hnHash : c ≠ '#' := by rcases hbr with rfl | rfl <;> decide
  have hOffLine : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c := by
    rcases hbr with rfl | rfl <;> unfold L4YAML.Proofs.LineOpenGuard.OffLine <;> decide
  have hcf := L4YAML.Proofs.ColFloor.preprocess_colfloor hp (bundle_of_prefix path).cf (bundle_of_prefix path).base
  have hleft := demanded_landing_map_or_seq pathT ht hd hi (congrArg SimpleKeyState.pos hk) hPoss hpLine hcf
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


end L4YAML.Tests.Guards.FreshFlowComplete
