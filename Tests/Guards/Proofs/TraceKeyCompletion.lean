import Tests.Guards.Proofs.TraceKeyGeometry

section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace L4YAML.Tests.Guards.FlowMarkerGate

lemma dispatchFlow_docStart {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    t.docStartLine = s.docStartLine := by
  rcases L4YAML.Proofs.StepFacts.flow_elim h with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,he⟩
  · unfold scanFlowSequenceStart; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowSequenceEnd; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowMappingStart; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowMappingEnd; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowEntry at he
    simp only [bind,Except.bind] at he
    repeat' split at he
    all_goals first | cases he | (simp at he; subst he)
    all_goals change (s.emit .flowEntry).advance.docStartLine = s.docStartLine
    all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine]

lemma scanValue_docStart {s t : ScannerState} (h : scanValue s = .ok t) :
    t.docStartLine = s.docStartLine := by
  have hClear := (scanValueClearKey_sameLine_reads s).2.2.2.2
  have hPrep : (scanValuePrepare (scanValueClearKey s)).docStartLine = (scanValueClearKey s).docStartLine := by
    unfold scanValuePrepare
    repeat' split
    all_goals first | rfl | (unfold pushMappingIndent; repeat' split; all_goals rfl)
  unfold scanValue at h
  simp only [bind,Except.bind] at h
  repeat' split at h
  all_goals first | cases h | (simp at h; subst h)
  all_goals change ((scanValuePrepare (scanValueClearKey s)).emit .value).advance.docStartLine = s.docStartLine
  all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine,hPrep,hClear]

lemma dispatchBlock_docStart_inFlow {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some t)) (hf : s.inFlow = true) :
    t.docStartLine = s.docStartLine := by
  rcases dispatchBlockIndicators_indicator_of_some h with rfl | rfl | rfl
  · have hh := dispatchBlock_dash_scanBlockEntry h
    unfold scanBlockEntry at hh
    simp only [hf,Bool.not_true,bind,Except.bind] at hh
    repeat' split at hh
    all_goals first | cases hh | (simp at hh; subst hh)
    all_goals try contradiction
    all_goals change (s.emit .blockEntry).advance.docStartLine = s.docStartLine
    all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · have hh := dispatchBlock_question_scanKey h
    unfold scanKey at hh
    simp only [hf,Bool.not_true,bind,Except.bind] at hh
    repeat' split at hh
    all_goals first | cases hh | (simp at hh; subst hh)
    all_goals try contradiction
    all_goals change (s.emit .key).advance.docStartLine = s.docStartLine
    all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · exact scanValue_docStart (dispatchBlock_colon_scanValue h)

lemma flow_step_docStart {s t : ScannerState} (h : scanNextToken s = .ok (some t))
    (h1 : 1 ≤ s.flowLevel) (ha : s.allowDirectives = false) :
    t.docStartLine = s.docStartLine := by
  obtain ⟨p,c,hp,_,hd⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h
  have hfl := preprocess_preserves_flowLevel _ _ _ hp
  have hf : p.inFlow = true := by unfold ScannerState.inFlow; simp [hfl]; omega
  have had : p.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp]; exact ha
  have hdoc := preprocess_preserves_docStartLine _ _ _ hp
  rcases hd with hd | ⟨a,ha,hd⟩
  · exact (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success p t c hf had hd).elim
  have hF : a.inFlow = true ∧ a.docStartLine = s.docStartLine := by
    rcases ha with rfl | rfl <;> exact ⟨hf,hdoc⟩
  rcases hd with hd | hd | hd
  · exact (dispatchFlow_docStart hd).trans hF.2
  · exact (dispatchBlock_docStart_inFlow hd hF.1).trans hF.2
  · exact (dispatchContent_docStartLine hd).trans hF.2

lemma open_step_docStart {s p t : ScannerState} {c : Char}
    (h : scanNextToken s = .ok (some t)) (h0 : s.flowLevel = 0) (h1 : 1 ≤ t.flowLevel)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    t.docStartLine = p.docStartLine := by
  obtain ⟨q,d,hq,_,hd⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = c := by simpa using hq.symm.trans hp
  have hfl := preprocess_preserves_flowLevel _ _ _ hp
  rcases hd with hd | ⟨a,ha,hd⟩
  · have := dispatchStructural_preserves_flowLevel _ _ _ hd; omega
  have hfa : a.flowLevel = 0 ∧ a.docStartLine = q.docStartLine := by
    rcases ha with rfl | rfl <;> exact ⟨hfl.trans h0,rfl⟩
  rcases hd with hd | hd | hd
  · exact (dispatchFlow_docStart hd).trans hfa.2
  · have := dispatchBlockIndicators_preserves_flowLevel _ _ _ hd; omega
  · have := dispatchContent_preserves_flowLevel _ _ _ hd; omega

lemma path_docStart {input : String} {s : ScannerState} {P : ScannerState → Prop}
    (h : KeyOpenPathOn P input s) {d : Option Nat}
    (hp : ∀ p, P p → p.docStartLine = d) :
    s.docStartLine = d := by
  induction h with
  | opened path h h0 h1 hpre _ hP =>
    exact (open_step_docStart h h0 h1 hpre).trans (hp _ hP)
  | step h hs h1 _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,had,_,_⟩ := h.base
    exact (flow_step_docStart hs h1 had).trans ih

end L4YAML.Tests.Guards.FlowMarkerGate
end

section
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

/-- When a close side is still owed, it did not open at a fresh key.
The proof transports the actual opening's marker and key through arbitrarily
nested flow steps, then invokes the fully discharged opening theorem. -/
lemma owed_close_not_fresh {input : String} {s t : ScannerState} {P : ScannerState → Prop}
    (C : CloseStep input s t) (path : KeyOpenPathOn P input s) (hd : InheritedColon t) :
    ∃ p, OpenProducer input P p ∧ t.simpleKey = p.simpleKey ∧
      p.simpleKey.pos.offset ≠ p.offset := by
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
  have hcopy := hP
  obtain ⟨_,x,y,d,hPath,hOpen,h0X,h1Y,hpreX,hResid,_⟩ := hP
  obtain ⟨_,hposs,hkl⟩ := inherited_colon_same_line (C.2.2.2.1.step C.1) C.2.2.1 hd
  have hpossP : q.simpleKey.possible = true := by rw [← hk]; exact hposs
  have hf := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpreX (bundle_of_prefix hPath).cf
    (bundle_of_prefix hPath).base).key hpossP
  unfold L4YAML.Proofs.ColFloor.Behind at hf
  have hln : q.simpleKey.pos.line = t.line := by rw [← hk]; exact hkl
  have hqline : q.line = t.line := by omega
  refine ⟨q,hcopy,hk,?_⟩
  intro hFresh
  exact fresh_flow_open_not_owed hPath hOpen h0X h1Y hpreX
    (C.2.2.2.1.step C.1) C.2.2.1 hd hk hi hqline hdoc hiv hFresh hResid

end L4YAML.Tests.Guards.FreshFlowComplete
end

section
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
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScalarWalkColFloor
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.InheritedPropertyGate

/-- The actual saved key of a nonfresh landing was already present at the
preceding scanner cursor, on its line, with the stack kept. -/
lemma inherited_prep_origin {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hPoss : p.simpleKey.possible = true) (hLine : p.simpleKey.pos.line = p.line)
    (hFresh : p.simpleKey.pos.offset ≠ p.offset)
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true)) :
    p.simpleKey = s.simpleKey ∧ p.line = s.line ∧
    p.indents = s.indents ∧ p.simpleKeyAllowed = false ∧ s.simpleKeyAllowed = false ∧
    p.currentIndent < (p.col : Int) ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line := by
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hk : p.simpleKey = s.simpleKey := by
    rcases preprocess_some_savedKey_shape hp with h | h
    · exact (hFresh (by rw [h.2]; rfl)).elim
    · exact h
  have hposS : s.simpleKey.possible = true := hk ▸ hPoss
  have hbehind := (bundle_of_prefix path).cf.key hposS
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hle := preprocess_line_ge hp
  have hkl : s.simpleKey.pos.line = p.line := by rw [← hk]; exact hLine
  have hl : p.line = s.line := by omega
  have hflag : p.simpleKeyAllowed = false := by
    cases ha : p.simpleKeyAllowed with
    | false => rfl
    | true =>
      have hf := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp (bundle_of_prefix path).lkt (bundle_of_prefix path).cf).2.2.2 hnf ha
      exact (hFresh (by rw [hf]; rfl)).elim
  have hflagS : s.simpleKeyAllowed = false := by
    cases hs : s.simpleKeyAllowed with
    | false => rfl
    | true =>
      have h := preprocess_simpleKeyAllowed_mono hs hp
      rw [hflag] at h; cases h
  have hr : p.currentIndent < (p.col : Int) := by
    by_cases hr : p.currentIndent < (p.col : Int)
    · exact hr
    · exact (hFresh (by rw [left_preprocess_fresh path h0 hp (by omega)]; rfl)).elim
  have hkeep := (preprocess_indents_or_underIndent (h_nb := hnb) hp).resolve_right (by omega)
  exact ⟨hk,hl,hkeep,hflag,hflagS,hr,hposS,by omega⟩

/-- The actual live-key follower, at a nonfresh landing, must be a property
on the current line or the colon itself. This is the global scanner key
invariant, not an assumption about a lexical token family. -/
lemma inherited_prep_property_or_colon {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hPoss : p.simpleKey.possible = true) (hLine : p.simpleKey.pos.line = p.line)
    (hFresh : p.simpleKey.pos.offset ≠ p.offset)
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true))
    (hWs : isWhiteSpaceBool c = false) (hBr : isLineBreakBool c = false)
    (hHash : c ≠ '#') (hPrint : isPrintableBool c = true) (hBom : c ≠ '\uFEFF') :
    lastTokenIsNodePropertyOnLine p.tokens p.line = true ∨ c = ':' := by
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have ⟨_,_,_,hflag,_,_,_,_⟩ := inherited_prep_origin path h0 hp hPoss hLine hFresh hnb
  have hlkt := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp (bundle_of_prefix path).lkt
    (bundle_of_prefix path).cf).1 hPoss hLine
  rcases hlkt with hf | ⟨_,hfollow⟩
  · exact (hFresh (by rw [hf]; rfl)).elim
  have hPeek := preprocess_some_peek hp
  have hskip := skipWhitespace_eq_of_not_ws hPeek hWs
  rcases hfollow hnf with hProp | ⟨_,_,_,_,hAllowed⟩ | hnone | ⟨d,hd,hwhy⟩
  · exact .inl hProp
  · rw [hflag] at hAllowed; cases hAllowed
  · rw [hskip,hPeek] at hnone; cases hnone
  · rw [hskip,hPeek] at hd
    obtain rfl := Option.some.inj hd
    rcases hwhy with h | h | h | h | h
    · exact .inr h
    · exact (hHash h).elim
    · rw [hBr] at h; cases h
    · rw [hPrint] at h; cases h
    · exact (hBom h).elim

/-- The bounded property reading survives a kept preprocessing. -/
lemma propLast_of_kept_property {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : p.directivesPresent = false)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hkeep : p.indents = s.indents)
    (hProp : lastTokenIsNodePropertyOnLine p.tokens p.line = true) : PropLast s := by
  have hsDir : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  have hr := lastReal_of_prefix path hsDir
  have he : lastRealToken? p.tokens = lastRealToken? s.tokens := by
    rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
    · rw [he]
    · rw [he,lastRealToken_push_two_ph_of_real ha ha hr]
  unfold lastTokenIsNodePropertyOnLine at hProp
  rw [he,lastRealToken_of_real hr] at hProp
  have hsize : 0 < s.tokens.size := hr.1
  have hb : s.tokens.back? = some s.tokens[s.tokens.size-1]! := by
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega),getElem!_pos _ _ (by omega)]
  simp only [Bool.and_eq_true] at hProp
  exact ⟨_,hb,hProp.1⟩

end L4YAML.Tests.Guards.InheritedPropertyGate
end

section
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
end

section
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
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.InheritedPropertyGate L4YAML.Tests.Guards.InheritedRunComplete
open L4YAML.Tests.Guards.FutureKeyOrigin L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.ContentFrontierClosure L4YAML.Tests.Guards.IndicatorKindClosure
open L4YAML.Tests.Guards.FinishedParkGate
namespace L4YAML.Tests.Guards.KeyContentComplete

lemma content_char_valid {a b : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent a c = .ok b) :
    isWhiteSpaceBool c = false ∧ isLineBreakBool c = false ∧
      c ≠ '#' ∧ isPrintableBool c = true ∧ c ≠ '\uFEFF' := by
  by_cases hc : c = '&' ∨ c = '*' ∨ c = '!' ∨ c = '|' ∨ c = '>' ∨ c = '"' ∨ c = '\''
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hstart : canStartPlainScalarBool c (a.peekAt? 1) a.inFlow = true := by
    have ha : c ≠ '&' := fun h => hc (.inl h)
    have hb : c ≠ '*' := fun h => hc (.inr (.inl h))
    have ht : c ≠ '!' := fun h => hc (.inr (.inr (.inl h)))
    have hp : c ≠ '|' := fun h => hc (.inr (.inr (.inr (.inl h))))
    have hg : c ≠ '>' := fun h => hc (.inr (.inr (.inr (.inr (.inl h)))))
    have hd : c ≠ '"' := fun h => hc (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    have hs : c ≠ '\'' := fun h => hc (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    unfold scanNextToken_dispatchContent at h
    simp only [beq_eq_false_iff_ne.mpr ha,beq_eq_false_iff_ne.mpr hb,beq_eq_false_iff_ne.mpr ht,
      beq_eq_false_iff_ne.mpr hp,beq_eq_false_iff_ne.mpr hg,beq_eq_false_iff_ne.mpr hd,
      beq_eq_false_iff_ne.mpr hs,Bool.false_eq_true,Bool.or_self,ite_false] at h
    split at h
    · assumption
    · cases h
  by_cases hc : c = '-' ∨ c = '?' ∨ c = ':'
  · rcases hc with rfl | rfl | rfl <;> decide
  unfold canStartPlainScalarBool at hstart
  rw [ite_eq_right hc] at hstart
  simp only [Bool.and_eq_true,Bool.not_eq_true', bne_iff_ne] at hstart
  have hHash : c ≠ '#' := by
    intro he; subst c; exact Bool.noConfusion hstart.1.1.1.1
  exact ⟨hstart.1.1.1.2,hstart.1.1.2,hHash,hstart.1.2,hstart.2⟩

/-- A live same-line key with its fresh-save flag down has an actual body or
property. Structural and block-indicator producers cannot build this park. -/
lemma live_base_tail {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hdp : s.directivesPresent = false)
    (hPoss : s.simpleKey.possible = true) (hFlag : s.simpleKeyAllowed = false) :
    NodeLast s ∨ PropLast s := by
  cases path with
  | seed =>
    have h_key : (scanSeed input).simpleKey.possible = false := by
      unfold scanSeed
      split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals rfl
      · rfl
    rw [h_key] at hPoss; cases hPoss
  | @step prev s path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hDir⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hDir] at hdp
      cases hdp
    · rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
      · rw [scanDocumentStart_clears_simpleKey] at hPoss; cases hPoss
      · rw [scanDocumentEnd_clears_simpleKey _ _ he] at hPoss; cases hPoss
    · rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact .inl (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0)
    · rcases dispatchBlockIndicators_indicator_of_some hi.2 with rfl | rfl | rfl
      · rw [L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed
            (dispatchBlock_dash_scanBlockEntry hi.2)] at hFlag
        cases hFlag
      · rw [scanKey_clears_simpleKey _ _ (dispatchBlock_question_scanKey hi.2)] at hPoss
        cases hPoss
      · rw [scanValue_clears_simpleKey _ _ (dispatchBlock_colon_scanValue hi.2)] at hPoss
        cases hPoss
    · by_cases hpr : c = '&' ∨ c = '!'
      · exact .inr (propLast_of_prop hc.2.2 hpr)
      · exact .inl (nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h)))

lemma content_colon_adjacency {s p t : ScannerState}
    (hs : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : ContentStep p t ':') (h0 : t.flowLevel = 0) (hs0 : s.flowLevel = 0) :
    scanNextToken_checkAdjacentValue (adOf p) ':' = .ok () := by
  obtain ⟨q,d,hq,hk⟩ := step_kind hs
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = ':' := by simpa using hq.symm.trans hp
  rcases hk with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨hg,hb,_⟩
  · cases h
  · have hn := nodeLast_of_content hc.2.2 (by decide) (by decide)
    rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
    · exact (not_nodeLast_docStart q hn).elim
    · exfalso
      obtain ⟨ends,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q t he
      obtain ⟨z,hz,hv⟩ := hn
      have htoks : t.tokens = (q.tokens.toList ++ ends).toArray.push de := by
        apply Array.ext'
        simpa using htk
      rw [htoks,Array.back?_push] at hz
      obtain rfl := Option.some.inj hz
      rw [hde] at hv
      rcases hv with h | h | h <;> cases h
  · have hh := flow_dispatch_open hf (by rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hq]; exact hs0)
    omega
  · have hn := nodeLast_of_content hc.2.2 (by decide) (by decide)
    exact (TPendingNode.not_nodeLast_dispatchBlock hi.2 hn).elim
  · exact (content_step_parts hs hq hg hb).2

lemma inherited_content_property_on_line {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (ht0 : t.flowLevel = 0)
    (hPoss : p.simpleKey.possible = true) (hLine : p.simpleKey.pos.line = p.line)
    (hFresh : p.simpleKey.pos.offset ≠ p.offset) :
    lastTokenIsNodePropertyOnLine p.tokens p.line = true := by
  have hnb := notBoundary_of_col0 hc.not_boundary
  obtain ⟨hws,hbr,hhash,hprint,hbom⟩ := content_char_valid hc.2.2
  rcases inherited_prep_property_or_colon B.2.2.1 B.2.1 hp hPoss hLine hFresh hnb hws hbr hhash hprint hbom with h | rfl
  · exact h
  obtain ⟨_,hline,hstk,hflag,hflagS,_,hPossS,_⟩ := inherited_prep_origin B.2.2.1 B.2.1 hp hPoss hLine hFresh hnb
  have hsDir : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  have hr := lastReal_of_prefix B.2.2.1 hsDir
  have he : lastRealToken? p.tokens = lastRealToken? s.tokens := by
    rcases preprocess_tokens_of_indents_eq hp hstk with he | ⟨a,ha,he⟩
    · rw [he]
    · rw [he,lastRealToken_push_two_ph_of_real ha ha hr]
  rcases live_base_tail B.2.2.1 B.2.1 hsDir hPossS hflagS with ⟨a,ha,hbody⟩ | hProp
  · have hReal : lastRealToken? s.tokens = some a := by
      rw [lastRealToken_of_real hr]
      have hsize : 0 < s.tokens.size := hr.1
      have hback : s.tokens.back? = some s.tokens[s.tokens.size-1]! := by
        rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega),getElem!_pos _ _ (by omega)]
      rw [ha] at hback; exact hback.symm
    have hfull : a.val.completesFlowValue = true := by
      rcases hbody with h | h | h
      · cases hv : a.val <;> simp [hv,YamlToken.isNodeBody,YamlToken.completesFlowValue] at h ⊢
      · rw [h]; rfl
      · rw [h]; rfl
    have hAd := content_colon_adjacency B.1 hp hc ht0 B.2.1
    have hv : lastRealTokenVal? p.tokens = some a.val := by
      rw [lastRealTokenVal?_eq_map,he,hReal]; rfl
    have hnf : p.inFlow = false := by
      unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,B.2.1]; rfl
    unfold scanNextToken_checkAdjacentValue at hAd
    unfold adOf at hAd
    split at hAd <;> simp [hflag,hv,hfull,ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,B.2.1] at hAd
  · have hP := property_last_on_line B.2.2.1 B.2.1 hsDir hProp
    unfold lastTokenIsNodePropertyOnLine at hP ⊢
    rw [he,hline]; exact hP

/-- Every direct content key demand claimed owed by the original fold is
impossible on the corrected key-property representation. -/
lemma owed_content_refuted {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (ht0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c)
    (hpo : PropLast s → PropOwed s p t c)
    (hr : c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) : False := by
  obtain ⟨hpipe,hgt,hLine,hKeyLine,hPoss,_,_⟩ :=
    content_demand_same_line B.2.2.1 B.1 hp hc ht0 hd
  by_cases hf : p.simpleKey.pos.offset = p.offset
  · exact fresh_content_demand_not_owed B hp hc ht0 hd hf ho
  have hnb := notBoundary_of_col0 hc.not_boundary
  have hProp := inherited_content_property_on_line B hp hc ht0 hPoss hKeyLine hf
  obtain ⟨hK,hL,hSt,_,_,_,hP0,_⟩ := inherited_prep_origin B.2.2.1 B.2.1 hp hPoss hKeyLine hf hnb
  have hpl := propLast_of_kept_property B.2.2.1 hc.1 hp hSt hProp
  obtain ⟨hTok,_,hC,hNext⟩ := inherited_property_landing B.2.2.1 B.2.1 hp hc.1 hPoss hKeyLine hf hnb hProp
  by_cases hChar : c = '&' ∨ c = '!'
  · have hKey : t.simpleKey = p.simpleKey := by
      have h : t.simpleKey = (adOf p).simpleKey := by
        rcases hChar with rfl | rfl
        · exact (dispatchContent_anchor_simpleKey hc.2.2).1
        · exact (dispatchContent_tag_simpleKey hc.2.2).1
      rw [h]; unfold adOf; split <;> rfl
    have hi : t.indents = p.indents := by
      rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc.2.2]
      split <;> rfl
    have hDoc : t.docStartLine = p.docStartLine := by
      rw [dispatchContent_docStartLine hc.2.2]; split <;> rfl
    have hIv : t.implicitValueLine = p.implicitValueLine := by
      rw [dispatchContent_implicitValueLine hc.2.2]; split <;> rfl
    have hDirS : s.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact hc.1
    have hClear := future_property_clear B.2.2.1 B.2.1 hDirS hpl (B.2.2.1.step B.1) ht0 hd
      (by rw [hKey,hK]) (hi.trans hSt) hP0 (hL.symm.trans hLine)
      (hDoc.trans (preprocess_preserves_docStartLine _ _ _ hp))
      (hIv.trans (preprocess_preserves_implicitValueLine _ _ _ hp))
    exact inherited_property_more_not_owed B.2.2.1 B.2.1 hp hc hChar hPoss hKeyLine hf (hr hChar hClear)
  · have hAlias : c ≠ '*' := by
      intro h; subst c
      have hg := lastTokenIsNodeProperty_false_of_dispatch hc.2.2
      unfold lastTokenIsNodeProperty at hg
      have hpOn : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
        unfold adOf; split <;> exact hProp
      rw [hpOn,Bool.or_true] at hg; cases hg
    have hOff : p.offset ≠ s.offset := by
      intro h
      obtain ⟨sp,hcorr⟩ := corr_of_prefix B.2.2.1
      obtain ⟨spP,hcorrP⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcorr _ _ hp
      have hCon := L4YAML.Proofs.StreamAccum.peek_congr h.symm
        (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).symm (by
          rw [hcorr.end_eq,hcorrP.end_eq,L4YAML.Proofs.TabIndentBridge.preprocess_input hp])
      have hpAt : (adOf p).peekAt? 1 = p.peekAt? 1 := by unfold adOf; split <;> rfl
      exact hNext.not_dispatch (hCon.1.trans (preprocess_some_peek hp))
        (hpAt.trans (hCon.2 1).symm) (by rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]) hc.2.2
    rcases hpo hpl with h | h | h | h | h | h | h | h | h
    · exact hChar (.inl h)
    · exact hAlias h
    · exact hChar (.inr h)
    · exact hpipe h
    · exact hgt h
    · exact h hLine.symm
    · omega
    · exact hC h
    · exact hOff h

/-- Universal closure of the last key-demand predicate, using the actual
three origins and the genuine confirmed colon. -/
lemma remaining_key_demand_all (input : String) : RemainingKeyDemand input := by
  intro t h hd
  have ht0 := h.reached.2
  cases h with
  | key B hz hp hc ha hko hpo hr =>
      exact (owed_content_refuted B hp hc hz hd hko hpo hr).elim
  | ahead B hz hv hs hr hp hc ht ha hl ho =>
      exact propAheadFree_iff_demand.mp
        (L4YAML.Proofs.Serialization.TraceOf.ContentTransports.sideAheadRest input _ _ B hz hv hs hr)
        _ _ _ hp hc ht ha hl ho hd
  | close C path => exact (L4YAML.Tests.Guards.KeyCloseComplete.owed_close_refuted C path hd).elim

open L4YAML.Proofs.Serialization.TraceOf in
/-- Build the trace witnesses from the actual origins. No parse or membership hypothesis is needed. -/
lemma trace_witnesses (input : String) : ∃ B BF, ScanTraceGap B BF input :=
  L4YAML.Tests.Guards.PropertyOriginFold.scanTraceGap_of_origin_residual
    (ContentTransports.sideContentRest input)
    (L4YAML.Tests.Guards.PropertyDoubleOrigin.indicator_frontier_origin_closed input)
    (remaining_key_demand_all input)

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
lemma key_and_close (input : String) : SideKey input ∧ SideCloseKeyRest input := by
  obtain ⟨key, _, close⟩ := (remaining_key_demand_iff input).mp (remaining_key_demand_all input)
  exact ⟨key, close⟩
end L4YAML.Tests.Guards.KeyContentComplete
end
