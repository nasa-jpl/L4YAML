module
public import L4YAML.Proofs.GrammarEquivalence.KeyWhiteGate

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.KeyDemandFrontier L4YAML.Tests.Guards.KeySeqGate
open L4YAML.Tests.Guards.KeyWhiteGate
namespace L4YAML.Tests.Guards.FreshWhiteComplete
private lemma fresh_of_possible_offset {sc p : ScannerState} {c : Char}
    (B : KeysBehindCursor sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hposs : p.simpleKey.possible = true)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    p.simpleKeyAllowed = true := by
  cases hfalse : p.simpleKeyAllowed with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
    have ha : u.simpleKeyAllowed = false := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at hfalse
      exact hfalse
    have hkey : p.simpleKey = sc.simpleKey := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        (saveSimpleKey_stale ha).1]
      rcases hu with rfl | rfl
      · exact skipToContent_preserves_simpleKey _ _ hw
      · show (unwindIndents w w.col).simpleKey = sc.simpleKey
        rw [unwindIndents_preserves_simpleKey]
        exact skipToContent_preserves_simpleKey _ _ hw
    have hlt := B.1 (by rwa [← hkey] : sc.simpleKey.possible = true)
    have hle := preprocess_offset_ge sc p c hp
    rw [← hkey] at hlt
    omega


private lemma whites_preserve_lineBreaks {a z : SurfPos} (h : GStar SSWhite a z) :
    ∀ pre : List Char, ∃ w, a.chars = w ++ z.chars ∧ lineBreaks (pre ++ w) = lineBreaks pre := by
  induction h with
  | nil a => intro pre; exact ⟨[], rfl, by simp⟩
  | cons a b z hw hs ih =>
    cases hw with
    | space rest col =>
      intro pre
      obtain ⟨w, he, hl⟩ := ih (pre ++ [' '])
      refine ⟨' ' :: w, by simpa using he, ?_⟩
      have h := lineBreaks_snoc pre ' '
      rw [show pre ++ ' ' :: w = (pre ++ [' ']) ++ w by simp, hl, h]
      simp
    | tab rest col =>
      intro pre
      obtain ⟨w, he, hl⟩ := ih (pre ++ ['\t'])
      refine ⟨'\t' :: w, by simpa using he, ?_⟩
      have h := lineBreaks_snoc pre '\t'
      rw [show pre ++ '\t' :: w = (pre ++ ['\t']) ++ w by simp, hl, h]
      simp


private lemma white_line_eq {sc p : ScannerState} {a z : SurfPos}
    (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hi : p.input = sc.input) (hw : GStar SSWhite a z) : p.line = sc.line := by
  obtain ⟨pre, hp, -⟩ := ha.input_prefix
  obtain ⟨w, he, hl⟩ := whites_preserve_lineBreaks hw pre
  have h1 := (ha.line_col pre hp).2.2.2.1
  have hp' : p.input.toList = (pre ++ w) ++ z.chars := by rw [hi, hp, he, List.append_assoc]
  have h2 := (hz.line_col (pre ++ w) hp').2.2.2.1
  omega


private lemma preprocess_allowed_of_line_eq {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line) :
    p.simpleKeyAllowed = sc.simpleKeyAllowed := by
  obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line = w.line := by
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hlw : w.line = sc.line := by
    rw [← hlu, ← hl, hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have haw : w.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at hw
    exact skipToContentLoop_allowed_of_line_eq _ hw hlw
  rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed]
  rcases hu with rfl | rfl
  · exact haw
  · show (unwindIndents w w.col).simpleKeyAllowed = sc.simpleKeyAllowed
    rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed, haw]


private lemma content_flag_implies_blockScalar {sc s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent sc c = .ok s') (ha : s'.simpleKeyAllowed = true) :
    c = '|' ∨ c = '>' := by
  by_cases hbs : c = '|' ∨ c = '>'
  · exact hbs
  exfalso
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i t ht
        have he := Except.ok.inj h
        subst s'
        exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ht).symm.trans ha)
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i t ht
            split at h
            · cases h
            · have he := Except.ok.inj h
              subst s'
              exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ht).symm.trans ha)
    · split at h
      · split at h
        · cases h
        · exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanTag_simpleKeyAllowed_false h).symm.trans ha)
      · split at h
        · rename_i hc
          exact hbs (by simpa using hc)
        · split at h
          · split at h
            · cases h
            · rename_i t ht
              split at h <;> (have he := Except.ok.inj h; subst s')
              all_goals exact Bool.noConfusion ((scanDoubleQuoted_simpleKeyAllowed_false ht).symm.trans ha)
          · split at h
            · split at h
              · cases h
              · rename_i t ht
                split at h <;> (have he := Except.ok.inj h; subst s')
                all_goals exact Bool.noConfusion ((scanSingleQuoted_simpleKeyAllowed_false ht).symm.trans ha)
            · split at h
              · exact Bool.noConfusion ((scanPlainScalar_simpleKeyAllowed_false h).symm.trans ha)
              · cases h


private lemma fresh_white_predecessor {input : String} {sc p : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hflag : p.simpleKeyAllowed = true)
    (hndsl : sc.docStartLine ≠ some sc.line) (hdp : sc.directivesPresent = false)
    (hnw : ¬ (ch = ' ' ∨ ch = '\t')) (hnb : isLineBreakBool ch = false)
    (hnhash : ch ≠ '#') (hoff : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ch)
    {a z : SurfPos} (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hw : GStar SSWhite a z) (hnz : a.col ≠ 0) :
    ∃ t, sc.tokens.back? = some t ∧ L4YAML.Proofs.StepFacts.blockInd t.val = true ∧
      L4YAML.Proofs.StepFacts.indicator t.val = some 1 ∧ sc.allowDirectives = false := by
  have hl := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
  have hflagSc := (preprocess_allowed_of_line_eq hp hl).symm.trans hflag
  have hscnz : sc.col ≠ 0 := by rw [← ha.col_eq]; exact hnz
  cases path with
  | seed =>
    unfold scanSeed at hscnz
    split at hscnz
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at hscnz
      repeat' split at hscnz
      all_goals simp at hscnz
    · simp [ScannerState.emit, ScannerState.mk'] at hscnz
  | step path hstep =>
    obtain ⟨q, c, hq, hk⟩ := step_kind hstep
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi0⟩ | ⟨-, -, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
      · exact (hndsl (scanDocumentStart_docStartLine _)).elim
      · exact (L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites
          ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix ha.end_eq hm).to_surface ha)
          hw (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp))
          hnw hnb hnhash).elim
    · rcases L4YAML.Proofs.StepFacts.flow_elim hf with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, he⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have hfl := scanFlowEntry_preserves_flowLevel _ _ he
        have hfa := flow_dispatch_open hf (by omega : (adOf q).flowLevel = 0)
        omega
    · have hAd := (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives hi0.2).trans
        (allowDirectives_update_false q)
      rcases dispatchBlockIndicators_indicator_of_some hi0.2 with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl,hAd⟩
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .key := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl,hAd⟩
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .value := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl,hAd⟩
    · have hbs := content_flag_implies_blockScalar hc.2.2 hflagSc
      rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs ha.end_eq hc.2.2 with h | h
      · exact (hscnz h).elim
      · have hx := (h.to_surface ha).across_whites hw
          (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp)) hnw
        exact (hoff hx).elim



/-- At a fresh demanded key, a white-run residue must be the actual
same-line white span off column zero. The second branch is excluded by
the native saved-key tab check, not an assumption about whitespace. -/
lemma fresh_white_span {input : String} {s p t : ScannerState}
    (path : ScanPrefix input t) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hw : KeyWhiteRun s p) (hin : p.input = s.input) (htin : t.input = p.input)
    (hoff : t.simpleKey.pos.offset = p.offset) :
    ∃ a z, ScannerSurfCorr s a ∧ ScannerSurfCorr p z ∧ GStar SSWhite a z ∧ a.col ≠ 0 := by
  have hgeo := demanded_white_run_fresh path h0 hd hw hin htin hoff
  obtain ⟨a,z,l,ha,hz,hwhite,⟨rfl,hc⟩ | ⟨h0,⟨v,hv⟩,_⟩⟩ := hw
  · exact ⟨_,_,ha,hz,hwhite,hc⟩
  · have hle := LineStartLanding.offset_le ⟨a,z,l,ha,hz,h0,⟨v,hv⟩,hwhite⟩ hin
    omega

/-- A generic scanner gate, shared by both kinds of fresh key producer, for
a white-run landing at an existing mapping/sequence column. -/
lemma fresh_white_at_column_refuted {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hoff : t.simpleKey.pos.offset = p.offset) (htin : t.input = p.input)
    (hPoss : p.simpleKey.possible = true) (hpFresh : p.simpleKey.pos.offset = p.offset)
    (hmarker : p.markerOnLine = false) (hdp : p.directivesPresent = false)
    (hnw : ¬ (c = ' ' ∨ c = '\t')) (hnb : isLineBreakBool c = false)
    (hnhash : c ≠ '#') (hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c)
    (hle : (p.col : Int) ≤ p.currentIndent) : ¬ KeyWhiteRun s p := by
  intro hw
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  obtain ⟨a,z,ha,hz,hws,hnz⟩ := fresh_white_span pathT ht hd hw hin htin hoff
  have b := bundle_of_prefix path
  have hpFlag := fresh_of_possible_offset b.kbc hp hPoss hpFresh
  have hl := white_line_eq ha hz hin hws
  have hdpS : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  have hdoc : s.docStartLine ≠ some s.line := by
    unfold ScannerState.markerOnLine at hmarker
    rw [preprocess_preserves_docStartLine _ _ _ hp,hl] at hmarker
    simpa using hmarker
  obtain ⟨tok,htok,hbi,hwd,_⟩ :=
    fresh_white_predecessor path hs hp hpFlag hdoc hdpS hnw hnb hnhash hoffline ha hz hws hnz
  have h1 := L4YAML.Proofs.StepFacts.atIndent_of_prefix path hs tok (by rw [htok]; simp) hbi
  have h2 := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 tok (by rw [htok]; simp) 1 (by rw [hwd]; simp)
  have hcol : s.col ≤ p.col := by rw [← ha.col_eq, ← hz.col_eq]; exact gstar_white_col_le hws
  have hind := preprocess_currentIndent_le hp b.mono b.base
  omega


/-- The actual key position survives all non-block-scalar content arms,
including tag, anchor and alias. -/
lemma content_demand_saved_pos {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (ht : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t) :
    t.simpleKey.pos = p.simpleKey.pos := by
  obtain ⟨hpipe,hgt,_,_,_,_,_⟩ := content_demand_same_line path ht hp hc h0 hd
  have hdisp : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  by_cases hAmp : c = '&'
  · subst c
    have hK := (dispatchContent_anchor_simpleKey hdisp).1
    unfold adOf at hK
    split at hK <;> exact congrArg SimpleKeyState.pos hK
  by_cases hBang : c = '!'
  · subst c
    have hK := (dispatchContent_tag_simpleKey hdisp).1
    unfold adOf at hK
    split at hK <;> exact congrArg SimpleKeyState.pos hK
  have hK := (dispatchContent_value_key_facts hdisp hAmp hBang hpipe hgt).1
  unfold adOf at hK
  split at hK <;> exact hK.2.2

/-- All content key demands at an existing indentation column have no
white-run residue; the original map or sequence overlay side is refuted. -/
lemma content_key_at_column_no_white {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hle : (p.col : Int) ≤ p.currentIndent) : ¬ KeyWhiteRun s p := by
  obtain ⟨_,_,_,_,hPoss,_,hmarker⟩ := content_demand_same_line B.2.2.1 B.1 hp hc h0 hd
  have hfresh := left_preprocess_fresh B.2.2.1 B.2.1 hp hle
  have hk := content_demand_saved_pos B.2.2.1 B.1 hp hc h0 hd
  have hoff : t.simpleKey.pos.offset = p.offset := by rw [hk,hfresh]; rfl
  have hOffP : p.simpleKey.pos.offset = p.offset := by rw [hfresh]; rfl
  obtain ⟨sp,hcS⟩ := corr_of_prefix B.2.2.1
  have htin : t.input = p.input := by rw [scanNextToken_input hcS B.1,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
  have ⟨hnw,hstop⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
  have hnb : isLineBreakBool c = false := by
    cases hb : isLineBreakBool c with
    | false => rfl
    | true =>
      have h := hstop (.inl (.inl (.inl hb)))
      subst c
      have hf : isLineBreakBool ':' = false := by decide
      rw [hf] at hb
      cases hb
  have hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c := by
    intro h
    have hcolon := hstop (.inr h)
    subst c
    exact (by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ':') h
  exact fresh_white_at_column_refuted B.2.2.1 B.2.1 hp (B.2.2.1.step B.1) h0 hd
    hoff htin hPoss hOffP hmarker hc.1 hnw hnb (content_ne_comment hc.2.2) hoffline hle

/-- The actual SideKey demand is now exclusively right of the top level.
The map/sequence-overlay stay routes, left off-level routes, block scalars
and multi-line key body routes are all absent. -/
lemma content_key_owed_right_only {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c) :
    p.currentIndent < (p.col : Int) ∧
    (OpenFinished ⟨input.toList,0⟩ s ∨
     (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) ∨
     (KeyWhiteRun s p ∧ CompactGuard s p)) := by
  have hr := content_demand_route_reduced B.2.2.1 B.1 hp hc h0 hd ho
  have b := bundle_of_prefix B.2.2.1
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp b.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp b.mono
  have he : ∀ l ks, levelsOf p = l :: ks → (l.width : Int) = p.currentIndent :=
    fun _ _ => levelsOf_head_width hb hm
  have hNo : ∀ {ks}, levelsOf p = FrameLevel.map p.col :: ks → KeyWhiteRun s p → False := by
    intro ks hk hw
    have hci := he _ _ hk
    exact (content_key_at_column_no_white B hp hc h0 hd (by simpa using Int.le_of_eq hci)) hw
  rcases hr with ⟨⟨ks,hk⟩, hw⟩ | ⟨⟨ks,hk⟩,hw⟩ | ⟨hn,hs,ho⟩
  · exact (hNo hk hw).elim
  · have hci := he _ _ hk
    exact ((content_key_at_column_no_white B hp hc h0 hd (by simpa using Int.le_of_eq hci)) hw).elim
  · refine ⟨?_,ho⟩
    by_cases hr : p.currentIndent < (p.col : Int)
    · exact hr
    · exact ((content_demand_left_map_or_seq B.2.2.1 B.1 hp hc h0 hd (by omega)).elim hn hs).elim


private lemma equal_prefix_of_bytes {a b u v : List Char}
    (h : a ++ u = b ++ v) (hb : listByteSize a = listByteSize b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs =>
      have hp := listByteSize_pos_of_ne_nil (l := x :: xs) (by simp)
      change 0 = listByteSize (x :: xs) at hb; omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have hp := listByteSize_pos_of_ne_nil (l := x :: xs) (by simp)
      change listByteSize (x :: xs) = 0 at hb; omega
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      simp only [listByteSize] at hb
      exact congrArg (List.cons x) (ih h (by omega))

private lemma whites_chars {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ ws : List Char, a.chars = ws ++ b.chars ∧ ∀ x ∈ ws, x = ' ' ∨ x = '\t' := by
  induction h with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a b z hw _ ih =>
    obtain ⟨ws,hws,hwc⟩ := ih
    cases hw with
    | space cs k =>
      refine ⟨' ' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inl rfl
      · exact hwc x hm
    | tab cs k =>
      refine ⟨'\t' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inr rfl
      · exact hwc x hm

/-- The exact byte-bounded RunTab between two cursors of a white span
is the very whitespace run walked backwards by the scanner. -/
lemma white_run_tab_reports {s p : ScannerState} {a z : SurfPos}
    (ha : ScannerSurfCorr s a) (hz : ScannerSurfCorr p z)
    (hws : GStar SSWhite a z) (hin : p.input = s.input)
    (hr : RunTab s p) : p.hasTabInPrecedingWhitespace = true := by
  obtain ⟨pre,hpre,hb⟩ := ha.input_prefix
  obtain ⟨post,hpost,hbp⟩ := hz.input_prefix
  obtain ⟨ws,hws',hwall⟩ := whites_chars hws
  have he : post = pre ++ ws := by
    apply List.append_cancel_right (bs := z.chars)
    rw [← hpost,hin,hpre,hws',List.append_assoc]
  obtain ⟨u,v,w,hsplit,hbu,hbv,htab⟩ := hr
  have hu : u = pre := equal_prefix_of_bytes
    (by rw [← List.append_assoc,← hsplit,hpre])
    (hbu.trans hb.symm)
  have hfull : u ++ v = post := equal_prefix_of_bytes
    (by rw [← hsplit,← hin,hpost])
    (hbv.trans hbp.symm)
  have hv : v = ws := by
    rw [hu,he] at hfull
    exact List.append_cancel_left hfull
  subst hu hv
  have hlen := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le v
  have hn : v.length ≤ p.offset := by
    rw [he,listByteSize_append] at hbp; omega
  unfold ScannerState.hasTabInPrecedingWhitespace
  rw [← hbv]
  exact L4YAML.Proofs.TabIndentBridge.hasTabLoop_of_run p.input _ _ _ _
    (by rw [hin]; exact hsplit) hwall htab (by rw [hbv]; exact hn)

/-- A compact white-run residue cannot be the origin of a demanded fresh
key, at any column. The live colon rules out implicit values and document
markers, so the predecessor must be an explicit-entry indicator; its compact
guard would require a line break or a tab, both now refuted. -/
lemma fresh_white_compact_refuted {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hoff : t.simpleKey.pos.offset = p.offset) (htin : t.input = p.input)
    (hPoss : p.simpleKey.possible = true) (hpFresh : p.simpleKey.pos.offset = p.offset)
    (hmarker : p.markerOnLine = false) (hdp : p.directivesPresent = false)
    (hiv : p.implicitValueLine ≠ some p.line)
    (hnw : ¬ (c = ' ' ∨ c = '\t')) (hnb : isLineBreakBool c = false)
    (hnhash : c ≠ '#') (hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c)
    (hmap : ¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) :
    ¬ (KeyWhiteRun s p ∧ CompactGuard s p) := by
  rintro ⟨hw,hguard⟩
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  obtain ⟨a,z,ha,hz,hws,hnz⟩ := fresh_white_span pathT ht hd hw hin htin hoff
  have hl := white_line_eq ha hz hin hws
  have hdpS : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  have hdoc : s.docStartLine ≠ some s.line := by
    unfold ScannerState.markerOnLine at hmarker
    rw [preprocess_preserves_docStartLine _ _ _ hp,hl] at hmarker
    simpa using hmarker
  have hivS : s.implicitValueLine ≠ some s.line := by
    rw [preprocess_preserves_implicitValueLine _ _ _ hp,hl] at hiv
    exact hiv
  have hFlag := fresh_of_possible_offset (bundle_of_prefix path).kbc hp hPoss hpFresh
  obtain ⟨tok,htok,hbi,_,had⟩ :=
    fresh_white_predecessor path hs hp hFlag hdoc hdpS hnw hnb hnhash hoffline ha hz hws hnz
  have hentry : EntryLast s := by
    refine ⟨tok,htok,?_⟩
    cases hv : tok.val <;> simp [L4YAML.Proofs.StepFacts.blockInd,hv] at hbi
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl,hivS⟩)
  rcases hguard had hentry hmap with hcross | htab
  · omega
  · have h := white_run_tab_reports ha hz hws hin htab
    have hn := inherited_colon_no_key_tab pathT ht hd
    rw [htin,hoff] at hn
    unfold ScannerState.hasTabInPrecedingWhitespace at h
    rw [h] at hn
    cases hn



/-- With a fresh saved key, the direct-content owed class is now exactly
confined to finished parks and closed line starts; no whitespace residue
survives, at any indentation column. -/
lemma fresh_content_owed_only_park {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    OpenFinished ⟨input.toList,0⟩ s ∨
      (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) := by
  obtain ⟨hr,hfin | hline | hw⟩ := content_key_owed_right_only B hp hc h0 hd ho
  · exact .inl hfin
  · exact .inr hline
  have hb := bundle_of_prefix B.2.2.1
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hp hb.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp hb.mono
  have hmap : ¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks := by
    rintro ⟨ks,hk⟩
    have h := levelsOf_head_width hbase hm hk
    change (p.col : Int) = p.currentIndent at h
    omega
  obtain ⟨_,_,_,_,hPoss,hiv,hmarker⟩ := content_demand_same_line B.2.2.1 B.1 hp hc h0 hd
  have hk := content_demand_saved_pos B.2.2.1 B.1 hp hc h0 hd
  have hoff : t.simpleKey.pos.offset = p.offset := by rw [hk,hfresh]
  obtain ⟨sp,hcS⟩ := corr_of_prefix B.2.2.1
  have htin : t.input = p.input := by rw [scanNextToken_input hcS B.1,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
  have ⟨hnw,hstop⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
  have hnb : isLineBreakBool c = false := by
    cases hb : isLineBreakBool c with
    | false => rfl
    | true =>
      have h := hstop (.inl (.inl (.inl hb)))
      subst c
      have hf : isLineBreakBool ':' = false := by decide
      rw [hf] at hb
      cases hb
  have hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c := by
    intro h; have hcolon := hstop (.inr h); subst c
    exact (by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ':') h
  exact (fresh_white_compact_refuted B.2.2.1 B.2.1 hp (B.2.2.1.step B.1) h0 hd
    hoff htin hPoss hfresh hmarker hc.1 hiv hnw hnb (content_ne_comment hc.2.2) hoffline hmap hw).elim

end L4YAML.Tests.Guards.FreshWhiteComplete
