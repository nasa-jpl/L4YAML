/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Scanner.KeySlot

@[expose] public section

/-!
# SideColonRest: the remaining colon side of the trace capstone

The path to `parse_iff_grammar` is `TraceSides.colonRest`, through
`framesColonGap_of_sides` and the trace leaf. At a successful block colon the
key is possible; a fresh key right of the level cannot be behind a finished
node or a non-entry white run. At or to the left, the cursor is at the
mapping level, its key is fresh, and a same-line landing off column zero
would have been preceded by an indicator strictly past the top. The latter
is impossible. This uses `KeySlot.kept_along`, `StepFacts` and the existing
scan bundle, with no additional invariant, scanner change or history index.
-/

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness

namespace L4YAML.Tests.Guards.TraceColonRest

open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CursorReplay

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


private lemma right_fresh_not_finished {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hg : BlockGate p ':')
    (hi : IndicatorStep p s' ':')
    (hr : p.currentIndent < (p.col : Int))
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    ¬ FinishedLast sc := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have b := B.2.2.2.1.2.2
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix B.2.2.1).1 B.2.1) hnf hp
  have ha := fresh_of_possible_offset b.kbc hp hposs hfresh
  intro hfin
  rcases hfin with hn | hs
  · have hb := block_step_bare B.1 hp hg.1
    obtain ⟨hct, _⟩ := hn.completedTail
    have hmono := L4YAML.Proofs.IndentStackMono.preprocess_mono hp b.mono
    have hnolevel : (p.indents.any fun e => e.column == (p.col : Int)) = false := by
      cases h : p.indents.any fun e => e.column == (p.col : Int) with
      | false => rfl
      | true =>
        obtain ⟨i, hidx, hcol⟩ := Array.any_eq_true.mp h
        have hc : p.indents[i].column = (p.col : Int) := by simpa using hcol
        have hle := hmono.le_currentIndent _ (Array.getElem_mem hidx)
        omega
    exact bareDocument_refutes_landing hb hp
      (notBoundary_of_col0 (hi.not_boundary hp)) hnf ha b.base hnolevel hct
  · obtain ⟨_, _, sp, _, _, _, _, _, hcorr, _, _, _, _, hls⟩ := B.2.2.2.2.1
    have h := propOpen_of_stayProp B.1 B.2.1 hp hcorr hls hs
    have hdown := h.2.1
    rw [ha] at hdown
    cases hdown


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


/-- A fresh block colon across only whitespace, off column zero, follows a block indicator.
The flag excludes content except block scalars, whose off-line stop excludes the colon. -/
private lemma fresh_white_block_indicator {input : String} {sc p s' : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hi : IndicatorStep p s' ':') (hflag : p.simpleKeyAllowed = true)
    {a z : SurfPos} (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hw : GStar SSWhite a z) (hnz : a.col ≠ 0) :
    ∃ t, sc.tokens.back? = some t ∧ L4YAML.Proofs.StepFacts.blockInd t.val = true ∧
      L4YAML.Proofs.StepFacts.indicator t.val = some 1 := by
  have hl := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
  have hflagSc := (preprocess_allowed_of_line_eq hp hl).symm.trans hflag
  have hscnz : sc.col ≠ 0 := by rw [← ha.col_eq]; exact hnz
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hnfad : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hndsl : sc.docStartLine ≠ some sc.line := by
    have h := (dispatchBlock_ok_sameLine_false hi.2 hnfad).2.1
    have hdsl := preprocess_preserves_docStartLine _ _ _ hp
    change ((adOf p).docStartLine == some (adOf p).line) = false at h
    unfold adOf at h
    split at h <;> change (p.docStartLine == some p.line) = false at h
    all_goals
      rw [hdsl, hl] at h
      simpa using h
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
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
          (by decide) (by decide) (by decide)).elim
    · rcases L4YAML.Proofs.StepFacts.flow_elim hf with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, he⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have hfl := scanFlowEntry_preserves_flowLevel _ _ he
        have hfa := flow_dispatch_open hf (by omega : (adOf q).flowLevel = 0)
        omega
    · rcases dispatchBlockIndicators_indicator_of_some hi0.2 with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl⟩
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .key := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl⟩
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .value := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl⟩
    · have hbs := content_flag_implies_blockScalar hc.2.2 hflagSc
      rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs ha.end_eq hc.2.2 with h | h
      · exact (hscnz h).elim
      · have hx := (h.to_surface ha).across_whites hw
          (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp)) (by decide)
        exact ((by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ':') hx).elim


private lemma right_fresh_white_entry {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hi : IndicatorStep p s' ':')
    (hfresh : p.simpleKey.pos.offset = p.offset)
    {a z : SurfPos} (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hw : GStar SSWhite a z) (hnz : a.col ≠ 0) :
    EntryLast sc := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix B.2.2.1).1 B.2.1) hnf hp
  have hflag := fresh_of_possible_offset B.2.2.2.1.2.2.kbc hp hposs hfresh
  obtain ⟨t, ht, hbi, _⟩ := fresh_white_block_indicator B.2.2.1 B.2.1 hp hi hflag ha hz hw hnz
  have hnivl : sc.implicitValueLine ≠ some sc.line := by
    have hl := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
    have hnfad : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
    have h := (dispatchBlock_ok_sameLine_false hi.2 hnfad).1
    have hivl := preprocess_preserves_implicitValueLine _ _ _ hp
    change ((adOf p).implicitValueLine == some (adOf p).line) = false at h
    unfold adOf at h
    split at h <;> change (p.implicitValueLine == some p.line) = false at h
    all_goals
      rw [hivl, hl] at h
      simpa using h
  refine ⟨t, ht, ?_⟩
  cases hv : t.val <;> simp_all [L4YAML.Proofs.StepFacts.blockInd]

private lemma right_fresh_no_residue {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hg : BlockGate p ':') (hi : IndicatorStep p s' ':')
    (hr : p.currentIndent < (p.col : Int))
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    ¬ ColonOpenResidue ⟨input.toList, 0⟩ sc p := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, hfin⟩ | ⟨hne, a, z, ha, hz, hw, hnz⟩
  · exact right_fresh_not_finished B hp hg hi hr hfresh hfin
  · exact hne (right_fresh_white_entry B hp hi hfresh ha hz hw hnz)


private lemma left_colon_top {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hi : IndicatorStep p s' ':')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    ∃ ks, levelsOf p = FrameLevel.map p.col :: ks ∨
      levelsOf p = FrameLevel.seq p.col :: FrameLevel.map p.col :: ks := by
  have b := B.2.2.2.1.2.2
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have hnfad : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hp b.base
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor b.cf b.base p ':' hp hnf
  have heq : (p.col : Int) = p.currentIndent := by omega
  have hlive := preprocess_possible_of_live0 ((keyLive_of_prefix B.2.2.1).1 B.2.1) hnf hp
  have hsz : 1 < p.indents.size := by
    by_cases h : p.indents.size ≤ 1
    · have hneg := hbase.currentIndent_of_size_le_one h
      omega
    · omega
  obtain ⟨e, hb⟩ : ∃ e, p.indents.back? = some e := by
    cases h : p.indents.back? with
    | none => simp [Array.back?] at h; omega
    | some e => exact ⟨e, rfl⟩
  have hecol : e.column = (p.col : Int) := by
    unfold ScannerState.currentIndent at heq
    rw [hb] at heq
    exact heq.symm
  have hseq : atSequenceIndent p = false := by
    rw [← atSequenceIndent_disp p]
    have hdispatch : scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some s') := hi.2
    have hdsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    have hdcol : (adOf p).col = p.col := by unfold adOf; split <;> rfl
    have hdind : (adOf p).currentIndent = p.currentIndent := by unfold adOf; split <;> rfl
    have hdline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
    have hv := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok (dispatchBlock_colon_scanValue hdispatch)
    by_cases hkeep : (scanValueClearKey (adOf p)).simpleKey.possible = true
    · have hkey := scanValueClearKey_keep hkeep
      have hfields := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields (adOf p)
      have hline := scanValueValidate_ok_keyLine hv (hfields.2.2.1.trans hnfad) hkeep
      rw [hkey, hdsk, hfields.2.2.2.2.2.1, hdline] at hline
      have hcf := L4YAML.Proofs.ColFloor.preprocess_colfloor hp b.cf b.base
      have hbehind := hcf.key hlive
      have htop := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp b.lkt b.cf).1 hlive hline
      have hkcol : p.simpleKey.pos.col = p.col := by
        have hle' : p.simpleKey.pos.col ≤ p.col := by
          rcases hbehind with h | ⟨_, h⟩
          · omega
          · exact h
        rcases htop with h | ⟨h, _⟩
        · rw [h]; rfl
        · omega
      exact seqTop_refuted_at_colon_cursor hdispatch hnfad hkeep
        (by rw [hdsk, hdcol, hkcol]) (by rw [hdcol, hdind]; exact hle)
    · have hek : (adOf p).explicitKeyLine ≠ none := by
        intro h
        rw [scanValueClearKey_id_of_ek_none h, hdsk] at hkeep
        exact hkeep hlive
      exact seqTop_refuted_at_colon_cleared hdispatch hnfad hek hkeep
  have he : e.isSequence = false := by
    unfold atSequenceIndent at hseq
    rw [hb] at hseq
    simpa [hecol] using hseq
  obtain ⟨ks, hks⟩ := levelsOf_top hsz hb
  rcases frameOf_cases p.tokens e with hf | hf
  · rw [hf] at hks
    exact ⟨ks, .inr (by simpa [FrameLevel.ofEntry, he, hecol] using hks)⟩
  · rw [hf] at hks
    exact ⟨ks, .inl (by simpa [FrameLevel.ofEntry, he, hecol] using hks)⟩


private lemma colon_rest_only_stay {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hg : BlockGate p ':') (hi : IndicatorStep p s' ':')
    (h : ColonOwedRest ⟨input.toList, 0⟩ sc p) :
    (p.col : Int) ≤ p.currentIndent ∧ StayResidue ⟨input.toList, 0⟩ sc p ':' := by
  rcases h with ⟨hle, hs | hn⟩ | ⟨hr, hres, hfr⟩
  · exact ⟨hle, hs⟩
  · exact (hn (left_colon_top B hp hi hle)).elim
  · exact (right_fresh_no_residue B hp hg hi hr hfr hres).elim


private lemma left_colon_fresh {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hle : (p.col : Int) ≤ p.currentIndent) :
    p.simpleKey.pos = p.currentPos := by
  have b := B.2.2.2.1.2.2
  have path := B.2.2.1
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 B.2.1) hnf hp
  have hline : p.simpleKey.pos.line = p.line := by
    apply Classical.byContradiction
    intro hne
    have h := L4YAML.Proofs.StaleCursorFloor.preprocess_preserves_StaleKeyCursorFloor hp b.scf hnf hposs hne
    omega
  have htop := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp b.lkt b.cf).1 hposs hline
  rcases htop with h | ⟨hfloor, _⟩
  · exact h
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨z, hz⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ ha _ _ hp
  have hc := cursorInv_of_prefix path
  have atSc := at_of_corr hc.1 ha hc.2
  have atP := at_of_corr (preprocess_cur hp hc.1) hz
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans hc.2)
  have hR := (kept_along path).preprocess atSc atP hp
  have hs := (hR.1 hposs).1
  unfold SlotOf at hs
  split at hs
  · exact hs.symm
  · have hpast := hs.2.2.1
    unfold Past at hpast
    change p.simpleKey.pos.line < p.line ∨
      p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col < p.col at hpast
    omega


private lemma left_colon_no_stay {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hi : IndicatorStep p s' ':')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ StayResidue ⟨input.toList, 0⟩ sc p ':' := by
  rintro ⟨a, z, ha, hz, hw, hnz⟩
  have path := B.2.2.1
  have h0 := B.2.1
  have b := B.2.2.2.1.2.2
  have hfresh := left_colon_fresh B hp hle
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 h0) hnf hp
  have hflag := fresh_of_possible_offset b.kbc hp hposs (by rw [hfresh]; rfl)
  obtain ⟨t, ht, hbi, hwd⟩ := fresh_white_block_indicator path h0 hp hi hflag ha hz hw hnz
  have h1 := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0 t (by rw [ht]; simp) hbi
  have h2 := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 t (by rw [ht]; simp) 1 (by rw [hwd]; simp)
  have hcol : sc.col ≤ p.col := by rw [← ha.col_eq, ← hz.col_eq]; exact gstar_white_col_le hw
  have hind := preprocess_currentIndent_le hp b.mono b.base
  omega

/-- All residual colon cases are impossible, even without the side's partition hypothesis. -/
lemma not_colonOwedRest {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hg : BlockGate p ':') (hi : IndicatorStep p s' ':') :
    ¬ ColonOwedRest ⟨input.toList, 0⟩ sc p := by
  intro h
  obtain ⟨hle, hs⟩ := colon_rest_only_stay B hp hg hi h
  exact left_colon_no_stay B hp hi hle hs

/-- The original universal side of the trace proof, paid without weakening its statement. -/
lemma sideColonRest_complete (input : String) : SideColonRest input :=
  fun _ _ _ B _ hp hg hi _ => not_colonOwedRest B hp hg hi

end L4YAML.Tests.Guards.TraceColonRest
