/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.CloseKeyRoute

@[expose] public section
set_option autoImplicit true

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

namespace L4YAML.Tests.Guards.TraceIndicatorRoute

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
private lemma fresh_white_block_indicator {input : String} {sc p s' : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hi : IndicatorStep p s' ch) (hch : ch = '-' ∨ ch = '?' ∨ ch = ':') (hflag : p.simpleKeyAllowed = true)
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
          (by rcases hch with rfl | rfl | rfl <;> decide)
          (by rcases hch with rfl | rfl | rfl <;> decide)
          (by rcases hch with rfl | rfl | rfl <;> decide)).elim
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
          (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp)) (by rcases hch with rfl | rfl | rfl <;> decide)
        exact ((by rcases hch with rfl | rfl | rfl <;> unfold L4YAML.Proofs.LineOpenGuard.OffLine <;> decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ch) hx).elim


lemma left_preprocess_fresh {input : String} {sc p : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hle : (p.col : Int) ≤ p.currentIndent) :
    p.simpleKey.pos = p.currentPos := by
  have b := bundle_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 h0) hnf hp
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


lemma left_indicator_no_stay {input : String} {sc p s' : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hi : IndicatorStep p s' ch) (hch : ch = '-' ∨ ch = '?' ∨ ch = ':')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ StayResidue ⟨input.toList, 0⟩ sc p ch := by
  rintro ⟨a, z, ha, hz, hw, hnz⟩
  have b := bundle_of_prefix path
  have hfresh := left_preprocess_fresh path h0 hp hle
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 h0) hnf hp
  have hflag := fresh_of_possible_offset b.kbc hp hposs (by rw [hfresh]; rfl)
  obtain ⟨t, ht, hbi, hwd⟩ := fresh_white_block_indicator path h0 hp hi hch hflag ha hz hw hnz
  have h1 := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0 t (by rw [ht]; simp) hbi
  have h2 := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 t (by rw [ht]; simp) 1 (by rw [hwd]; simp)
  have hcol : sc.col ≤ p.col := by rw [← ha.col_eq, ← hz.col_eq]; exact gstar_white_col_le hw
  have hind := preprocess_currentIndent_le hp b.mono b.base
  omega


open L4YAML.Tests.Guards.CloseKeyRoute

/-- Any inherited key's colon lands strictly right of the top level. In particular,
no frame carrier is demanded by a colon which merely resumes an existing level. -/
lemma inherited_colon_right {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) {p t : ScannerState}
    (hp : scanNextToken_preprocess s = .ok (some (p, ':')))
    (hi : IndicatorStep p t ':') (hoff : p.simpleKey.pos.offset ≠ p.offset) :
    p.currentIndent < (p.col : Int) := by
  by_cases h : p.currentIndent < (p.col : Int)
  · exact h
  · have he := left_preprocess_fresh path h0 hp (by omega)
    exact (hoff (by rw [he]; rfl)).elim

/-- A tab in the whitespace immediately before the inherited key precludes the
common demand, even after an arbitrary number of flow steps. -/
lemma inherited_colon_no_key_tab {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    ScannerState.hasTabInPrecedingWhitespaceLoop s.input s.simpleKey.pos.offset s.simpleKey.pos.offset = false := by
  have hs := inherited_colon_same_line path h0 hd
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hinput := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  by_cases ht : ScannerState.hasTabInPrecedingWhitespaceLoop s.input s.simpleKey.pos.offset s.simpleKey.pos.offset = true
  · exfalso
    have hrun : ScannerState.hasTabInPrecedingWhitespaceLoop p.input p.simpleKey.pos.offset p.simpleKey.pos.offset = true := by rw [hinput,hkey]; exact ht
    have h := hi.2
    have hnf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at h
    have hposs'' : (adOf p).simpleKey.possible = true := by unfold adOf; split <;> exact hposs'
    have hl' : (adOf p).simpleKey.pos.line = (adOf p).line := by unfold adOf; split <;> exact hline
    have hr' : ScannerState.hasTabInPrecedingWhitespaceLoop (adOf p).input (adOf p).simpleKey.pos.offset (adOf p).simpleKey.pos.offset = true := by unfold adOf; split <;> exact hrun
    exact scanValue_tab_keyrun_ne hnf' hposs'' hl' hr' (dispatchBlock_colon_scanValue h)
  · simpa using ht



/-- Under a successful left landing, the sequence-at-mapping residue behind no
node is precisely the property run. The previous block-entry-column and same-line
white-run branches are impossible on the actual scanner path. -/
lemma seqAtResidue_only_prop {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hle : (p.col : Int) ≤ p.currentIndent)
    (hn : ¬ NodeLast s) (hr : SeqAtResidue s p) : PropLast s := by
  rcases hr with h | h | ⟨u,hu,hv,hc⟩ | h
  · exact (hn h).elim
  · exact h
  · have b := bundle_of_prefix B.2.2.1
    have htop := L4YAML.Proofs.StepFacts.atIndent_of_prefix B.2.2.1 B.2.1 u (by rw [hu]; simp)
      (by rw [hv]; rfl)
    have heq := htop.2.2 (by rw [hv]; decide)
    have hind := preprocess_currentIndent_le hp b.mono b.base
    omega
  · exact (left_indicator_no_stay B.2.2.1 B.2.1 hp hi (.inl rfl) hle h).elim


end L4YAML.Tests.Guards.TraceIndicatorRoute
