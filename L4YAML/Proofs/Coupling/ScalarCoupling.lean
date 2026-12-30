/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Proofs.Coupling.ScannerCoupling

@[expose] public section Blanket

/-!
# Scalar Collection Coupling

Coupling theorems for scalar content collection functions, connecting the
scanner's scalar-scanning loops to the formal surface syntax.

Each scalar scanning function preserves `ScannerSurfCorr` on every `.ok`
return path.  Content-string accumulation and token emission are irrelevant
to correspondence since they only affect `tokens`/`simpleKey`/`comments`
fields, none of which appear in `ScannerSurfCorr`.
-/

set_option autoImplicit false

namespace L4YAML.Proofs.ScalarCoupling

open L4YAML.Surface
open L4YAML.Scanner
open L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCoupling

/-! ## §1 Core Helpers -/

/-- All `some` branches of `collectPlainScalar_terminates?` return `state := s`. -/
lemma terminates_state_eq (c : Char) (s : ScannerState)
    (content spaces : String) (inFlow : Bool) (r : PlainScalarResult)
    (h : collectPlainScalar_terminates? c s content spaces inFlow = some r) :
    r.state = s := by
  unfold collectPlainScalar_terminates? at h
  -- Branch 1: c == '#' && spaces.length > 0
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · -- Branch 2: c == ':'
    split at h
    · -- let next := ...; let terminates := match next with ...; if terminates then some ... else none
      dsimp only [] at h
      split at h  -- match on peekAt? 1
      · split at h  -- if terminates
        · simp only [Option.some.injEq] at h; subst h; rfl
        · simp at h
      · split at h  -- if terminates (none case → terminates = true)
        · simp only [Option.some.injEq] at h; subst h; rfl
        · simp at h
    · -- Branch 3: inFlow && isFlowIndicatorBool c
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · -- Branch 4: s.col == 0 && atDocumentBoundary s
        split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · simp at h

/-- A single `advance` preserves correspondence for some surface position.
    Handles newline, non-newline, and EOF (identity) uniformly. -/
lemma advance_corr (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) (hncr : sc.peek? ≠ some '\r') :
    ∃ sp', ScannerSurfCorr sc.advance sp' := by
  by_cases hmore : sc.offset < sc.inputEnd
  · obtain ⟨c, rest, hchars, hpeek⟩ := peek_corr sc sp hcorr hmore
    have hcol := hcorr.col_eq
    have hsp_eq : sp = ⟨c :: rest, sc.col⟩ := by
      cases sp with | mk cs cl =>
      simp only [] at hchars hcol; subst hchars; subst hcol; rfl
    subst hsp_eq
    by_cases hnl : c = '\n'
    · subst hnl
      exact ⟨⟨rest, 0⟩, advance_newline_corr sc rest hcorr hmore⟩
    · by_cases hcr : c = '\r'
      · subst hcr
        exact absurd hpeek hncr
      · exact ⟨⟨rest, sc.col + 1⟩,
               advance_non_newline_corr sc c rest hcorr hmore hnl hcr⟩
  · have : sc.advance = sc := by unfold ScannerState.advance; simp [hmore]
    rw [this]; exact ⟨sp, hcorr⟩

/-- The BOM's own step, at the surface (§5.2, item 35).  `consumeBOM` is
    `advance` with the column put back to 0, so the surface position that
    corresponds is `advance`'s, read at column 0.  The mark is the stream's
    first character, which is what `line_col` reads at column 0. -/
lemma consumeBOM_corr (sc : ScannerState) (rest : List Char)
    (hcorr : ScannerSurfCorr sc ⟨'\uFEFF' :: rest, sc.col⟩) (hmore : sc.offset < sc.inputEnd)
    (h0 : sc.input.toList = '\uFEFF' :: rest) :
    ∃ sp', ScannerSurfCorr sc.consumeBOM sp' ∧ sp'.col = 0 := by
  have h' := advance_non_newline_corr sc '\uFEFF' rest hcorr hmore (by decide) (by decide)
  refine ⟨⟨rest, 0⟩,
    ⟨h'.chars_from, rfl, h'.end_eq, h'.input_prefix, h'.indent_cols_nonneg, fun pre hs => ?_⟩, rfl⟩
  have hs' : sc.input.toList = pre ++ rest := by rw [← advance_input sc]; exact hs
  have hpre : pre = ['\uFEFF'] :=
    List.append_cancel_right (hs'.symm.trans (h0.trans (by simp)))
  subst hpre
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => Or.inr (Or.inl rfl),
    (h'.line_col ['\uFEFF'] hs).2.2.2.1, fun h => by simp at h, .inr ⟨rfl, by decide, rfl⟩⟩

/-- `consumeNewline` preserves correspondence unconditionally. -/
lemma consumeNewline_unconditional_corr (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (consumeNewline sc) sp' := by
  unfold consumeNewline
  split
  · -- peek? = some '\n': advance + needIndentCheck
    rename_i hpeek
    obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by rw [hpeek]; decide)
    exact ⟨sp', corr_of_needIndentCheck_update true hcorr'⟩
  · -- peek? = some '\r': advance, then check for LF
    rename_i hpeek
    have hmore := peek_some_hasMore sc '\r' hpeek
    obtain ⟨rest, hchars⟩ := peek_some_chars sc sp '\r' hcorr hpeek
    have hsp_eq : sp = ⟨'\r' :: rest, sc.col⟩ := by
      have hcol := hcorr.col_eq
      cases sp with | mk cs cl =>
      simp only [] at hchars hcol; subst hchars; subst hcol; rfl
    subst hsp_eq
    have hpk := advance_peek_of_corr sc '\r' rest sc.col hcorr hmore
    dsimp only []  -- inline let s' := sc.advance
    split
    · -- CRLF: raw offset skip (not another advance)
      rename_i hpeek2
      rw [hpeek2] at hpk
      obtain ⟨rest2, rfl⟩ : ∃ rest2, rest = '\n' :: rest2 := by
        cases rest with
        | nil => simp at hpk
        | cons d r => exact ⟨r, by simp at hpk; rw [hpk]⟩
      have hskip := advance_crlf_corr sc rest2 hcorr hmore
      exact ⟨⟨rest2, 0⟩, corr_of_needIndentCheck_update true hskip⟩
    · -- lone CR
      rename_i hpeek2
      exact ⟨⟨rest, 0⟩, corr_of_needIndentCheck_update true
        (advance_cr_corr sc rest hcorr hmore (by rw [← hpk]; exact hpeek2))⟩
  · -- not a line break: identity
    exact ⟨sp, hcorr⟩

/-- `emitAt` only modifies `tokens`, preserving correspondence. -/
lemma corr_of_emitAt {sc : ScannerState} {sp : SurfPos}
    (pos : YamlPos) (tok : YamlToken)
    (hcorr : ScannerSurfCorr sc sp) :
    ScannerSurfCorr (sc.emitAt pos tok) sp :=
  ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩

/-! ## §2 Utility Loops -/

/-- `collectHexDigitsLoop` preserves correspondence. -/
lemma collectHexDigitsLoop_corr (sc : ScannerState) (sp : SurfPos)
    (hex : String) (n : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectHexDigitsLoop sc hex n).2 sp' := by
  induction n generalizing sc sp hex with
  | zero => simp [collectHexDigitsLoop]; exact ⟨sp, hcorr⟩
  | succ n' ih =>
    unfold collectHexDigitsLoop; split
    · rename_i c hpeek; split
      · obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
        exact ih sc.advance sp' _ hcorr'
      · exact ⟨sp, hcorr⟩
    · exact ⟨sp, hcorr⟩

/-- `parseHexEscape` preserves correspondence on `.ok` paths. -/
lemma parseHexEscape_corr (sc : ScannerState) (sp : SurfPos) (n : Nat)
    {c : Char} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : parseHexEscape sc n = .ok (c, s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold parseHexEscape at hok
  dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · split at hok
    · injection hok with a_eq
      injection a_eq with _ hs'
      rw [← hs']
      exact collectHexDigitsLoop_corr sc sp "" n hcorr
    · exact absurd hok (by simp)

/-- `processEscape` preserves correspondence on `.ok` paths. -/
lemma processEscape_corr (sc : ScannerState) (sp : SurfPos)
    {c : Char} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : processEscape sc = .ok (c, s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold processEscape at hok
  split at hok
  · simp at hok  -- none → error
  · rename_i c_esc hpeek
    dsimp only [] at hok
    obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
    -- Each match arm: named escape → sc.advance, hex → parseHexEscape, error → ⊥
    split at hok <;> (first
      | exact parseHexEscape_corr sc.advance sp' _ hcorr' hok  -- hex escapes
      | (obtain ⟨-, rfl⟩ := hok; exact ⟨sp', hcorr'⟩)  -- named escapes: .ok (ch, sc.advance)
      | (simp at hok))  -- wildcard error arm

/-- `skipTrailingSpaces` preserves correspondence. -/
lemma skipTrailingSpaces_corr (sc : ScannerState) (sp : SurfPos) (fuel : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (skipTrailingSpaces sc fuel) sp' := by
  induction fuel generalizing sc sp with
  | zero => simp [skipTrailingSpaces]; exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold skipTrailingSpaces; split
    · rename_i c hpeek; split
      · obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
        exact ih sc.advance sp' hcorr'
      · exact ⟨sp, hcorr⟩
    · exact ⟨sp, hcorr⟩

/-! ## §3 Shared Helpers -/

/-- `foldQuotedNewlinesLoop` preserves correspondence (1st component).
    Note: the non-recursive cases return the ORIGINAL input `s`, not `skipSpaces s`. -/
lemma foldQuotedNewlinesLoop_corr (sc : ScannerState) (sp : SurfPos)
    (cnt fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (foldQuotedNewlinesLoop sc cnt fuel).1 sp' := by
  induction fuel generalizing sc sp cnt with
  | zero => simp [foldQuotedNewlinesLoop]; exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold foldQuotedNewlinesLoop
    dsimp only []  -- inline let saved, let s_skipped
    obtain ⟨sp_sk, _, hcorr_sk⟩ := skipWhitespace_corr sc sp hcorr
    split
    · rename_i c hpeek; split
      · rename_i hlb
        obtain ⟨sp_cn, hcorr_cn⟩ :=
          consumeNewline_corr (skipWhitespace sc) sp_sk c hcorr_sk hpeek hlb
        split
        · exact ⟨sp, hcorr⟩  -- item 62: the tab-blank line ends the run
        · exact ih (consumeNewline (skipWhitespace sc)) sp_cn (cnt + 1) hcorr_cn
      · exact ⟨sp, hcorr⟩  -- return saved = original s
    · exact ⟨sp, hcorr⟩

/-- `foldQuotedNewlines` preserves correspondence on `.ok` paths. -/
lemma foldQuotedNewlines_corr (sc : ScannerState) (sp : SurfPos)
    {content : String} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : foldQuotedNewlines sc = .ok (content, s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold foldQuotedNewlines at hok
  dsimp only [] at hok
  -- consumeNewline sc (unconditional) → foldQuotedNewlinesLoop → skipSpaces → tab check → skipWhitespace
  obtain ⟨sp_cn, hcorr_cn⟩ := consumeNewline_unconditional_corr sc sp hcorr
  obtain ⟨sp_fold, hcorr_fold⟩ :=
    foldQuotedNewlinesLoop_corr (consumeNewline sc) sp_cn 0 _ hcorr_cn
  obtain ⟨_, sp_sk, _, hcorr_sk⟩ :=
    skipSpaces_corr (foldQuotedNewlinesLoop (consumeNewline sc) 0
                      (sc.inputEnd - (consumeNewline sc).offset + 1)).1
                    sp_fold hcorr_fold
  split at hok
  · -- inFlow && col ≤ currentIndent: check for tab
    split at hok
    · -- tab error case: throw (.tabInIndentation ...)
      simp only [bind, Except.bind] at hok; simp at hok
    · -- no tab: continue to skipWhitespace
      -- First, we must define the skipWhitespace result to use it in the goal
      obtain ⟨sp_ws, _, hcorr_ws⟩ := skipWhitespace_corr _ sp_sk hcorr_sk
      split at hok
      · -- case 0 < .snd: multiple newlines
        injection hok with a_eq
        injection a_eq with _ hs'
        rw [← hs']
        exact ⟨sp_ws, hcorr_ws⟩
      · -- case ¬(0 < .snd): single space
        injection hok with a_eq
        injection a_eq with _ hs'
        rw [← hs']
        exact ⟨sp_ws, hcorr_ws⟩
  · obtain ⟨sp_ws, _, hcorr_ws⟩ := skipWhitespace_corr _ sp_sk hcorr_sk
    split at hok
    · have hinj := Except.ok.inj hok; obtain ⟨_, rfl⟩ := Prod.mk.inj hinj
      exact ⟨sp_ws, hcorr_ws⟩
    · have hinj := Except.ok.inj hok; obtain ⟨_, rfl⟩ := Prod.mk.inj hinj
      exact ⟨sp_ws, hcorr_ws⟩

/-! ## §4 Double-Quoted Scalar -/

/-- `collectDoubleQuotedLoop` preserves correspondence on `.ok` paths. -/
lemma collectDoubleQuotedLoop_corr (sc : ScannerState) (sp : SurfPos)
    (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat)
    {result_content : String} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : collectDoubleQuotedLoop sc content fuel startPos inFlow currentIndent inputEnd
           = .ok (result_content, s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  -- protectedLen (default 0) generalised so the IH covers the fold shift (B2).
  suffices H : ∀ (p : Nat) (sc : ScannerState) (sp : SurfPos) (content : String),
      ScannerSurfCorr sc sp →
      collectDoubleQuotedLoop sc content fuel startPos inFlow currentIndent inputEnd p
        = .ok (result_content, s') →
      ∃ sp', ScannerSurfCorr s' sp' by
    exact H 0 sc sp content hcorr hok
  clear hok hcorr
  intro p sc sp content hcorr hok
  induction fuel generalizing sc sp content p with
  | zero => simp [collectDoubleQuotedLoop] at hok
  | succ fuel' ih =>
    unfold collectDoubleQuotedLoop at hok
    split at hok
    · exact absurd hok (by simp)  -- none → error
    · -- peek? = some '"': closing quote
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨-, rfl⟩ := hok; exact advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
    · -- peek? = some '\\': escape sequence
      obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
      dsimp only [] at hok
      split at hok
      · -- next peek = some c
        rename_i c2 hpeek2
        split at hok
        · -- isLineBreakBool c2: escaped newline — the landing is a fold
          -- (item 87); throws contradict, both folded arms recurse from it.
          simp only [bind, Except.bind] at hok
          split at hok
          · exact absurd hok (by simp)  -- fold error
          · rename_i fold_result hfold
            obtain ⟨sp_fold, hcorr_fold⟩ :=
              foldQuotedNewlines_corr sc.advance sp_adv hcorr_adv hfold
            repeat' split at hok
            all_goals first
              | contradiction
              | exact ih _ _ sp_fold _ hcorr_fold hok
        · -- not line break: processEscape
          simp only [bind, Except.bind] at hok
          split at hok
          · exact absurd hok (by simp)  -- processEscape error
          · rename_i esc_result hproc
            obtain ⟨sp_esc, hcorr_esc⟩ :=
              processEscape_corr sc.advance sp_adv hcorr_adv hproc
            exact ih _ _ sp_esc _ hcorr_esc hok
      · exact absurd hok (by simp)  -- none → error
    · -- peek? = some c (regular)
      rename_i c hpeek hne_dq hne_bs
      split at hok
      · -- isLineBreakBool c: fold newlines
        simp only [bind, Except.bind] at hok
        split at hok
        · exact absurd hok (by simp)  -- fold error
        · rename_i fold_result hfold
          obtain ⟨sp_fold, hcorr_fold⟩ := foldQuotedNewlines_corr sc sp hcorr hfold
          -- After fold: do-notation guards for document marker + indentation
          split at hok  -- doc marker if
          · simp at hok  -- doc marker true → error
          · split at hok  -- underIndented if
            · simp at hok  -- underIndented true → error
            · -- After both guards pass, split the residual `== " "` guard; both recurse
              split at hok <;> exact ih _ _ sp_fold _ hcorr_fold hok
      · split at hok
        · simp at hok  -- invalid control char
        · -- valid nb-json char: advance
          obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
          exact ih _ sc.advance sp_adv _ hcorr_adv hok

/-- `scanDoubleQuoted` preserves correspondence on `.ok` paths. -/
lemma scanDoubleQuoted_corr (sc : ScannerState) (sp : SurfPos)
    {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp) (hncr : sc.peek? ≠ some '\r')
    (hok : scanDoubleQuoted sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanDoubleQuoted at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok  -- collectDoubleQuotedLoop error
  · rename_i pair hloop
    obtain ⟨content, s_after_close⟩ := pair
    simp only [] at hloop hok
    obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr hncr
    obtain ⟨sp_close, hcorr_close⟩ :=
      collectDoubleQuotedLoop_corr sc.advance sp_adv "" _ _ _ _ _ hcorr_adv hloop
    -- validateTrailingContent: do-notation bind on Except Unit
    split at hok  -- if !sc.inFlow
    · -- !inFlow = true: validate
      split at hok  -- match on validateTrailingContent result
      · simp at hok  -- validation error
      · -- validation ok: state unchanged
        have h := Except.ok.inj hok; subst h
        exact ⟨sp_close, corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcorr_close)⟩
    · -- !inFlow = false: no validate (pure ()); `hok` is a direct `.ok` equality now
      have h := Except.ok.inj hok; subst h
      exact ⟨sp_close, corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcorr_close)⟩

/-! ## §5 Single-Quoted Scalar -/

/-- `collectSingleQuotedLoop` preserves correspondence on `.ok` paths. -/
lemma collectSingleQuotedLoop_corr (sc : ScannerState) (sp : SurfPos)
    (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat)
    {result_content : String} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : collectSingleQuotedLoop sc content fuel startPos inFlow currentIndent inputEnd
           = .ok (result_content, s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  induction fuel generalizing sc sp content with
  | zero => simp [collectSingleQuotedLoop] at hok
  | succ fuel' ih =>
    unfold collectSingleQuotedLoop at hok
    split at hok
    · exact absurd hok (by simp)
    · -- peek? = some '\''
      obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
      dsimp only [] at hok
      split at hok
      · -- next peek = some '\'': escaped quote → advance again → recurse
        obtain ⟨sp_adv2, hcorr_adv2⟩ := advance_corr sc.advance sp_adv hcorr_adv (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
        exact ih sc.advance.advance sp_adv2 _ hcorr_adv2 hok
      · -- closing quote
        simp only [Except.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨-, rfl⟩ := hok; exact ⟨sp_adv, hcorr_adv⟩
    · -- peek? = some c (not '\'')
      rename_i c hpeek hne_sq
      split at hok
      · -- isLineBreakBool c: fold newlines
        simp only [bind, Except.bind] at hok
        split at hok
        · exact absurd hok (by simp)
        · rename_i fold_result hfold
          obtain ⟨sp_fold, hcorr_fold⟩ := foldQuotedNewlines_corr sc sp hcorr hfold
          split at hok  -- doc marker if
          · simp at hok  -- documentMarker
          · split at hok  -- underIndented if
            · simp at hok  -- underIndented
            · exact ih _ sp_fold _ hcorr_fold hok
      · split at hok
        · simp at hok  -- invalid control char
        · obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
          exact ih sc.advance sp_adv _ hcorr_adv hok

/-- `scanSingleQuoted` preserves correspondence on `.ok` paths. -/
lemma scanSingleQuoted_corr (sc : ScannerState) (sp : SurfPos)
    {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp) (hncr : sc.peek? ≠ some '\r')
    (hok : scanSingleQuoted sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanSingleQuoted at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok  -- collectSingleQuotedLoop error
  · rename_i pair hloop
    obtain ⟨content, s_after_close⟩ := pair
    simp only [] at hloop hok
    obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr hncr
    obtain ⟨sp_close, hcorr_close⟩ :=
      collectSingleQuotedLoop_corr sc.advance sp_adv "" _ _ _ _ _ hcorr_adv hloop
    -- validateTrailingContent: do-notation bind on Except Unit
    split at hok  -- if !sc.inFlow
    · -- !inFlow = true: validate
      split at hok  -- match on validateTrailingContent result
      · simp at hok  -- validation error
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp_close, corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcorr_close)⟩
    · -- !inFlow = false: no validate (pure ()); `hok` is a direct `.ok` equality now
      have h := Except.ok.inj hok; subst h
      exact ⟨sp_close, corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcorr_close)⟩

/-! ## §6 Plain Scalar -/

/-- `skipBlankLinesLoop` preserves correspondence (2nd component). -/
lemma skipBlankLinesLoop_corr (sc : ScannerState) (sp : SurfPos)
    (cnt fuel : Nat) (inputEnd : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (skipBlankLinesLoop sc cnt fuel inputEnd).2 sp' := by
  induction fuel generalizing sc sp cnt with
  | zero => simp [skipBlankLinesLoop]; exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold skipBlankLinesLoop
    dsimp only []  -- inline let saved, let s_after_spaces
    obtain ⟨sp_sk, _, hcorr_sk⟩ := skipWhitespace_corr sc sp hcorr
    split
    · rename_i c hpeek; split
      · rename_i hlb
        obtain ⟨sp_cn, hcorr_cn⟩ :=
          consumeNewline_corr (skipWhitespace sc) sp_sk c hcorr_sk hpeek hlb
        -- item 100: the gate's arm returns the saved state
        split
        · exact ⟨sp, hcorr⟩
        · exact ih (consumeNewline (skipWhitespace sc)) sp_cn (cnt + 1) hcorr_cn
      · exact ⟨sp, hcorr⟩  -- return saved
    · exact ⟨sp, hcorr⟩

/-- `collectPlainScalar_handleBlockLineBreak` preserves correspondence
    when it returns `some`. -/
lemma handleBlockLineBreak_corr (sc : ScannerState) (sp : SurfPos)
    (content : String) (contentIndent inputEnd : Nat)
    {content' : String} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hsome : collectPlainScalar_handleBlockLineBreak sc content contentIndent inputEnd
             = some (content', s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold collectPlainScalar_handleBlockLineBreak at hsome
  dsimp only [] at hsome
  obtain ⟨sp_cn, hcorr_cn⟩ := consumeNewline_unconditional_corr sc sp hcorr
  obtain ⟨sp_bl, hcorr_bl⟩ :=
    skipBlankLinesLoop_corr (consumeNewline sc) sp_cn 0 _ inputEnd hcorr_cn
  obtain ⟨_, sp_sk, _, hcorr_sk⟩ :=
    skipSpaces_corr (skipBlankLinesLoop (consumeNewline sc) 0
                      (inputEnd - (consumeNewline sc).offset + 1) inputEnd).2
                    sp_bl hcorr_bl
  -- The returned state now skips separation white space past the indent
  -- (s-separate-in-line [66]) before the content, so chain one more step.
  obtain ⟨sp_ws, _, hcorr_ws⟩ :=
    skipWhitespace_corr (skipSpaces (skipBlankLinesLoop (consumeNewline sc) 0
                          (inputEnd - (consumeNewline sc).offset + 1) inputEnd).2)
                        sp_sk hcorr_sk
  split at hsome
  · exact absurd hsome (by simp)  -- col < contentIndent → none
  · split at hsome
    · exact absurd hsome (by simp)  -- document boundary → none
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨-, rfl⟩ := hsome; exact ⟨sp_ws, hcorr_ws⟩

/-- `collectPlainScalarLoop` preserves correspondence on `.ok` paths. -/
lemma collectPlainScalarLoop_corr (sc : ScannerState) (sp : SurfPos)
    (content spaces : String) (fuel : Nat)
    (inFlow : Bool) (contentIndent : Nat) (inputEnd : Nat)
    {result : PlainScalarResult}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : collectPlainScalarLoop sc content spaces fuel inFlow contentIndent inputEnd
           = .ok result) :
    ∃ sp', ScannerSurfCorr result.state sp' := by
  induction fuel generalizing sc sp content spaces with
  | zero =>
    simp [collectPlainScalarLoop] at hok; subst hok
    exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold collectPlainScalarLoop at hok
    split at hok
    · -- peek? = none
      have h := Except.ok.inj hok; subst h
      exact ⟨sp, hcorr⟩
    · -- peek? = some c
      rename_i c hpeek
      split at hok
      · -- terminates?: state preserved by collectPlainScalar_terminates?
        rename_i r_term h_term
        have h := Except.ok.inj hok; subst h
        have hst := terminates_state_eq c sc content spaces inFlow r_term h_term
        rw [hst]; exact ⟨sp, hcorr⟩
      · -- not terminated
        split at hok
        · -- isLineBreakBool c
          split at hok
          · -- inFlow: foldQuotedNewlines
            split at hok
            · split at hok
              · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩
              · cases hok
            · rename_i folded s_fold hfold
              obtain ⟨sp_fold, hcorr_fold⟩ := foldQuotedNewlines_corr sc sp hcorr hfold
              split at hok
              · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩  -- '#' → state = s
              · -- recurse with content-length check
                -- item 50: the flow floor's throw contradicts `.ok`
                split at hok
                · cases hok
                dsimp only [] at hok
                generalize h_loop : collectPlainScalarLoop _ _ "" fuel' inFlow contentIndent inputEnd = cont_result at hok
                cases cont_result with
                | ok inner_result =>
                  dsimp only [] at hok
                  split at hok
                  · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩
                  · have h_eq := Except.ok.inj hok; subst h_eq
                    exact ih _ sp_fold _ _ hcorr_fold h_loop
                | error e => simp at hok
          · -- not inFlow: handleBlockLineBreak
            split at hok
            · -- none
              have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩
            · -- some (content', s_hb)
              rename_i pair hhandle
              obtain ⟨sp_hb, hcorr_hb⟩ :=
                handleBlockLineBreak_corr sc sp content contentIndent inputEnd hcorr hhandle
              split at hok
              · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩  -- '#' → state = s
              · -- recurse with content-length check
                generalize h_loop : collectPlainScalarLoop _ _ "" fuel' inFlow contentIndent inputEnd = cont_result at hok
                cases cont_result with
                | ok inner_result =>
                  dsimp only [] at hok
                  split at hok
                  · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩
                  · have h_eq := Except.ok.inj hok; subst h_eq
                    exact ih _ sp_hb _ _ hcorr_hb h_loop
                | error e => simp at hok
        · -- not line break
          split at hok
          · -- isWhiteSpaceBool c
            obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
            exact ih sc.advance sp_adv _ _ hcorr_adv hok
          · -- not whitespace
            split at hok
            · -- not plain safe: terminate
              have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩
            · -- plain content char: advance
              obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
              exact ih sc.advance sp_adv _ _ hcorr_adv hok

/-- `scanPlainScalar` preserves correspondence on `.ok` paths. -/
lemma scanPlainScalar_corr (sc : ScannerState) (sp : SurfPos)
    {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanPlainScalar sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanPlainScalar at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok  -- collectPlainScalarLoop error
  · rename_i result hloop
    simp only [Except.ok.injEq] at hok; subst hok
    obtain ⟨sp_loop, hcorr_loop⟩ := collectPlainScalarLoop_corr sc sp "" "" _ _ _ _ hcorr hloop
    exact ⟨sp_loop,
      corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcorr_loop)⟩

/-! ## §7 Block Scalar -/

/-- `consumeExactSpaces` preserves correspondence (2nd component). -/
lemma consumeExactSpaces_corr (sc : ScannerState) (sp : SurfPos) (count : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (consumeExactSpaces sc count).2 sp' := by
  induction count generalizing sc sp with
  | zero => simp [consumeExactSpaces]; exact ⟨sp, hcorr⟩
  | succ count' ih =>
    unfold consumeExactSpaces; split
    · obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
      exact ih sc.advance sp' hcorr'
    · exact ⟨sp, hcorr⟩

/-- `collectLineContentLoop` preserves correspondence (2nd component). -/
lemma collectLineContentLoop_corr (sc : ScannerState) (sp : SurfPos)
    (content : String) (fuel : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectLineContentLoop sc content fuel).2 sp' := by
  induction fuel generalizing sc sp content with
  | zero => simp [collectLineContentLoop]; exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold collectLineContentLoop; split
    · rename_i c hpeek; split
      · exact ⟨sp, hcorr⟩  -- line break: stop
      · obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
        exact ih sc.advance sp' _ hcorr'
    · exact ⟨sp, hcorr⟩

/-- `collectBlockScalarLoop` preserves correspondence (2nd component). -/
lemma collectBlockScalarLoop_corr (sc : ScannerState) (sp : SurfPos)
    (rawContent : String) (fuel : Nat) (contentIndent inputEnd : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectBlockScalarLoop sc rawContent fuel contentIndent inputEnd).2 sp' := by
  induction fuel generalizing sc sp rawContent with
  | zero => simp [collectBlockScalarLoop]; exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold collectBlockScalarLoop
    split
    · exact ⟨sp, hcorr⟩  -- document boundary
    · -- else branch
      generalize hce : consumeExactSpaces sc contentIndent = p at *
      obtain ⟨spacesConsumed, s_after_spaces⟩ := p
      simp only [] at *
      obtain ⟨sp_spaces, hcorr_spaces⟩ : ∃ sp', ScannerSurfCorr s_after_spaces sp' := by
        have := consumeExactSpaces_corr sc sp contentIndent hcorr
        rw [hce] at this; exact this
      split
      · exact ⟨sp_spaces, hcorr_spaces⟩  -- none
      · rename_i c hpeek
        split
        · -- line break: consumeNewline + recurse
          rename_i hlb
          obtain ⟨sp_cn, hcorr_cn⟩ :=
            consumeNewline_corr _ sp_spaces c hcorr_spaces hpeek hlb
          exact ih _ sp_cn _ hcorr_cn
        · split
          · exact ⟨sp, hcorr⟩  -- under-indent: returns original (rawContent, s)
          · -- collect content
            generalize hcl : collectLineContentLoop s_after_spaces "" _ = q2 at *
            obtain ⟨lineContent, s_after_line⟩ := q2
            simp only [] at *
            obtain ⟨sp_line, hcorr_line⟩ : ∃ sp', ScannerSurfCorr s_after_line sp' := by
              have := collectLineContentLoop_corr s_after_spaces sp_spaces ""
                (inputEnd - s_after_spaces.offset + 1) hcorr_spaces
              rw [hcl] at this; exact this
            split
            · -- line break after content
              rename_i c2 hpeek2
              split
              · rename_i hlb2
                obtain ⟨sp_cn, hcorr_cn⟩ :=
                  consumeNewline_corr _ sp_line c2 hcorr_line hpeek2 hlb2
                exact ih _ sp_cn _ hcorr_cn
              · -- non-nb-char stop: empty run → original `s`; else `s_after_line`
                split
                · exact ⟨sp, hcorr⟩
                · exact ⟨sp_line, hcorr_line⟩
            · exact ⟨sp_line, hcorr_line⟩  -- none after content

/-- The header indicator, when peeked, is the character at the cursor. -/
private lemma peekBlockHeaderIndicator?_peek {sc : ScannerState} {chomp : ChompStyle}
    {off : Option Nat} {c : Char} (h : peekBlockHeaderIndicator? sc chomp off = some c) :
    sc.peek? = some c := by
  unfold peekBlockHeaderIndicator? at h
  split at h
  · rename_i hp
    split at h
    · simp at h
    · split at h
      · simp at h
      · rw [hp]; exact h
  · simp at h

/-- `parseBlockHeaderLoop` preserves correspondence (3rd component). -/
lemma parseBlockHeaderLoop_corr (sc : ScannerState) (sp : SurfPos)
    (chomp : ChompStyle) (explicitOffset : Option Nat) (fuel : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (parseBlockHeaderLoop sc chomp explicitOffset fuel).2.2 sp' := by
  induction fuel generalizing sc sp chomp explicitOffset with
  | zero => simp [parseBlockHeaderLoop]; exact ⟨sp, hcorr⟩
  | succ fuel' ih =>
    unfold parseBlockHeaderLoop; split
    · rename_i hpeek
      obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by rw [peekBlockHeaderIndicator?_peek hpeek]; decide)
      exact ih sc.advance sp' .strip explicitOffset hcorr'
    · rename_i hpeek
      obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by rw [peekBlockHeaderIndicator?_peek hpeek]; decide)
      exact ih sc.advance sp' .keep explicitOffset hcorr'
    · rename_i c hpeek hne_minus hne_plus; split
      · rename_i hd
        obtain ⟨sp', hcorr'⟩ := advance_corr sc sp hcorr (by
          rw [peekBlockHeaderIndicator?_peek hne_plus]; rintro ⟨rfl⟩; revert hd; decide)
        exact ih sc.advance sp' chomp _ hcorr'
      · exact ⟨sp, hcorr⟩
    · exact ⟨sp, hcorr⟩

/-- `scanBlockScalarSkipComment` preserves correspondence. -/
lemma scanBlockScalarSkipComment_corr (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (scanBlockScalarSkipComment sc) sp' := by
  unfold scanBlockScalarSkipComment
  split
  · -- peek? = some '#'
    dsimp only []
    split  -- match on peekBack?
    · -- peekBack? = some c
      split  -- if (isWhiteSpaceBool c || ...)
      · -- commentOk = true
        obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
        obtain ⟨sp_ct, _, hcorr_ct⟩ :=
          collectCommentTextLoop_corr sc.advance sp_adv ""
            (sc.advance.inputEnd - sc.advance.offset) hcorr_adv (Nat.le.refl)
        exact ⟨sp_ct, ⟨hcorr_ct.chars_from, hcorr_ct.col_eq, hcorr_ct.end_eq, hcorr_ct.input_prefix, hcorr_ct.indent_cols_nonneg, hcorr_ct.line_col⟩⟩
      · -- commentOk = false
        exact ⟨sp, hcorr⟩
    · -- peekBack? = none → commentOk = false
      exact ⟨sp, hcorr⟩
  · -- peek? ≠ some '#'
    exact ⟨sp, hcorr⟩

/-- `scanBlockScalarConsumeNewline` preserves correspondence on `.ok` paths. -/
lemma scanBlockScalarConsumeNewline_corr (sc : ScannerState) (sp : SurfPos)
    {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanBlockScalarConsumeNewline sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanBlockScalarConsumeNewline at hok
  split at hok
  · rename_i c hpeek
    split at hok
    · -- isLineBreak: consumeNewline
      rename_i hlb
      have h := Except.ok.inj hok; subst h
      exact consumeNewline_corr sc sp c hcorr hpeek hlb
    · split at hok
      · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩
      · exact absurd hok (by simp)
  · have h := Except.ok.inj hok; subst h; exact ⟨sp, hcorr⟩

/-- `scanBlockScalarBody` preserves correspondence on `.ok` paths. -/
lemma scanBlockScalarBody_corr (sc_orig sc_after_nl : ScannerState)
    (sp : SurfPos) (chomp : ChompStyle) (explicitOffset : Option Nat)
    (isLiteral : Bool) (startPos : YamlPos)
    {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc_after_nl sp)
    (hok : scanBlockScalarBody sc_orig sc_after_nl chomp explicitOffset isLiteral startPos
           = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanBlockScalarBody at hok
  dsimp only [] at hok  -- inline let bindings
  -- split on match autoDetectErr? (the outer match)
  split at hok
  · -- some err: impossible (Except.error = Except.ok)
    exact absurd hok (by simp)
  · -- none: body
    -- contentIndent is the .fst of the match-on-explicitOffset pair, not yet reduced
    let contentIndent := (match explicitOffset with
      | some m => ((max 0 (sc_orig.currentIndent + (m : Int))).toNat, (none : Option ScanError))
      | none => autoDetectBlockScalarIndent sc_after_nl
          (max 0 (sc_orig.currentIndent + 1)).toNat sc_orig.inputEnd).fst
    let fuel := sc_orig.inputEnd - sc_after_nl.offset + 1
    have hcorr_res : ∃ sp', ScannerSurfCorr
        (collectBlockScalarLoop sc_after_nl "" fuel contentIndent sc_orig.inputEnd).snd sp' :=
      collectBlockScalarLoop_corr sc_after_nl sp "" fuel contentIndent sc_orig.inputEnd hcorr
    obtain ⟨sp_loop, hcorr_loop⟩ := hcorr_res
    -- the match on explicitOffset splits first, then the blockScalarTabStop
    -- gate's `if`; the error arms are impossible (Except.error = Except.ok)
    repeat (any_goals (split at hok))
    all_goals (try contradiction)
    all_goals
      have h := Except.ok.inj hok
      subst h
      exact ⟨sp_loop, ⟨hcorr_loop.chars_from, hcorr_loop.col_eq, hcorr_loop.end_eq, hcorr_loop.input_prefix, hcorr_loop.indent_cols_nonneg, hcorr_loop.line_col⟩⟩

/-- `scanBlockScalar` preserves correspondence on `.ok` paths. -/
lemma scanBlockScalar_corr (sc : ScannerState) (sp : SurfPos)
    {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp) (hncr : sc.peek? ≠ some '\r')
    (hok : scanBlockScalar sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanBlockScalar at hok
  dsimp only [] at hok  -- inline lets
  -- advance (past '|' or '>')
  obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr hncr
  -- parseBlockHeaderLoop
  obtain ⟨sp_hdr, hcorr_hdr⟩ := parseBlockHeaderLoop_corr sc.advance sp_adv .clip none 2 hcorr_adv
  -- skipWhitespace
  obtain ⟨sp_ws, _, hcorr_ws⟩ := skipWhitespace_corr _ sp_hdr hcorr_hdr
  -- scanBlockScalarSkipComment
  obtain ⟨sp_cmt, hcorr_cmt⟩ :=
    scanBlockScalarSkipComment_corr _ sp_ws hcorr_ws
  -- match on scanBlockScalarConsumeNewline
  split at hok
  · simp at hok  -- error
  · rename_i s_after_nl hcn
    obtain ⟨sp_nl, hcorr_nl⟩ := scanBlockScalarConsumeNewline_corr _ sp_cmt hcorr_cmt hcn
    exact scanBlockScalarBody_corr sc s_after_nl sp_nl _ _ _ _ hcorr_nl hok

/-! ## §7 Where a plain-scalar fold lands (DOCS item 71)

`[134] s-ns-plain-next-line(n,c)` requires at least one `ns-plain-char` after
the fold.  The scanner enforces that with its content-length check, but the
production proof can only *use* the check once it knows the fold does not land
on a break or on `s-white`: an all-white line between two breaks is an
`l-empty` line, consumed by the fold itself, and both fold helpers end with
`skipWhitespace`.  These four lemmas say exactly that. -/

/-- `foldQuotedNewlinesLoop` stops either at a tab under the floor — which its
    caller turns into `tabInIndentation` — or at a line whose first non-`s-white`
    character is not a break: every all-white line in between is an `l-empty`. -/
lemma foldQuotedNewlinesLoop_stop (s : ScannerState) (cnt fuel : Nat)
    (hfuel : s.inputEnd - s.offset ≤ fuel) :
    blankLineTabUnderFloor (foldQuotedNewlinesLoop s cnt fuel).1 = true ∨
    ∀ ch, (skipWhitespace (foldQuotedNewlinesLoop s cnt fuel).1).peek? = some ch →
      isLineBreakBool ch = false := by
  induction fuel generalizing s cnt with
  | zero =>
    have hnone : s.peek? = none := by
      simp only [ScannerState.peek?]; simp only [ite_eq_right_iff]; omega
    right
    simp only [foldQuotedNewlinesLoop]
    rw [skipWhitespace_noop s (by simp [hnone])]
    intro ch h; rw [hnone] at h; cases h
  | succ fuel' ih =>
    rw [foldQuotedNewlinesLoop]
    dsimp only
    split
    · rename_i c hpk
      split
      · rename_i hlb
        split
        · rename_i htab; exact Or.inl htab
        · have hmono := skipWhitespace_offset_mono s
          have hmore := peek_some_hasMore _ c hpk
          have hcn := consumeNewline_offset_advance _ c hpk hlb
          exact ih (consumeNewline (skipWhitespace s)) (cnt + 1) (by omega)
      · rename_i hlb
        right
        intro ch h
        rw [hpk] at h; injection h with h; subst h
        simpa using hlb
    · rename_i hpk
      right; intro ch h; rw [hpk] at h; cases h

/-- Item 100: the plain walk's twin of `foldQuotedNewlinesLoop_stop`.
    `skipBlankLinesLoop` stops either at a tab under the floor — which the
    caller's own under-indent test then reads as the end of the scalar — or at a
    line whose first non-`s-white` character is not a break: every all-white line
    in between is an `l-empty`. -/
lemma skipBlankLinesLoop_stop (s : ScannerState) (cnt fuel ie : Nat)
    (hfuel : s.inputEnd - s.offset ≤ fuel) :
    blankLineTabUnderFloor (skipBlankLinesLoop s cnt fuel ie).2 = true ∨
    ∀ ch, (skipWhitespace (skipBlankLinesLoop s cnt fuel ie).2).peek? = some ch →
      isLineBreakBool ch = false := by
  induction fuel generalizing s cnt with
  | zero =>
    have hnone : s.peek? = none := by
      simp only [ScannerState.peek?]; simp only [ite_eq_right_iff]; omega
    right
    simp only [skipBlankLinesLoop]
    rw [skipWhitespace_noop s (by simp [hnone])]
    intro ch h; rw [hnone] at h; cases h
  | succ fuel' ih =>
    rw [skipBlankLinesLoop]
    simp only []
    split
    · rename_i c hpk
      split
      · rename_i hlb
        split
        · rename_i htab; exact Or.inl htab
        · have hmono := skipWhitespace_offset_mono s
          have hmore := peek_some_hasMore _ c hpk
          have hcn := consumeNewline_offset_advance _ c hpk hlb
          exact ih (consumeNewline (skipWhitespace s)) (cnt + 1) (by omega)
      · rename_i hlb
        right
        intro ch h
        rw [hpk] at h; injection h with h; subst h
        simpa using hlb
    · rename_i hpk
      right; intro ch h; rw [hpk] at h; cases h

lemma foldQuotedNewlinesLoop_inputEnd (s : ScannerState) (cnt fuel : Nat) :
    (foldQuotedNewlinesLoop s cnt fuel).1.inputEnd = s.inputEnd := by
  induction fuel generalizing s cnt with
  | zero => rfl
  | succ fuel' ih =>
    rw [foldQuotedNewlinesLoop]
    dsimp only
    split
    · split
      · split
        · rfl
        · rw [ih, consumeNewline_inputEnd, (skipWhitespace_offset_mono s).2]
      · rfl
    · rfl

lemma skipBlankLinesLoop_inputEnd (s : ScannerState) (cnt fuel ie : Nat) :
    (skipBlankLinesLoop s cnt fuel ie).2.inputEnd = s.inputEnd := by
  induction fuel generalizing s cnt with
  | zero => rfl
  | succ fuel' ih =>
    rw [skipBlankLinesLoop]
    dsimp only
    split
    · split
      · -- item 100: the gate's arm keeps the state
        split
        · rfl
        · rw [ih, consumeNewline_inputEnd, (skipWhitespace_offset_mono s).2]
      · rfl
    · rfl

/-- A flow fold lands on a character that is neither `s-white` nor a break. -/
lemma foldQuotedNewlines_landing {s s' : ScannerState} {folded : String}
    (h : foldQuotedNewlines s = .ok (folded, s')) :
    ∀ ch, s'.peek? = some ch → isWhiteSpaceBool ch = false ∧ isLineBreakBool ch = false := by
  unfold foldQuotedNewlines at h
  dsimp only at h
  split at h
  · split at h
    · simp only [pure, Except.pure] at h
      split at h <;> contradiction
    · rename_i hnotab
      have hs' : s' = skipWhitespace (skipSpaces
          (foldQuotedNewlinesLoop (consumeNewline s) 0
            (s.inputEnd - (consumeNewline s).offset + 1)).1) := by
        split at h <;>
          (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      subst hs'
      intro ch hpk
      refine ⟨skipWhitespace_peek_not_ws _ ch hpk, ?_⟩
      rw [skipWhitespace_skipSpaces] at hpk
      rcases foldQuotedNewlinesLoop_stop (consumeNewline s) 0
          (s.inputEnd - (consumeNewline s).offset + 1)
          (by rw [consumeNewline_inputEnd]; omega) with htab | hstop
      · simp only [blankLineTabUnderFloor, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at htab
        exact absurd htab.1 hnotab
      · exact hstop ch hpk
  · rename_i hcol
    have hs' : s' = skipWhitespace (skipSpaces
        (foldQuotedNewlinesLoop (consumeNewline s) 0
          (s.inputEnd - (consumeNewline s).offset + 1)).1) := by
      split at h <;>
        (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
    subst hs'
    intro ch hpk
    refine ⟨skipWhitespace_peek_not_ws _ ch hpk, ?_⟩
    rw [skipWhitespace_skipSpaces] at hpk
    rcases foldQuotedNewlinesLoop_stop (consumeNewline s) 0
        (s.inputEnd - (consumeNewline s).offset + 1)
        (by rw [consumeNewline_inputEnd]; omega) with htab | hstop
    · simp only [blankLineTabUnderFloor, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at htab
      exact absurd htab.2 hcol
    · exact hstop ch hpk

lemma foldQuotedNewlines_inputEnd {s s' : ScannerState} {folded : String}
    (h : foldQuotedNewlines s = .ok (folded, s')) : s'.inputEnd = s.inputEnd := by
  unfold foldQuotedNewlines at h
  dsimp only at h
  have hs' : ∀ (_ : True), s' = skipWhitespace (skipSpaces
      (foldQuotedNewlinesLoop (consumeNewline s) 0
        (s.inputEnd - (consumeNewline s).offset + 1)).1) → s'.inputEnd = s.inputEnd := by
    intro _ he
    rw [he, (skipWhitespace_offset_mono _).2, skipSpaces_inputEnd,
        foldQuotedNewlinesLoop_inputEnd, consumeNewline_inputEnd]
  split at h
  · split at h
    · simp only [pure, Except.pure] at h
      split at h <;> contradiction
    · exact hs' trivial (by
        split at h <;>
          (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm))
  · exact hs' trivial (by
      split at h <;>
        (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm))

/-- A block fold lands on a character that is neither `s-white` nor a break.
    `hie` is the caller's fuel bound: `skipBlankLinesLoop` is given
    `ie - offset + 1`, which covers the input when `ie` does.

    Item 100: `hgate` says the blank run was not stopped by the fold's own §6.1
    gate.  It is the caller's to supply because it is an ARITHMETIC fact about
    the floor — a gate-stopped line is under-indented, so the handler returned
    `none` there — and the indent transport that shows it lives one layer up
    (`handleBlockLineBreak_gate_false`). -/
lemma handleBlockLineBreak_landing {s s' : ScannerState} {content content' : String}
    {ci ie : Nat} (hie : s.inputEnd ≤ ie + 1)
    (hgate : blankLineTabUnderFloor
      (skipBlankLinesLoop (consumeNewline s) 0
        (ie - (consumeNewline s).offset + 1) ie).2 = false)
    (h : collectPlainScalar_handleBlockLineBreak s content ci ie = some (content', s')) :
    ∀ ch, s'.peek? = some ch → isWhiteSpaceBool ch = false ∧ isLineBreakBool ch = false := by
  unfold collectPlainScalar_handleBlockLineBreak at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hs' : s' = skipWhitespace (skipSpaces
          (skipBlankLinesLoop (consumeNewline s) 0
            (ie - (consumeNewline s).offset + 1) ie).2) := by
        split at h <;>
          (simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      subst hs'
      intro ch hpk
      refine ⟨skipWhitespace_peek_not_ws _ ch hpk, ?_⟩
      rw [skipWhitespace_skipSpaces] at hpk
      rcases skipBlankLinesLoop_stop (consumeNewline s) 0
          (ie - (consumeNewline s).offset + 1) ie
          (by rw [consumeNewline_inputEnd]; omega) with htab | hstop
      · exact absurd htab (by rw [hgate]; simp)
      · exact hstop ch hpk

lemma handleBlockLineBreak_inputEnd {s s' : ScannerState} {content content' : String}
    {ci ie : Nat}
    (h : collectPlainScalar_handleBlockLineBreak s content ci ie = some (content', s')) :
    s'.inputEnd = s.inputEnd := by
  unfold collectPlainScalar_handleBlockLineBreak at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hs' : s' = skipWhitespace (skipSpaces
          (skipBlankLinesLoop (consumeNewline s) 0
            (ie - (consumeNewline s).offset + 1) ie).2) := by
        split at h <;>
          (simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      rw [hs', (skipWhitespace_offset_mono _).2, skipSpaces_inputEnd,
          skipBlankLinesLoop_inputEnd, consumeNewline_inputEnd]

/-- All `some` branches of `collectPlainScalar_terminates?` return `content`
    unchanged: a terminating character contributes nothing to the scalar. -/
lemma terminates_content_eq (c : Char) (s : ScannerState)
    (content spaces : String) (inFlow : Bool) (r : PlainScalarResult)
    (h : collectPlainScalar_terminates? c s content spaces inFlow = some r) :
    r.content = content := by
  unfold collectPlainScalar_terminates? at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · split at h
    · dsimp only [] at h
      split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · simp at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · simp at h

end L4YAML.Proofs.ScalarCoupling

end Blanket
