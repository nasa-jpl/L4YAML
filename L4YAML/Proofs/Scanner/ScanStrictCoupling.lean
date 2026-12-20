/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Proofs.Coupling.StructureCoupling
public import L4YAML.Proofs.Scanner.ScannerCorrectness
public import L4YAML.Proofs.Scanner.FlowAdjacency
public import L4YAML.Proofs.Scanner.BlockScalarFlowGuard
public import L4YAML.Proofs.Scanner.AliasTrailingContent
public import L4YAML.Proofs.Scanner.CloseStaleExplicitKey

public meta import L4YAML.CapstoneAttr
@[expose] public section Blanket

/-!
# Scan-Strict Coupling: Full-Consumption Infrastructure

Phase A of v0.4.4. Composes the 80+ leaf coupling theorems from
CouplingBridge, ScannerCoupling, ScalarCoupling, and StructureCoupling
into top-level theorems showing that `scan` consumes all input characters.

## Main Results

- `scanNextToken_corr`: each scanNextToken step preserves ScannerSurfCorr
- `scanNextToken_none_consumed`: when scanNextToken returns none, input is consumed
- `scanLoop_full_consumption`: after scanLoop succeeds, all characters consumed
- `scan_full_consumption`: scan success implies full character consumption

## Architecture

```
chars_from_zero_toList          -- String ↔ CharsFromOffset bridge
    ↓
scanNextToken_preprocess_corr   -- skipToContent + unwind + saveKey
    ↓
scanNextToken_dispatch*_corr    -- 4 dispatch couplings composing leaf theorems
    ↓
scanNextToken_corr              -- full token step
    ↓
scanLoop_full_consumption       -- fuel induction
    ↓
scan_full_consumption           -- initial state + BOM + loop
```
-/

set_option autoImplicit false

namespace L4YAML.Proofs.ScanStrictCoupling

open L4YAML.Proofs.CloseStaleExplicitKey

open L4YAML.Surface
open L4YAML.Scanner
open L4YAML.Proofs.BlockScalarFlowGuard
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.StructureCoupling
open L4YAML.Proofs.FlowAdjacency

/-! ## §1 CharsFromOffset–toList Bridge -/

-- The initial character list matches input.toList.
-- CharsFromOffset iterates byte positions using get/next, while
-- String.toList iterates using String.Internal.toArray.
-- Both traverse valid UTF-8 and produce identical character sequences.
lemma chars_from_zero_toList (input : String) :
    CharsFromOffset input 0 input.toList :=
  CouplingBridge.chars_from_zero_toList input

/-! ## §1.5 Preservation Lemmas

Field-preservation lemmas for unwindIndentsLoop and saveSimpleKey:
offset, inputEnd, and input are unchanged by these bookkeeping operations. -/

lemma unwindIndentsLoop_offset (s : ScannerState) (col : Int) (fuel : Nat) :
    (unwindIndentsLoop s col fuel).offset = s.offset := by
  induction fuel generalizing s with
  | zero => unfold unwindIndentsLoop; rfl
  | succ n ih =>
    unfold unwindIndentsLoop; split
    · exact ih _
    · rfl

lemma unwindIndentsLoop_inputEnd (s : ScannerState) (col : Int) (fuel : Nat) :
    (unwindIndentsLoop s col fuel).inputEnd = s.inputEnd := by
  induction fuel generalizing s with
  | zero => unfold unwindIndentsLoop; rfl
  | succ n ih =>
    unfold unwindIndentsLoop; split
    · exact ih _
    · rfl

lemma unwindIndentsLoop_input (s : ScannerState) (col : Int) (fuel : Nat) :
    (unwindIndentsLoop s col fuel).input = s.input := by
  induction fuel generalizing s with
  | zero => unfold unwindIndentsLoop; rfl
  | succ n ih =>
    unfold unwindIndentsLoop; split
    · exact ih _
    · rfl

lemma saveSimpleKey_offset (s : ScannerState) :
    (saveSimpleKey s).offset = s.offset := by
  unfold saveSimpleKey
  split <;> (try split) <;> (try split) <;> rfl

lemma saveSimpleKey_inputEnd (s : ScannerState) :
    (saveSimpleKey s).inputEnd = s.inputEnd := by
  unfold saveSimpleKey
  split <;> (try split) <;> (try split) <;> rfl

lemma saveSimpleKey_input (s : ScannerState) :
    (saveSimpleKey s).input = s.input := by
  unfold saveSimpleKey
  split <;> (try split) <;> (try split) <;> rfl

lemma saveSimpleKey_peek (s : ScannerState) :
    (saveSimpleKey s).peek? = s.peek? := by
  unfold ScannerState.peek?
  simp only [saveSimpleKey_offset, saveSimpleKey_inputEnd, saveSimpleKey_input]

/-! ## §2 Dispatch Couplings

Each dispatch function processes one category of YAML tokens.
These theorems compose the leaf _corr theorems from StructureCoupling
and ScalarCoupling. -/

-- Structural dispatch: document markers and directives.
lemma scanNextToken_dispatchStructural_corr (sc : ScannerState) (sp : SurfPos) (c : Char)
    (hcorr : ScannerSurfCorr sc sp) (hpk : sc.peek? = some c) (s' : ScannerState)
    (hok : scanNextToken_dispatchStructural sc c = .ok (some s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanNextToken_dispatchStructural at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · -- item 50: the floor refuses outright (the `]`/`}` exemption is gone)
    simp at hok
  · split at hok
    · simp at hok
    · split at hok
      · have h := Except.ok.inj hok; injection h with h; subst h
        exact scanDocumentStart_corr sc sp hcorr (by
          obtain ⟨-, h0, h1, h2⟩ := atDocumentStart_decompose (sc := sc) (by simp_all)
          rw [peekAt_of_corr hcorr] at h0 h1 h2
          exact not_cr_take3 h0 h1 h2 (by decide))
      · split at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h; subst h
            exact scanDocumentEnd_corr sc sp hcorr (by
              obtain ⟨-, h0, h1, h2⟩ := atDocumentEnd_decompose (sc := sc) (by simp_all)
              rw [peekAt_of_corr hcorr] at h0 h1 h2
              exact not_cr_take3 h0 h1 h2 (by decide)) _ ‹_›
        · split at hok
          · split at hok
            · simp at hok
            · have h := Except.ok.inj hok; injection h with h; subst h
              exact scanDirective_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) _ ‹_›
          · simp at hok

-- Flow indicator dispatch: [ ] { } ,
lemma scanNextToken_dispatchFlowIndicators_corr (sc : ScannerState) (sp : SurfPos) (c : Char)
    (hcorr : ScannerSurfCorr sc sp) (hpk : sc.peek? = some c) (s' : ScannerState)
    (hok : scanNextToken_dispatchFlowIndicators sc c = .ok (some s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanNextToken_dispatchFlowIndicators at hok
  replace hok := peel_flowAdj hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · have h := Except.ok.inj hok; injection h with h; subst h
    exact scanFlowSequenceStart_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true }))
  · split at hok
    · split at hok
      · simp at hok
      · split at hok
        · simp at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h; subst h
            exact scanFlowSequenceEnd_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true }))
    · split at hok
      · have h := Except.ok.inj hok; injection h with h; subst h
        exact scanFlowMappingStart_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true }))
      · split at hok
        · split at hok
          · simp at hok
          · split at hok
            · simp at hok
            · split at hok
              · simp at hok
              · have h := Except.ok.inj hok; injection h with h; subst h
                exact scanFlowMappingEnd_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true }))
        · split at hok
          · split at hok
            · simp at hok
            · split at hok
              · simp at hok
              · have h := Except.ok.inj hok; injection h with h; subst h
                exact scanFlowEntry_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) _ ‹_›
          · simp at hok

-- Block indicator dispatch: - ? :
lemma scanNextToken_dispatchBlockIndicators_corr (sc : ScannerState) (sp : SurfPos) (c : Char)
    (hcorr : ScannerSurfCorr sc sp) (hpk : sc.peek? = some c) (s' : ScannerState)
    (hok : scanNextToken_dispatchBlockIndicators sc c = .ok (some s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanNextToken_dispatchBlockIndicators at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · split at hok
    · simp at hok
    · have h := Except.ok.inj hok; injection h with h; subst h
      exact scanBlockEntry_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) _ ‹_›
  · split at hok
    · split at hok
      · simp at hok
      · have h := Except.ok.inj hok; injection h with h; subst h
        exact scanKey_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) _ ‹_›
    · split at hok
      · split at hok
        · simp at hok
        · have h := Except.ok.inj hok; injection h with h; subst h
          exact scanValue_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) _ ‹_›
      · simp at hok

-- Content dispatch: & * ! | > " ' plain scalars.
lemma scanNextToken_dispatchContent_corr (sc : ScannerState) (sp : SurfPos) (c : Char)
    (hcorr : ScannerSurfCorr sc sp) (hpk : sc.peek? = some c) (s' : ScannerState)
    (hok : scanNextToken_dispatchContent sc c = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · -- '&': item-9e property-run guard, then the scanAnchorOrAlias bind
    split at hok
    · simp at hok
    generalize h_anch : scanAnchorOrAlias sc true = result at hok
    cases result with
    | error e => simp at hok
    | ok s_a =>
      have h := Except.ok.inj hok; subst h
      obtain ⟨sp', hcorr'⟩ := scanAnchorOrAlias_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) true s_a h_anch
      exact ⟨sp', ⟨hcorr'.chars_from, hcorr'.col_eq, hcorr'.end_eq, hcorr'.input_prefix, hcorr'.indent_cols_nonneg, hcorr'.line_col⟩⟩
  · split at hok
    · split at hok   -- item 9e: the property-run guard
      · simp at hok
      split at hok
      · simp at hok
      · -- '*': item 9h peels `validateAliasClose`, then the alias bind.
        exact scanAnchorOrAlias_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) false _ (aliasArm_scan_ok hok)
    · split at hok
      · -- '!': item-9e property-run guard, then the scanTag bind
        split at hok
        · simp at hok
        generalize h_tag : scanTag sc = result at hok
        cases result with
        | error e => simp at hok
        | ok s_t =>
          have h := Except.ok.inj hok; subst h
          exact scanTag_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) s_t h_tag
      · split at hok
        · -- '|' or '>': scanBlockScalar returns directly, under the item-9c
          -- `!inFlow` guard (peeled: `.error` cannot equal `.ok`)
          exact scanBlockScalar_corr sc sp hcorr (by
            rw [hpk]; rename_i hbs; intro hc
            simp only [Option.some.injEq] at hc; subst hc; exact absurd hbs (by decide)) (peel_blockScalarGuard hok)
        · split at hok
          · split at hok
            · simp at hok
            · have h := Except.ok.inj hok; subst h
              obtain ⟨sp', hcorr'⟩ := scanDoubleQuoted_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) ‹_›
              split
              · exact ⟨sp', ⟨hcorr'.chars_from, hcorr'.col_eq, hcorr'.end_eq, hcorr'.input_prefix, hcorr'.indent_cols_nonneg, hcorr'.line_col⟩⟩
              · exact ⟨sp', hcorr'⟩
          · split at hok
            · split at hok
              · simp at hok
              · have h := Except.ok.inj hok; subst h
                obtain ⟨sp', hcorr'⟩ := scanSingleQuoted_corr sc sp hcorr (by rw [hpk]; simp_all (config := { decide := true })) ‹_›
                split
                · exact ⟨sp', ⟨hcorr'.chars_from, hcorr'.col_eq, hcorr'.end_eq, hcorr'.input_prefix, hcorr'.indent_cols_nonneg, hcorr'.line_col⟩⟩
                · exact ⟨sp', hcorr'⟩
            · split at hok
              · -- canStartPlainScalar: scanPlainScalar returns directly
                exact scanPlainScalar_corr sc sp hcorr hok
              · simp at hok

/-! ## §3 Preprocess Coupling -/

-- scanNextToken_preprocess preserves ScannerSurfCorr on the .ok (some _) path.
/-- Item 333: the stale-register reset moves no surface datum. -/
lemma closeStaleExplicitKey_corr (s : ScannerState) (sp : SurfPos)
    (h : ScannerSurfCorr s sp) : ScannerSurfCorr (closeStaleExplicitKey s) sp := by
  rcases closeStaleExplicitKey_cases s with h_eq | ⟨_, _, h_eq⟩ <;> rw [h_eq] <;>
    exact ⟨h.chars_from, h.col_eq, h.end_eq, h.input_prefix, h.indent_cols_nonneg, h.line_col⟩

lemma scanNextToken_preprocess_corr (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) (s' : ScannerState) (c : Char)
    (hok : scanNextToken_preprocess sc = .ok (some (s', c))) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanNextToken_preprocess at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · simp at hok
  · rename_i s_content h_skip
    obtain ⟨sp1, hcorr1⟩ := skipToContentLoop_ok_corr sc sp _ s_content hcorr
        (Nat.le_refl _) h_skip
    split at hok
    · simp at hok
    · split at hok
      · split at hok
        · simp at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1; subst h2
            obtain ⟨sp2, hcorr2⟩ := unwindIndents_corr s_content sp1 hcorr1 (↑s_content.col)
            have hcorr3 : ScannerSurfCorr
                { (unwindIndents s_content ↑s_content.col) with
                  needIndentCheck := false } sp2 :=
              ⟨hcorr2.chars_from, hcorr2.col_eq, hcorr2.end_eq, hcorr2.input_prefix, hcorr2.indent_cols_nonneg, hcorr2.line_col⟩
            exact ⟨sp2, closeStaleExplicitKey_corr _ sp2 (saveSimpleKey_corr _ sp2 hcorr3)⟩
      · split at hok
        · simp at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1; subst h2
            exact ⟨sp1, closeStaleExplicitKey_corr _ sp1 (saveSimpleKey_corr _ sp1 hcorr1)⟩

-- When scanNextToken_preprocess returns .ok none, all input is consumed.
lemma scanNextToken_preprocess_none_consumed (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanNextToken_preprocess sc = .ok none) :
    ∃ sp_final : SurfPos, sp_final.chars = [] := by
  unfold scanNextToken_preprocess at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · cases hok
  · rename_i s_content h_skip
    split at hok
    · rename_i h_hasMore
      obtain ⟨sp_c, hcorr_c⟩ := skipToContentLoop_ok_corr sc sp _ s_content hcorr
        (Nat.le_refl _) h_skip
      have h_not_lt : ¬ s_content.offset < s_content.inputEnd := by
        simp [ScannerState.hasMore] at h_hasMore; omega
      exact ⟨sp_c, eof_corr s_content sp_c hcorr_c h_not_lt⟩
    · rename_i h_hasMore
      split at hok
      · split at hok
        · cases hok
        · split at hok
          · rename_i h_indent h_no_trailing h_peek_none
            exfalso; rw [closeStaleExplicitKey_peek, saveSimpleKey_peek] at h_peek_none
            unfold ScannerState.peek? at h_peek_none; dsimp only [] at h_peek_none
            unfold unwindIndents at h_peek_none
            simp only [unwindIndentsLoop_offset, unwindIndentsLoop_inputEnd,
              unwindIndentsLoop_input] at h_peek_none
            split at h_peek_none
            · cases h_peek_none
            · rename_i h_not_lt; simp [ScannerState.hasMore] at h_hasMore
              exact h_not_lt h_hasMore
          · cases hok
      · split at hok
        · cases hok
        · split at hok
          · rename_i h_no_indent h_no_trailing h_peek_none
            exfalso; rw [closeStaleExplicitKey_peek, saveSimpleKey_peek] at h_peek_none
            unfold ScannerState.peek? at h_peek_none
            split at h_peek_none
            · cases h_peek_none
            · rename_i h_not_lt; simp [ScannerState.hasMore] at h_hasMore
              exact h_not_lt h_hasMore
          · cases hok

/-! ## §4 scanNextToken Coupling -/

-- When scanNextToken returns .ok (some s'), ScannerSurfCorr is preserved.
lemma scanNextToken_corr (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) (s' : ScannerState)
    (hok : scanNextToken sc = .ok (some s')) :
    ∃ sp', ScannerSurfCorr s' sp' := by
  unfold scanNextToken at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · simp at hok
  · split at hok
    · exact absurd (Except.ok.inj hok) nofun
    · rename_i s_pre c_pre h_pre
      obtain ⟨sp_pre, hcorr_pre⟩ := scanNextToken_preprocess_corr sc sp hcorr s_pre c_pre h_pre
      have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq sc s_pre c_pre h_pre
      have hpk_ad : (if s_pre.allowDirectives then
            { s_pre with allowDirectives := false, documentEverStarted := true }
          else s_pre).peek? = some c_pre := by
        split
        · exact hpk
        · exact hpk
      -- §9.2 dangling-node check (item 133)
      split at hok
      · simp at hok
      -- §8.1 flow-value floor (item 172)
      split at hok
      · simp at hok
      split at hok
      · simp at hok
      · split at hok
        · rename_i s_str h_str
          have h := Except.ok.inj hok; injection h with h; subst h
          exact scanNextToken_dispatchStructural_corr s_pre sp_pre c_pre hcorr_pre hpk s_str h_str
        · split at hok
          · simp at hok
          · -- pending-directives check (Fix B)
            split at hok
            · simp at hok
            -- §9.2 bare-document check (item 132)
            split at hok
            · simp at hok
            · have hcorr_ad : ScannerSurfCorr
                  (if s_pre.allowDirectives then
                    { s_pre with allowDirectives := false, documentEverStarted := true }
                  else s_pre) sp_pre := by
                split
                · exact ⟨hcorr_pre.chars_from, hcorr_pre.col_eq, hcorr_pre.end_eq, hcorr_pre.input_prefix, hcorr_pre.indent_cols_nonneg, hcorr_pre.line_col⟩
                · exact hcorr_pre
              split at hok
              · rename_i s_flow h_flow
                have h := Except.ok.inj hok; injection h with h; subst h
                exact scanNextToken_dispatchFlowIndicators_corr _ sp_pre c_pre hcorr_ad hpk_ad s_flow h_flow
              · split at hok
                · simp at hok
                · split at hok
                  · rename_i s_blk h_blk
                    have h := Except.ok.inj hok; injection h with h; subst h
                    exact scanNextToken_dispatchBlockIndicators_corr _ sp_pre c_pre hcorr_ad hpk_ad s_blk h_blk
                  · -- adjacent-value check (item 47)
                    split at hok
                    · simp at hok
                    · split at hok
                      · simp at hok
                      · rename_i s_cnt h_cnt
                        have h := Except.ok.inj hok; injection h with h; subst h
                        exact scanNextToken_dispatchContent_corr _ sp_pre c_pre hcorr_ad hpk_ad s_cnt h_cnt

-- When scanNextToken returns .ok none, all input characters are consumed.
lemma scanNextToken_none_consumed (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanNextToken sc = .ok none) :
    ∃ sp_final : SurfPos, sp_final.chars = [] := by
  unfold scanNextToken at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · simp at hok
  · split at hok
    · rename_i h_pre
      exact scanNextToken_preprocess_none_consumed sc sp hcorr h_pre
    · -- §9.2 dangling-node check (item 133)
      split at hok
      · simp at hok
      -- §8.1 flow-value floor (item 172)
      split at hok
      · simp at hok
      split at hok
      · simp at hok
      · split at hok
        · exact absurd (Except.ok.inj hok) nofun
        · -- pending-directives check (Fix B)
          split at hok
          · simp at hok
          -- §9.2 bare-document check (item 132)
          split at hok
          · simp at hok
          · split at hok
            · simp at hok
            · split at hok
              · exact absurd (Except.ok.inj hok) nofun
              · split at hok
                · simp at hok
                · split at hok
                  · exact absurd (Except.ok.inj hok) nofun
                  · -- adjacent-value check (item 47)
                    split at hok
                    · simp at hok
                    · split at hok
                      · simp at hok
                      · exact absurd (Except.ok.inj hok) nofun

/-! ## §5 scanLoop Full Consumption -/

-- After scanLoop succeeds, all input characters have been consumed.
-- Proof by induction on fuel, threading ScannerSurfCorr through each
-- scanNextToken step via scanNextToken_corr, and using
-- scanNextToken_none_consumed when the loop terminates.
lemma scanLoop_full_consumption (sc : ScannerState) (sp : SurfPos) (fuel : Nat)
    (tokens : Array (Positioned YamlToken))
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanLoop sc fuel = .ok tokens) :
    ∃ sp_final : SurfPos, sp_final.chars = [] := by
  induction fuel generalizing sc sp tokens with
  | zero => simp [scanLoop] at hok
  | succ fuel' ih =>
    simp only [scanLoop] at hok
    split at hok
    · -- scanNextToken = .error → contradicts .ok
      simp at hok
    · -- scanNextToken = .ok none → EOF
      rename_i h_none
      -- Final validation: flowLevel, directives checks
      split at hok <;> try (simp at hok; done)
      split at hok <;> try (simp at hok; done)
      -- Past validation, scanner reached EOF
      exact scanNextToken_none_consumed sc sp hcorr h_none
    · -- scanNextToken = .ok (some s') → recurse
      rename_i s_next h_next
      obtain ⟨sp', hcorr'⟩ := scanNextToken_corr sc sp hcorr s_next h_next
      exact ih s_next sp' tokens hcorr' hok

/-! ## §6 scan Full Consumption -/

-- Full consumption: when `scan` succeeds, all input characters are consumed.
-- Proof: establish ScannerSurfCorr for the initial state (mk' + emit + BOM),
-- then apply scanLoop_full_consumption.
@[capstone]
theorem scan_full_consumption (input : String)
    (tokens : Array (Positioned YamlToken))
    (h : scan input = .ok tokens) :
    ∃ sp_final : SurfPos, sp_final.chars = [] := by
  unfold scan at h
  simp only [] at h
  -- Establish ScannerSurfCorr for initial state
  have h_chars := chars_from_zero_toList input
  have h_init := initial_corr input input.toList h_chars
  have h_emit : ScannerSurfCorr ((ScannerState.mk' input).emit .streamStart)
      ⟨input.toList, 0⟩ :=
    ⟨h_init.chars_from, h_init.col_eq, h_init.end_eq, h_init.input_prefix, h_init.indent_cols_nonneg, h_init.line_col⟩
  -- BOM handling preserves ScannerSurfCorr
  have h_bom : ∃ sp, ScannerSurfCorr
      (match (ScannerState.mk' input |>.emit .streamStart).peek? with
       | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
       | _ => ScannerState.mk' input |>.emit .streamStart) sp := by
    split
    · rename_i h_peek
      have h_more := peek_some_hasMore _ _ h_peek
      obtain ⟨rest, h_chars⟩ := peek_some_chars _ _ '\uFEFF' h_emit h_peek
      have h_chars' : input.toList = '\uFEFF' :: rest := h_chars
      exact (consumeBOM_corr _ rest (by rw [← h_chars']; exact h_emit) h_more h_chars').imp
        fun _ h => h.1
    · exact ⟨_, h_emit⟩
  obtain ⟨sp_bom, h_bom⟩ := h_bom
  exact scanLoop_full_consumption _ sp_bom _ tokens h_bom h

/-! ## §6 Fix-B helpers: `directivesPresent` tracking (grammar-completeness Phase 1)

The pendingDirective↔scanner coupling in `StreamAccum` needs to know how
`directivesPresent` flows through the scan pipeline:
- preprocessing preserves it (`preprocess_some_directivesPresent`);
- `scanDirective` always sets it (`scanDirective_directivesPresent`);
- a successful `scanDocumentEnd` implies it was clear
  (`scanDocumentEnd_ok_directivesPresent`) and clears it in the result;
- `scanDocumentStart` clears it.

Mirrors the `_preserves_flowLevel` family in `ScannerCorrectness`. -/

lemma emit_dp (s : ScannerState) (tok : YamlToken) :
    (s.emit tok).directivesPresent = s.directivesPresent := by
  unfold ScannerState.emit; rfl

lemma consumeNewline_dp (s : ScannerState) :
    (consumeNewline s).directivesPresent = s.directivesPresent := by
  unfold consumeNewline
  split
  · exact advance_dp s
  · dsimp only []
    split
    · exact advance_dp s
    · exact advance_dp s
  · rfl

lemma skipSpaces_dp (s : ScannerState) :
    (skipSpaces s).directivesPresent = s.directivesPresent := by
  unfold skipSpaces
  generalize s.inputEnd - s.offset = fuel
  induction fuel generalizing s with
  | zero => unfold skipSpacesLoop; rfl
  | succ fuel' IH =>
    unfold skipSpacesLoop; split
    · rw [IH, advance_dp]
    · rfl

lemma skipWhitespace_dp (s : ScannerState) :
    (skipWhitespace s).directivesPresent = s.directivesPresent := by
  unfold skipWhitespace
  generalize s.inputEnd - s.offset = fuel
  induction fuel generalizing s with
  | zero => unfold skipWhitespaceLoop; rfl
  | succ fuel' IH =>
    unfold skipWhitespaceLoop; split
    · split
      · rw [IH, advance_dp]
      · rfl
    · rfl

lemma collectCommentTextLoop_dp (s : ScannerState) (text : String) (fuel : Nat) :
    (collectCommentTextLoop s text fuel).2.directivesPresent = s.directivesPresent := by
  induction fuel generalizing s text with
  | zero => unfold collectCommentTextLoop; rfl
  | succ fuel' IH =>
    unfold collectCommentTextLoop; split
    · split
      · rfl
      · rw [IH, advance_dp]
    · rfl

lemma skipToEndOfLineLoop_dp (s : ScannerState) (fuel : Nat) :
    (skipToEndOfLineLoop s fuel).directivesPresent = s.directivesPresent := by
  induction fuel generalizing s with
  | zero => unfold skipToEndOfLineLoop; rfl
  | succ fuel' IH =>
    unfold skipToEndOfLineLoop; split
    · split
      · rfl
      · rw [IH, advance_dp]
    · rfl

lemma skipToEndOfLine_dp (s : ScannerState) :
    (skipToEndOfLine s).directivesPresent = s.directivesPresent := by
  unfold skipToEndOfLine; exact skipToEndOfLineLoop_dp s _

lemma unwindIndentsLoop_dp (s : ScannerState) (col : Int) (fuel : Nat) :
    (unwindIndentsLoop s col fuel).directivesPresent = s.directivesPresent := by
  induction fuel generalizing s with
  | zero => unfold unwindIndentsLoop; rfl
  | succ fuel' ih =>
    unfold unwindIndentsLoop
    split
    · rw [ih]; exact emit_dp s .blockEnd
    · rfl

lemma unwindIndents_dp (s : ScannerState) (col : Int) :
    (unwindIndents s col).directivesPresent = s.directivesPresent := by
  unfold unwindIndents
  exact unwindIndentsLoop_dp s col s.indents.size

lemma saveSimpleKey_dp (s : ScannerState) :
    (saveSimpleKey s).directivesPresent = s.directivesPresent := by
  unfold saveSimpleKey
  split <;> (try rfl)
  split <;> rfl

lemma skipToContentWs_dp (s : ScannerState) (s' : ScannerState)
    (h : skipToContentWs s = .ok s') :
    s'.directivesPresent = s.directivesPresent := by
  unfold skipToContentWs at h
  split at h
  · simp only [] at h
    split at h
    · split at h
      · split at h
        · simp at h; rw [← h, skipWhitespace_dp, skipSpaces_dp]
        · split at h
          · simp at h; rw [← h, skipWhitespace_dp, skipSpaces_dp]
          · split at h
            · simp at h; rw [← h, skipWhitespace_dp, skipSpaces_dp]
            · simp at h
        · simp at h; rw [← h, skipWhitespace_dp, skipSpaces_dp]
      · simp at h; rw [← h, skipSpaces_dp]
    · simp at h; rw [← h, skipWhitespace_dp, skipSpaces_dp]
  · simp at h; rw [← h, skipWhitespace_dp]

lemma skipToContentComment_dp (s : ScannerState) :
    (skipToContentComment s).directivesPresent = s.directivesPresent := by
  unfold skipToContentComment
  split
  · simp only []
    split
    · split
      · simp only []
        rw [collectCommentTextLoop_dp, advance_dp]
      · rfl
    · split
      · simp only []
        rw [collectCommentTextLoop_dp, advance_dp]
      · rfl
  · rfl

lemma skipToContentLoop_dp (s : ScannerState) (s' : ScannerState) (fuel : Nat)
    (h : skipToContentLoop s fuel = .ok s') :
    s'.directivesPresent = s.directivesPresent := by
  induction fuel generalizing s with
  | zero =>
    unfold skipToContentLoop at h
    simp at h; rw [← h]
  | succ fuel' IH =>
    unfold skipToContentLoop at h
    split at h
    · simp at h
    · rename_i s1 hws
      simp only [] at h
      split at h
      · rename_i c hpeek
        split at h
        · split at h
          · have ih := IH _ h
            rw [ih, consumeNewline_dp, skipToContentComment_dp]
            exact skipToContentWs_dp s s1 hws
          · have ih := IH _ h
            rw [ih, consumeNewline_dp, skipToContentComment_dp]
            exact skipToContentWs_dp s s1 hws
        · simp at h; rw [← h, skipToContentComment_dp]
          exact skipToContentWs_dp s s1 hws
      · simp at h; rw [← h, skipToContentComment_dp]
        exact skipToContentWs_dp s s1 hws

lemma skipToContent_dp (s : ScannerState) (s' : ScannerState)
    (h : skipToContent s = .ok s') :
    s'.directivesPresent = s.directivesPresent := by
  unfold skipToContent at h
  exact skipToContentLoop_dp s s' _ h

/-- Preprocessing preserves `directivesPresent`. -/
lemma preprocess_some_directivesPresent {sc s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.directivesPresent = sc.directivesPresent := by
  unfold scanNextToken_preprocess at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i s1 hskip
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, _⟩ := h
            rw [← h1, closeStaleExplicitKey_directivesPresent, saveSimpleKey_dp, unwindIndents_dp]
            exact skipToContent_dp sc s1 hskip
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, _⟩ := h
            rw [← h1, closeStaleExplicitKey_directivesPresent, saveSimpleKey_dp]
            exact skipToContent_dp sc s1 hskip

/-- `scanYamlDirective` always sets `directivesPresent`. -/
lemma scanYamlDirective_directivesPresent {s s_ws s' : ScannerState} {sp : YamlPos}
    (h : scanYamlDirective s s_ws sp = .ok s') : s'.directivesPresent = true := by
  unfold scanYamlDirective at h
  simp only [bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; rfl)
    | simp at h

/-- `scanTagDirective` always sets `directivesPresent`. -/
lemma scanTagDirective_directivesPresent {s s_ws s' : ScannerState} {sp : YamlPos}
    (h : scanTagDirective s s_ws sp = .ok s') : s'.directivesPresent = true := by
  unfold scanTagDirective at h
  simp only [bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; rfl)
    | simp at h

/-- `scanDirective` always sets `directivesPresent` (Fix B: including the
    reserved-directive branch). -/
lemma scanDirective_directivesPresent {s s' : ScannerState}
    (h : scanDirective s = .ok s') : s'.directivesPresent = true := by
  unfold scanDirective at h
  split at h
  · simp at h
  · dsimp only [] at h
    split at h
    · -- YAML
      split at h
      · rename_i s_y h_y
        simp only [Except.ok.injEq] at h; subst h
        show (skipToEndOfLine s_y).directivesPresent = true
        rw [skipToEndOfLine_dp]
        exact scanYamlDirective_directivesPresent h_y
      · simp at h
    · split at h
      · -- TAG
        split at h
        · rename_i s_t h_t
          simp only [Except.ok.injEq] at h; subst h
          show (skipToEndOfLine s_t).directivesPresent = true
          rw [skipToEndOfLine_dp]
          exact scanTagDirective_directivesPresent h_t
        · simp at h
      · -- reserved: the record update sets the flag directly
        simp only [Except.ok.injEq] at h; subst h
        rfl

/-- A successful `scanDocumentEnd` implies no directives were pending
    (Fix B: the guard is a bare `directivesPresent` check). -/
lemma scanDocumentEnd_ok_directivesPresent {s s' : ScannerState}
    (h : scanDocumentEnd s = .ok s') : s.directivesPresent = false := by
  cases hdp : s.directivesPresent with
  | false => rfl
  | true =>
    exfalso
    unfold scanDocumentEnd at h
    rw [hdp] at h
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- `scanDocumentEnd` clears `directivesPresent` in its result. -/
lemma scanDocumentEnd_result_dp {s s' : ScannerState}
    (h : scanDocumentEnd s = .ok s') : s'.directivesPresent = false := by
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; rfl)
    | simp at h

/-- `scanDocumentStart` clears `directivesPresent`. -/
lemma scanDocumentStart_dp (s : ScannerState) :
    (scanDocumentStart s).directivesPresent = false := by
  unfold scanDocumentStart; rfl

/-- Snoc a final element onto a `GPlus` chain. -/
lemma GPlus_snoc {P : SurfPos → SurfPos → Prop} {a b c : SurfPos}
    (h : GPlus P a b) (hlast : P b c) : GPlus P a c := by
  cases h with
  | mk m _ hfirst hrest =>
    exact GPlus.mk a m c hfirst
      (GStar_trans hrest (GStar.cons _ _ _ hlast (GStar.nil _)))


/-! ## §7 `seenYamlDirective` through a directive step (item 675)

The `%YAML` guard of `scanYamlDirective` read as a fact about the flag: a `%YAML` step leaves from the
flag down and raises it; any other directive step and the preprocess keep it.  Mirrors §6. -/

lemma advance_sy (s : ScannerState) : s.advance.seenYamlDirective = s.seenYamlDirective := by
  unfold ScannerState.advance; split
  · dsimp only []; split
    · rfl
    · split <;> rfl
  · rfl

lemma emit_sy (s : ScannerState) (tok : YamlToken) :
    (s.emit tok).seenYamlDirective = s.seenYamlDirective := by
  unfold ScannerState.emit; rfl

lemma consumeNewline_sy (s : ScannerState) :
    (consumeNewline s).seenYamlDirective = s.seenYamlDirective := by
  unfold consumeNewline
  split
  · exact advance_sy s
  · dsimp only []
    split
    · exact advance_sy s
    · exact advance_sy s
  · rfl

lemma skipSpaces_sy (s : ScannerState) :
    (skipSpaces s).seenYamlDirective = s.seenYamlDirective := by
  unfold skipSpaces
  generalize s.inputEnd - s.offset = fuel
  induction fuel generalizing s with
  | zero => unfold skipSpacesLoop; rfl
  | succ fuel' IH =>
    unfold skipSpacesLoop; split
    · rw [IH, advance_sy]
    · rfl

lemma skipWhitespace_sy (s : ScannerState) :
    (skipWhitespace s).seenYamlDirective = s.seenYamlDirective := by
  unfold skipWhitespace
  generalize s.inputEnd - s.offset = fuel
  induction fuel generalizing s with
  | zero => unfold skipWhitespaceLoop; rfl
  | succ fuel' IH =>
    unfold skipWhitespaceLoop; split
    · split
      · rw [IH, advance_sy]
      · rfl
    · rfl

lemma collectCommentTextLoop_sy (s : ScannerState) (text : String) (fuel : Nat) :
    (collectCommentTextLoop s text fuel).2.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s text with
  | zero => unfold collectCommentTextLoop; rfl
  | succ fuel' IH =>
    unfold collectCommentTextLoop; split
    · split
      · rfl
      · rw [IH, advance_sy]
    · rfl

lemma skipToEndOfLineLoop_sy (s : ScannerState) (fuel : Nat) :
    (skipToEndOfLineLoop s fuel).seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s with
  | zero => unfold skipToEndOfLineLoop; rfl
  | succ fuel' IH =>
    unfold skipToEndOfLineLoop; split
    · split
      · rfl
      · rw [IH, advance_sy]
    · rfl

lemma skipToEndOfLine_sy (s : ScannerState) :
    (skipToEndOfLine s).seenYamlDirective = s.seenYamlDirective := by
  unfold skipToEndOfLine; exact skipToEndOfLineLoop_sy s _

lemma unwindIndentsLoop_sy (s : ScannerState) (col : Int) (fuel : Nat) :
    (unwindIndentsLoop s col fuel).seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s with
  | zero => unfold unwindIndentsLoop; rfl
  | succ fuel' ih =>
    unfold unwindIndentsLoop
    split
    · rw [ih]; exact emit_sy s .blockEnd
    · rfl

lemma unwindIndents_sy (s : ScannerState) (col : Int) :
    (unwindIndents s col).seenYamlDirective = s.seenYamlDirective := by
  unfold unwindIndents
  exact unwindIndentsLoop_sy s col s.indents.size

lemma saveSimpleKey_sy (s : ScannerState) :
    (saveSimpleKey s).seenYamlDirective = s.seenYamlDirective := by
  unfold saveSimpleKey
  split <;> (try rfl)
  split <;> rfl

lemma skipToContentWs_sy (s : ScannerState) (s' : ScannerState)
    (h : skipToContentWs s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold skipToContentWs at h
  split at h
  · simp only [] at h
    split at h
    · split at h
      · split at h
        · simp at h; rw [← h, skipWhitespace_sy, skipSpaces_sy]
        · split at h
          · simp at h; rw [← h, skipWhitespace_sy, skipSpaces_sy]
          · split at h
            · simp at h; rw [← h, skipWhitespace_sy, skipSpaces_sy]
            · simp at h
        · simp at h; rw [← h, skipWhitespace_sy, skipSpaces_sy]
      · simp at h; rw [← h, skipSpaces_sy]
    · simp at h; rw [← h, skipWhitespace_sy, skipSpaces_sy]
  · simp at h; rw [← h, skipWhitespace_sy]

lemma skipToContentComment_sy (s : ScannerState) :
    (skipToContentComment s).seenYamlDirective = s.seenYamlDirective := by
  unfold skipToContentComment
  split
  · simp only []
    split
    · split
      · simp only []
        rw [collectCommentTextLoop_sy, advance_sy]
      · rfl
    · split
      · simp only []
        rw [collectCommentTextLoop_sy, advance_sy]
      · rfl
  · rfl

lemma skipToContentLoop_sy (s : ScannerState) (s' : ScannerState) (fuel : Nat)
    (h : skipToContentLoop s fuel = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s with
  | zero =>
    unfold skipToContentLoop at h
    simp at h; rw [← h]
  | succ fuel' IH =>
    unfold skipToContentLoop at h
    split at h
    · simp at h
    · rename_i s1 hws
      simp only [] at h
      split at h
      · rename_i c hpeek
        split at h
        · split at h
          · have ih := IH _ h
            rw [ih, consumeNewline_sy, skipToContentComment_sy]
            exact skipToContentWs_sy s s1 hws
          · have ih := IH _ h
            rw [ih, consumeNewline_sy, skipToContentComment_sy]
            exact skipToContentWs_sy s s1 hws
        · simp at h; rw [← h, skipToContentComment_sy]
          exact skipToContentWs_sy s s1 hws
      · simp at h; rw [← h, skipToContentComment_sy]
        exact skipToContentWs_sy s s1 hws

lemma skipToContent_sy (s : ScannerState) (s' : ScannerState)
    (h : skipToContent s = .ok s') :
    s'.seenYamlDirective = s.seenYamlDirective := by
  unfold skipToContent at h
  exact skipToContentLoop_sy s s' _ h

/-- Preprocessing preserves `seenYamlDirective`. -/
lemma preprocess_some_seenYamlDirective {sc s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.seenYamlDirective = sc.seenYamlDirective := by
  unfold scanNextToken_preprocess at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i s1 hskip
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, _⟩ := h
            rw [← h1, closeStaleExplicitKey_seenYamlDirective, saveSimpleKey_sy, unwindIndents_sy]
            exact skipToContent_sy sc s1 hskip
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, _⟩ := h
            rw [← h1, closeStaleExplicitKey_seenYamlDirective, saveSimpleKey_sy]
            exact skipToContent_sy sc s1 hskip

lemma collectDirectiveNameLoop_sy (s : ScannerState) (name : String) (fuel : Nat) :
    (collectDirectiveNameLoop s name fuel).2.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s name with
  | zero => unfold collectDirectiveNameLoop; rfl
  | succ fuel' IH =>
    unfold collectDirectiveNameLoop; split
    · split
      · rw [IH, advance_sy]
      · rfl
    · rfl

lemma collectTagHandleDirectiveLoop_sy (s : ScannerState) (h : String) (fuel : Nat) :
    (collectTagHandleDirectiveLoop s h fuel).2.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s h with
  | zero => unfold collectTagHandleDirectiveLoop; rfl
  | succ fuel' IH =>
    unfold collectTagHandleDirectiveLoop; split
    · split
      · rw [IH, advance_sy]
      · rfl
    · rfl

lemma collectTagPrefixLoop_sy (s : ScannerState) (pfx : String) (fuel : Nat) :
    (collectTagPrefixLoop s pfx fuel).2.seenYamlDirective = s.seenYamlDirective := by
  induction fuel generalizing s pfx with
  | zero => unfold collectTagPrefixLoop; rfl
  | succ fuel' IH =>
    unfold collectTagPrefixLoop; split
    · split
      · rw [IH, advance_sy]
      · rfl
    · rfl

/-- A successful `scanYamlDirective` left from the flag down and raises it. -/
lemma scanYamlDirective_seenYamlDirective {s s_ws s' : ScannerState} {sp : YamlPos}
    (h : scanYamlDirective s s_ws sp = .ok s') :
    s.seenYamlDirective = false ∧ s'.seenYamlDirective = true := by
  cases hs : s.seenYamlDirective with
  | true =>
    exfalso
    unfold scanYamlDirective at h
    rw [hs] at h
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
    refine ⟨rfl, ?_⟩
    unfold scanYamlDirective at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | (simp only [Except.ok.injEq] at h; subst h; rfl)
      | simp at h

/-- A successful `scanTagDirective` keeps the flag of the state its handle was read from. -/
lemma scanTagDirective_seenYamlDirective {s s_ws s' : ScannerState} {sp : YamlPos}
    (h : scanTagDirective s s_ws sp = .ok s') : s'.seenYamlDirective = s_ws.seenYamlDirective := by
  unfold scanTagDirective at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h
       show (skipWhitespace _).seenYamlDirective = _
       rw [skipWhitespace_sy, collectTagPrefixLoop_sy, skipWhitespace_sy, collectTagHandleDirectiveLoop_sy])
    | simp at h

/-- **The flag across one directive step**, by the directive's name as the scanner reads it: `YAML`
leaves from the flag down and raises it; any other name keeps it. -/
lemma scanDirective_seenYamlDirective {s s' : ScannerState} (h : scanDirective s = .ok s') :
    ((collectDirectiveNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1 = "YAML" →
        s.seenYamlDirective = false ∧ s'.seenYamlDirective = true) ∧
      ((collectDirectiveNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1 ≠ "YAML" →
        s'.seenYamlDirective = s.seenYamlDirective) := by
  unfold scanDirective at h
  split at h
  · simp at h
  · dsimp only [] at h
    split at h
    · rename_i hname
      have hname' := eq_of_beq hname
      refine ⟨fun _ => ?_, fun hne => absurd hname' hne⟩
      split at h
      · rename_i s_y h_y
        simp only [Except.ok.injEq] at h; subst h
        obtain ⟨h1, h2⟩ := scanYamlDirective_seenYamlDirective h_y
        exact ⟨h1, by rw [skipToEndOfLine_sy]; exact h2⟩
      · simp at h
    · rename_i hname
      have hname' : (collectDirectiveNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1 ≠ "YAML" :=
        fun he => hname (by rw [he]; rfl)
      refine ⟨fun he => absurd he hname', fun _ => ?_⟩
      split at h
      · split at h
        · rename_i s_t h_t
          simp only [Except.ok.injEq] at h; subst h
          rw [skipToEndOfLine_sy, scanTagDirective_seenYamlDirective h_t, skipWhitespace_sy,
            collectDirectiveNameLoop_sy, advance_sy]
        · simp at h
      · simp only [Except.ok.injEq] at h; subst h
        show (skipToEndOfLine _).seenYamlDirective = _
        rw [skipToEndOfLine_sy, skipWhitespace_sy, collectDirectiveNameLoop_sy, advance_sy]


end L4YAML.Proofs.ScanStrictCoupling

end Blanket
