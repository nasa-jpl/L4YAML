/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
public import L4YAML.Proofs.Serialization.TraceOf.Leaves

/-!
# Where the scanner's block scalar stops

`scanBlockScalar`'s success leaves the cursor at a `BlockScalarStopAt` position: the end of input,
or a line of spaces and then a character that is neither white nor a break.  This is the
scanner's side of `BlockScalarEnd`, the premise of `TBlockNode.blockLiteral` / `.blockFolded`.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.ScalarProduction

public section

lemma BlockScalarStopAt.of_nil {s : SurfPos} (h : s.chars = []) : BlockScalarStopAt s := by
  simp [BlockScalarStopAt, h]

/-- A run of spaces, then a character that is not a space, a tab or a break. -/
lemma BlockScalarStopAt.of_run {s : SurfPos} {j : Nat} {c : Char} {rest : List Char}
    (h : s.chars = List.replicate j ' ' ++ c :: rest) (hs : c ≠ ' ') (ht : c ≠ '\t')
    (hb : isLineBreakBool c = false) : BlockScalarStopAt s := by
  have hd : ∀ j, (List.replicate j ' ' ++ c :: rest).dropWhile (· == ' ') = c :: rest := by
    intro j
    induction j with
    | zero => simp [hs]
    | succ k ih => simpa [List.replicate_succ] using ih
  have hd := hd j
  simp [BlockScalarStopAt, h, hd, ht, hb]

/-- What `collectBlockScalarLoop`'s stop reads, before the scanner's tab gate. -/
def LoopStop (s : SurfPos) : Prop :=
  s.chars = [] ∨ ∃ j c rest, s.chars = List.replicate j ' ' ++ c :: rest ∧ c ≠ ' ' ∧
    isLineBreakBool c = false

lemma collectBlockScalarLoop_stop (sc : ScannerState) (sp : SurfPos)
    (rawContent : String) (fuel : Nat) (contentIndent inputEnd : Nat)
    (hcorr : ScannerSurfCorr sc sp)
    (h_fuel : fuel ≥ inputEnd - sc.offset + 1) (h_ie : sc.inputEnd ≤ inputEnd) :
    ∃ sp', ScannerSurfCorr
        (collectBlockScalarLoop sc rawContent fuel contentIndent inputEnd).2 sp' ∧
      LoopStop sp' := by
  induction fuel generalizing sc sp rawContent with
  | zero => omega
  | succ fuel' ih =>
    unfold collectBlockScalarLoop
    dsimp only []
    split
    · rename_i hbdry
      have hpeekb : sc.peek? = some '-' ∨ sc.peek? = some '.' :=
        atDocumentBoundary_peek sc (Bool.and_eq_true_iff.mp hbdry).2
      refine ⟨sp, hcorr, .inr ?_⟩
      rcases hpeekb with hpk | hpk
      · obtain ⟨rest, h⟩ := peek_some_sp hcorr hpk
        exact ⟨0, '-', rest, by rw [h]; simp, by decide, by decide⟩
      · obtain ⟨rest, h⟩ := peek_some_sp hcorr hpk
        exact ⟨0, '.', rest, by rw [h]; simp, by decide, by decide⟩
    · obtain ⟨sp_spaces, h_sindent, hcorr_spaces⟩ :=
        consumeExactSpaces_sindent_partial sc sp contentIndent hcorr
      have hle : (consumeExactSpaces sc contentIndent).1 ≤ contentIndent :=
        consumeExactSpaces_fst_le sc contentIndent
      have ho1 := consumeExactSpaces_offset_ge sc contentIndent
      have hie1 := consumeExactSpaces_inputEnd sc contentIndent
      split
      · rename_i hpeek
        exact ⟨sp_spaces, hcorr_spaces, .inl (peek_none_chars_nil hcorr_spaces hpeek)⟩
      · rename_i c hpeek
        obtain ⟨rest, hsp_eq⟩ := peek_some_sp hcorr_spaces hpeek
        have hchars : sp.chars =
            List.replicate (consumeExactSpaces sc contentIndent).1 ' ' ++ c :: rest := by
          rw [L4YAML.Proofs.LandingTab.sindent_chars h_sindent, hsp_eq]
        split
        · rename_i hlb
          obtain ⟨sp_nl, -, hcorr_nl⟩ :=
            consumeNewline_sbreak_corr _ sp_spaces c hcorr_spaces hpeek hlb
          have hmore := peek_some_has_more hpeek
          have ho2 := consumeNewline_offset_advance _ c hpeek hlb
          have ho2a := ho2.1
          have hmore1 : (consumeExactSpaces sc contentIndent).2.offset < sc.inputEnd := by
            rw [← hie1]; exact hmore
          exact ih _ sp_nl _ hcorr_nl (by omega) (by rw [ho2.2, hie1]; exact h_ie)
        · rename_i hne_lb
          have hlb_f : isLineBreakBool c = false := by
            cases h : isLineBreakBool c with
            | false => rfl
            | true => exact absurd h hne_lb
          split
          · rename_i h_under
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h_under
            exact ⟨sp, hcorr, .inr ⟨_, c, rest, hchars, fun hceq =>
              consumeExactSpaces_partial_stop sc contentIndent h_under.1 (hceq ▸ hpeek), hlb_f⟩⟩
          · by_cases hnb : (isPrintableBool c && c != '\uFEFF') = true
            · have hpr : isPrintableBool c = true := (Bool.and_eq_true_iff.mp hnb).1
              have hbom : (c == '\uFEFF') = false := by
                have h2 := (Bool.and_eq_true_iff.mp hnb).2
                cases h : (c == '\uFEFF') with
                | false => rfl
                | true => rw [bne, h] at h2; exact absurd h2 (by decide)
              obtain ⟨sp_content, -, hcorr_content⟩ :=
                collectLineContentLoop_gplus_prod _ sp_spaces c ""
                  (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1)
                  hcorr_spaces hpeek hne_lb hpr hbom (by omega)
              split
              · rename_i c' hpeek'
                split
                · rename_i hlb'
                  obtain ⟨sp_nl', -, hcorr_nl'⟩ :=
                    consumeNewline_sbreak_corr _ sp_content c' hcorr_content hpeek' hlb'
                  have ho3 := collectLineContentLoop_offset_ge
                    (consumeExactSpaces sc contentIndent).2 ""
                    (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1)
                  have hie3 := collectLineContentLoop_inputEnd
                    (consumeExactSpaces sc contentIndent).2 ""
                    (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1)
                  have hmore' := peek_some_has_more hpeek'
                  have ho4 := consumeNewline_offset_advance _ c' hpeek' hlb'
                  have ho4a := ho4.1
                  have hmore3 : (collectLineContentLoop (consumeExactSpaces sc contentIndent).2 ""
                      (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1)).2.offset
                        < sc.inputEnd := by
                    rw [← hie1, ← hie3]; exact hmore'
                  exact ih _ sp_nl' _ hcorr_nl' (by omega) (by rw [ho4.2, hie3, hie1]; exact h_ie)
                · rename_i hlb'
                  have hne_fst := collectLineContentLoop_fst_nonempty
                    (consumeExactSpaces sc contentIndent).2 c ""
                    (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1) hpeek
                    hne_lb hpr hbom (by omega)
                  simp only [hne_fst, Bool.false_eq_true, ↓reduceIte]
                  have hstop := collectLineContentLoop_stop_char (B := inputEnd)
                    (consumeExactSpaces sc contentIndent).2 ""
                    (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1)
                    (Nat.le_refl _)
                    (by rw [consumeExactSpaces_inputEnd]; exact h_ie) hpeek'
                  obtain ⟨rest', hsp_eq'⟩ := peek_some_sp hcorr_content hpeek'
                  refine ⟨sp_content, hcorr_content, .inr ⟨0, c', rest', by rw [hsp_eq']; simp, ?_,
                    by simpa using hlb'⟩⟩
                  rintro rfl
                  simp [hlb'] at hstop
                  revert hstop; decide
              · rename_i hpeek'
                exact ⟨sp_content, hcorr_content, .inl (peek_none_chars_nil hcorr_content hpeek')⟩
            · have hcond : (isLineBreakBool c || !isPrintableBool c || c == '\uFEFF') = true := by
                cases hp : isPrintableBool c with
                | false => simp
                | true =>
                  cases hb : (c == '\uFEFF') with
                  | true => simp
                  | false => exact absurd (by simp [hp, bne, hb]) hnb
              have hloop : collectLineContentLoop (consumeExactSpaces sc contentIndent).2 ""
                  (inputEnd - (consumeExactSpaces sc contentIndent).2.offset + 1)
                  = ("", (consumeExactSpaces sc contentIndent).2) := by
                unfold collectLineContentLoop
                simp only [hpeek, hcond, ↓reduceIte]
              rw [hloop]
              simp only [hpeek, hlb_f, Bool.false_eq_true, ↓reduceIte, String.isEmpty_iff]
              refine ⟨sp, hcorr, .inr ⟨_, c, rest, hchars, ?_, hlb_f⟩⟩
              rintro rfl
              exact hnb (by decide)

/-- The loop's stop behind the scanner's tab gate. -/
lemma BlockScalarStopAt.of_stop {s : SurfPos} (h : LoopStop s) (ht : ¬ BlockScalarTabStop s) :
    BlockScalarStopAt s := by
  rcases h with h | ⟨j, c, rest, h, hs, hb⟩
  · exact .of_nil h
  · exact .of_run h hs (fun hc => ht ⟨j, rest, hc ▸ h⟩) hb

lemma scanBlockScalarBody_stop
    (sc_orig sc_after_nl : ScannerState) (sp : SurfPos)
    (chomp : ChompStyle) (explicitOffset : Option Nat)
    (isLiteral : Bool) (startPos : YamlPos) {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc_after_nl sp)
    (h_ie : sc_after_nl.inputEnd ≤ sc_orig.inputEnd)
    (hok : scanBlockScalarBody sc_orig sc_after_nl chomp explicitOffset isLiteral startPos
           = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ BlockScalarStopAt sp' := by
  have L : ∀ ci, ∃ sp', ScannerSurfCorr (collectBlockScalarLoop sc_after_nl ""
      (sc_orig.inputEnd - sc_after_nl.offset + 1) ci sc_orig.inputEnd).2 sp' ∧ LoopStop sp' :=
    fun ci => collectBlockScalarLoop_stop sc_after_nl sp "" _ ci sc_orig.inputEnd hcorr
      (Nat.le_refl _) h_ie
  unfold scanBlockScalarBody at hok
  dsimp only [] at hok
  cases hoff_eq : explicitOffset with
  | some d =>
    rw [hoff_eq] at hok
    obtain ⟨sp_loop, hc, hstop⟩ := L (max 0 (sc_orig.currentIndent + (↑d : Int))).toNat
    dsimp only [] at hok
    split at hok
    · cases hok
    rename_i h_gate
    have h := Except.ok.inj hok; subst h
    exact ⟨sp_loop, ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix,
      hc.indent_cols_nonneg, hc.line_col⟩, .of_stop hstop (not_blockScalarTabStop_of_gate hc h_gate)⟩
  | none =>
    rw [hoff_eq] at hok
    generalize h_auto : autoDetectBlockScalarIndent sc_after_nl
      (max 0 (sc_orig.currentIndent + 1)).toNat sc_orig.inputEnd = auto_res at hok
    obtain ⟨ci, err⟩ := auto_res
    simp only [] at h_auto hok
    cases h_err : err with
    | some e =>
      simp only [h_err] at hok
      cases hok
    | none =>
      simp only [h_err] at hok
      obtain ⟨sp_loop, hc, hstop⟩ := L ci
      split at hok
      · cases hok
      · rename_i h_gate
        have h := Except.ok.inj hok; subst h
        exact ⟨sp_loop, ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix,
          hc.indent_cols_nonneg, hc.line_col⟩,
          .of_stop hstop (not_blockScalarTabStop_of_gate hc h_gate)⟩

/-- `scanBlockScalar`'s success ends at a stop of its loop that is not tab-led. -/
lemma scanBlockScalar_stop {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp)
    (hchar : sc.peek? = some '|' ∨ sc.peek? = some '>')
    (hok : scanBlockScalar sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ BlockScalarStopAt sp' := by
  unfold scanBlockScalar at hok
  dsimp only [] at hok
  obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc sp hcorr
    (by intro hcr; simp_all <;> subst_vars <;> simp_all (config := { decide := true }))
  obtain ⟨sp_hdr, -, hcorr_hdr⟩ := parseBlockHeaderLoop_prod sc.advance sp_adv hcorr_adv 2
  obtain ⟨sp_ws, -, hcorr_ws⟩ :=
    skipWhitespace_corr (parseBlockHeaderLoop sc.advance .clip none 2).2.2 sp_hdr hcorr_hdr
  obtain ⟨sp_cmt, -, hcorr_cmt⟩ := scanBlockScalarSkipComment_prod _ sp_ws hcorr_ws
  split at hok
  · simp at hok
  · rename_i s_after_nl hcn
    obtain ⟨sp_nl, -, hcorr_nl⟩ := scanBlockScalarConsumeNewline_prod _ sp_cmt hcorr_cmt hcn
    exact scanBlockScalarBody_stop sc s_after_nl sp_nl _ _ _ _ hcorr_nl
      (scanBlockScalar_afterNewline_inputEnd hcn) hok

/-- The content dispatch at `|` or `>` ends at such a stop. -/
lemma dispatchContent_blockScalar_stop {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c) (hchar : c = '|' ∨ c = '>')
    (hok : scanNextToken_dispatchContent sc c = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ BlockScalarStopAt sp' := by
  rcases hchar with rfl | rfl
  all_goals
    unfold scanNextToken_dispatchContent at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    split at hok
    · rename_i h_eq; exact absurd h_eq (by decide)
    · split at hok
      · rename_i h_eq; exact absurd h_eq (by decide)
      · split at hok
        · rename_i h_eq; exact absurd h_eq (by decide)
        · split at hok
          · exact scanBlockScalar_stop hcorr (by simp [hpeek])
              (L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard hok)
          · rename_i h_neq; exact absurd rfl h_neq

/-- `[170]` and `[174]` do not start at the same position. -/
lemma literal_folded_absurd {n m : Nat} {s a b : SurfPos} (hl : SCLLiteral n s a)
    (hf : SCLFolded m s b) : False := by
  cases hl; cases hf

/-- A literal read to `s'` ends at the scanner's stop `p` when `s'` is `p` and trailing comments. -/
lemma BlockScalarEnd.literal {n : Nat} {s p s' : SurfPos}
    (hp : SCLLiteral n s p ∨ SCLFolded n s p) (hl : SCLLiteral n s s')
    (h_ssl : SSLComments p s') (hstop : BlockScalarStopAt p) :
    BlockScalarEnd (SCLLiteral n) s s' :=
  ⟨p, hp.resolve_right (literal_folded_absurd hl), h_ssl, hstop⟩

lemma BlockScalarEnd.folded {n : Nat} {s p s' : SurfPos}
    (hp : SCLLiteral n s p ∨ SCLFolded n s p) (hf : SCLFolded n s s')
    (h_ssl : SSLComments p s') (hstop : BlockScalarStopAt p) :
    BlockScalarEnd (SCLFolded n) s s' :=
  ⟨p, hp.resolve_left (fun hl => literal_folded_absurd hl hf), h_ssl, hstop⟩

end

end L4YAML.Proofs.Serialization.TraceOf
