/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
public import L4YAML.Proofs.Serialization.TraceOf.Leaves
public import L4YAML.Proofs.Scanner.IndentStackBase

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

/-! ## The scanner's loops, read on the characters -/

lemma split_run {p : Char → Bool} {pre r : List Char} (hp : ∀ x ∈ pre, p x = true)
    (hr : r.head?.all (fun c => !p c) = true) :
    (pre ++ r).dropWhile p = r ∧ ((pre ++ r).takeWhile p).length = pre.length := by
  induction pre with
  | nil =>
    cases r with
    | nil => simp
    | cons c r' =>
      have : p c = false := by simpa using hr
      simp [List.dropWhile, List.takeWhile, this]
  | cons x pre ih =>
    have hx := hp x (by simp)
    have := ih (fun y hy => hp y (by simp [hy]))
    simp [List.dropWhile, List.takeWhile, hx, this]

lemma peek_eq_head {sc : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr sc sp) :
    sc.peek? = sp.chars.head? := by
  have h := peekAt_of_corr hcorr 0
  have h0 : sc.peekAt? 0 = sc.peek? := rfl
  rw [← h0, h]; cases sp.chars <;> rfl

lemma corr_mk {sc : ScannerState} {sp : SurfPos} {cs : List Char} {col : Nat}
    (hcorr : ScannerSurfCorr sc sp) (h1 : sp.chars = cs) (h2 : sp.col = col) :
    ScannerSurfCorr sc ⟨cs, col⟩ := by
  cases sp; simp only at h1 h2; subst h1 h2; exact hcorr

lemma gstar_gchar_split {p : Char → Prop} {s s' : SurfPos} (h : GStar (GChar p) s s') :
    ∃ pre, s.chars = pre ++ s'.chars ∧ s'.col = s.col + pre.length ∧ ∀ x ∈ pre, p x := by
  induction h with
  | nil s => exact ⟨[], rfl, rfl, by simp⟩
  | cons s₁ s₂ s₃ h1 _ ih =>
    obtain ⟨pre, hc, hcol, hp⟩ := ih
    cases h1 with
    | mk c rest col hpc =>
      exact ⟨c :: pre, by simpa using hc, by simp at hcol ⊢; omega, by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hpc
        · exact hp x hx⟩

lemma skipSpaces_exact {sc : ScannerState} {cs : List Char} {col : Nat}
    (hcorr : ScannerSurfCorr sc ⟨cs, col⟩) :
    ScannerSurfCorr (skipSpaces sc)
      ⟨cs.dropWhile (· == ' '), col + (cs.takeWhile (· == ' ')).length⟩ := by
  obtain ⟨n, sp', hind, hc⟩ := skipSpaces_corr sc _ hcorr
  have hchars : cs = List.replicate n ' ' ++ sp'.chars := L4YAML.Proofs.LandingTab.sindent_chars hind
  have hcol := L4YAML.Proofs.LandingTab.SIndent_col' hind
  have hne : sp'.chars.head?.all (fun c => !(c == ' ')) = true := by
    have h := L4YAML.Proofs.LandingTab.skipSpaces_peek_ne_space sc
    rw [peek_eq_head hc] at h
    cases hh : sp'.chars with
    | nil => rfl
    | cons c r => rw [hh] at h; simpa using h
  obtain ⟨hd, ht⟩ := split_run (p := (· == ' ')) (pre := List.replicate n ' ')
    (by intro x hx; simp [List.eq_of_mem_replicate hx]) hne
  rw [← hchars] at hd ht
  rw [hd, ht]
  exact corr_mk hc rfl (by simpa using hcol)

lemma consumeNewline_exact {sc : ScannerState} {c : Char} {rest : List Char} {col : Nat}
    (hcorr : ScannerSurfCorr sc ⟨c :: rest, col⟩) (hlb : isLineBreakBool c = true) :
    ScannerSurfCorr (consumeNewline sc) ⟨afterBreak c rest, 0⟩ := by
  have hpeek : sc.peek? = some c := by rw [peek_eq_head hcorr]; rfl
  obtain rfl : col = sc.col := hcorr.col_eq
  have hmore := peek_some_has_more hpeek
  simp [isLineBreakBool, isLineFeedBool, isCarriageReturnBool,
        Bool.or_eq_true, beq_iff_eq] at hlb
  rcases hlb with rfl | rfl
  · have hadv := advance_newline_corr sc rest hcorr hmore
    unfold consumeNewline; simp only [hpeek]
    exact corr_of_needIndentCheck_update true hadv
  · have hpk := advance_peek_of_corr sc '\r' rest sc.col hcorr hmore
    unfold consumeNewline; simp only [hpeek]
    split
    · rename_i hpeek2
      rw [hpeek2] at hpk
      obtain ⟨rest2, rfl⟩ : ∃ rest2, rest = '\n' :: rest2 := by
        cases rest with
        | nil => simp at hpk
        | cons d r => exact ⟨r, by simp at hpk; rw [hpk]⟩
      exact corr_of_needIndentCheck_update true (advance_crlf_corr sc rest2 hcorr hmore)
    · rename_i hpeek2
      have hadv := advance_cr_corr sc rest hcorr hmore (by rw [← hpk]; exact hpeek2)
      have hab : afterBreak '\r' rest = rest := by
        unfold afterBreak
        split
        · rename_i h1 h2; cases h2; rw [hpk] at hpeek2; exact absurd rfl (hpeek2 )
        · rfl
      rw [hab]
      exact corr_of_needIndentCheck_update true hadv

lemma consumeExactSpaces_exact {sc : ScannerState} {cs : List Char} {col : Nat} (k : Nat)
    (hcorr : ScannerSurfCorr sc ⟨cs, col⟩) :
    (consumeExactSpaces sc k).1 = min k (cs.takeWhile (· == ' ')).length ∧
      ScannerSurfCorr (consumeExactSpaces sc k).2
        ⟨cs.drop (min k (cs.takeWhile (· == ' ')).length),
          col + min k (cs.takeWhile (· == ' ')).length⟩ := by
  obtain ⟨sp', hind, hc⟩ := consumeExactSpaces_sindent_partial sc _ k hcorr
  have hle := consumeExactSpaces_fst_le sc k
  have hchars : cs = List.replicate (consumeExactSpaces sc k).1 ' ' ++ sp'.chars :=
    L4YAML.Proofs.LandingTab.sindent_chars hind
  have hcol := L4YAML.Proofs.LandingTab.SIndent_col' hind
  have hj : min k (cs.takeWhile (· == ' ')).length = (consumeExactSpaces sc k).1 := by
    have htw : ∀ (j : Nat) (r : List Char), ((List.replicate j ' ' ++ r).takeWhile (· == ' ')).length
        = j + (r.takeWhile (· == ' ')).length := by
      intro j r
      induction j with
      | zero => simp
      | succ j ih => simp [List.replicate_succ, List.takeWhile, ih]; omega
    rw [hchars, htw]
    rcases Nat.lt_or_ge (consumeExactSpaces sc k).1 k with hlt | hge
    · have h := consumeExactSpaces_partial_stop sc k hlt
      rw [peek_eq_head hc] at h
      have : (sp'.chars.takeWhile (· == ' ')).length = 0 := by
        cases hh : sp'.chars with
        | nil => rfl
        | cons c r =>
          rw [hh] at h
          have : (c == ' ') = false := by simpa using h
          simp [List.takeWhile, this]
      omega
    · omega
  rw [hj]
  have hdrop : List.drop (consumeExactSpaces sc k).1 cs = sp'.chars := by
    generalize (consumeExactSpaces sc k).1 = j at hchars
    subst hchars; simp
  exact ⟨rfl, corr_mk hc hdrop.symm (by simpa using hcol)⟩

lemma blockContentChar_of_nb {c : Char} (h : isNbChar c) : blockContentChar c = true := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : isLineBreakBool c = false := by
    cases h : isLineBreakBool c with
    | false => rfl
    | true => exact absurd ((L4YAML.CharPredicates.isLineBreak_iff c).mp h) h1
  have e2 : isPrintableBool c = true := (isPrintable_iff c).mpr h2
  simp [blockContentChar, e1, e2, h3]

lemma collectLineContentLoop_exact {B : Nat} {sc : ScannerState} {c : Char} {rest : List Char}
    {col : Nat} (fuel : Nat) (hcorr : ScannerSurfCorr sc ⟨c :: rest, col⟩)
    (hc : blockContentChar c = true)
    (h_fuel : fuel ≥ B - sc.offset + 1) (h_ie : sc.inputEnd ≤ B) :
    ScannerSurfCorr (collectLineContentLoop sc "" fuel).2
      ⟨(c :: rest).dropWhile blockContentChar,
        col + ((c :: rest).takeWhile blockContentChar).length⟩ := by
  have hpeek : sc.peek? = some c := by rw [peek_eq_head hcorr]; rfl
  have hc' : isLineBreakBool c = false ∧ isPrintableBool c = true ∧ (c == '\uFEFF') = false := by
    have := hc; simp [blockContentChar] at this; exact ⟨this.1.1, this.1.2, by simpa using this.2⟩
  obtain ⟨sp', hg, hcorr'⟩ := collectLineContentLoop_gplus_prod sc _ c "" fuel hcorr hpeek
    (by simp [hc'.1]) hc'.2.1 hc'.2.2 (by omega)
  have hstar : GStar (GChar isNbChar) ⟨c :: rest, col⟩ sp' := by
    cases hg with
    | mk _ _ h2 h1 => exact .cons _ _ _ h2 h1
  obtain ⟨pre, hchars, hcol, hp⟩ := gstar_gchar_split hstar
  have hstop : sp'.chars.head?.all (fun c => !blockContentChar c) = true := by
    cases hh : sp'.chars with
    | nil => rfl
    | cons c' r =>
      have hpk : (collectLineContentLoop sc "" fuel).2.peek? = some c' := by
        rw [peek_eq_head hcorr', hh]; rfl
      have := collectLineContentLoop_stop_char (B := B) sc "" fuel h_fuel h_ie hpk
      simpa [blockContentChar] using this
  obtain ⟨hd, ht⟩ := split_run (p := blockContentChar) (pre := pre)
    (fun x hx => blockContentChar_of_nb (hp x hx)) hstop
  simp only at hchars hcol
  rw [← hchars] at hd ht
  rw [hd, ht]
  exact corr_mk hcorr' rfl hcol

lemma docBoundary_exact {sc : ScannerState} {cs : List Char} {col : Nat}
    (hcorr : ScannerSurfCorr sc ⟨cs, col⟩) :
    (sc.col == 0 && atDocumentBoundary sc) = (col == 0 && docBoundaryAt cs) := by
  have hcol : sc.col = col := hcorr.col_eq.symm
  have hp := fun n => peekAt_of_corr hcorr n
  simp only at hp
  unfold atDocumentBoundary atDocumentStart atDocumentEnd
  rw [hp 0, hp 1, hp 2, hp 3, hcol]
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;>
    simp [docBoundaryAt] <;> (try (cases col <;> simp)) <;>
    (cases (a == '-' && b == '-' && c == '-') <;> cases (a == '.' && b == '.' && c == '.') <;> simp)

lemma blockLoopStopF_fuel (k : Nat) : ∀ (f1 f2 : Nat) (cs : List Char) (col : Nat),
    cs.length < f1 → cs.length < f2 → blockLoopStopF k f1 cs col = blockLoopStopF k f2 cs col
  | 0, _, _, _, h1, _ => by omega
  | _ + 1, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, cs, col, h1, h2 => by
    simp only [blockLoopStopF]
    split
    · rfl
    · split
      · rfl
      · rename_i c rest h
        have hd : (cs.drop (min k (cs.takeWhile (· == ' ')).length)).length ≤ cs.length := by simp
        rw [h] at hd; simp only [List.length_cons] at hd
        have h3 := afterBreak_length_le c rest
        rw [blockLoopStopF_fuel k f1 f2 (afterBreak c rest) 0 (by omega) (by omega)]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i b rest' h2'
              have h4 := (List.dropWhile_sublist blockContentChar (l := c :: rest)).length_le
              rw [h2'] at h4; simp only [List.length_cons] at h4
              have h5 := afterBreak_length_le b rest'
              rw [blockLoopStopF_fuel k f1 f2 (afterBreak b rest') 0 (by omega) (by omega)]

lemma blockLoopStop_eq (k : Nat) (cs : List Char) (col : Nat) :
    blockLoopStop k cs col =
      if col == 0 && docBoundaryAt cs then ⟨cs, col⟩ else
      match cs.drop (min k (cs.takeWhile (· == ' ')).length) with
      | [] => ⟨[], col + min k (cs.takeWhile (· == ' ')).length⟩
      | c :: rest =>
        if isLineBreakBool c then blockLoopStop k (afterBreak c rest) 0
        else if min k (cs.takeWhile (· == ' ')).length < k then ⟨cs, col⟩
        else
          match (c :: rest).dropWhile blockContentChar with
          | [] => ⟨[], col + min k (cs.takeWhile (· == ' ')).length +
              ((c :: rest).takeWhile blockContentChar).length⟩
          | b :: rest' =>
            if isLineBreakBool b then blockLoopStop k (afterBreak b rest') 0
            else if ((c :: rest).takeWhile blockContentChar).isEmpty then ⟨cs, col⟩
            else ⟨b :: rest', col + min k (cs.takeWhile (· == ' ')).length +
              ((c :: rest).takeWhile blockContentChar).length⟩ := by
  rw [blockLoopStop, blockLoopStopF]
  split
  · rfl
  · split
    · rename_i h; simp only [h]
    · rename_i c rest h
      have hd : (cs.drop (min k (cs.takeWhile (· == ' ')).length)).length ≤ cs.length := by simp
      rw [h] at hd; simp only [List.length_cons] at hd
      have h3 := afterBreak_length_le c rest
      simp only [h]
      split
      · rw [blockLoopStopF_fuel k cs.length ((afterBreak c rest).length + 1) (afterBreak c rest) 0
          (by omega) (by omega)]
        rfl
      · split
        · rfl
        · split
          · rename_i h2'; simp only [h2']
          · rename_i b rest' h2'
            have h4 := (List.dropWhile_sublist blockContentChar (l := c :: rest)).length_le
            rw [h2'] at h4; simp only [List.length_cons] at h4
            have h5 := afterBreak_length_le b rest'
            simp only [h2']
            split
            · rw [blockLoopStopF_fuel k cs.length ((afterBreak b rest').length + 1) (afterBreak b rest') 0
                (by omega) (by omega)]
              rfl
            · rfl

lemma collectBlockScalarLoop_exact (sc : ScannerState) (cs : List Char) (col : Nat)
    (rawContent : String) (fuel : Nat) (k inputEnd : Nat)
    (hcorr : ScannerSurfCorr sc ⟨cs, col⟩)
    (h_fuel : fuel ≥ inputEnd - sc.offset + 1) (h_ie : sc.inputEnd ≤ inputEnd) :
    ScannerSurfCorr (collectBlockScalarLoop sc rawContent fuel k inputEnd).2
      (blockLoopStop k cs col) := by
  induction fuel generalizing sc cs col rawContent with
  | zero => omega
  | succ fuel' ih =>
    unfold collectBlockScalarLoop
    rw [blockLoopStop_eq]
    dsimp only []
    rw [docBoundary_exact hcorr]
    split
    · exact hcorr
    · obtain ⟨hj, hcs⟩ := consumeExactSpaces_exact k hcorr
      have ho1 := consumeExactSpaces_offset_ge sc k
      have hie1 := consumeExactSpaces_inputEnd sc k
      rw [hj]
      have hpk := peek_eq_head hcs
      simp only at hpk
      rw [hpk]
      generalize hjd : min k (List.takeWhile (fun x => x == ' ') cs).length = j at *
      cases hD : List.drop j cs with
      | nil => rw [hD] at hcs; exact hcs
      | cons c rest =>
        rw [hD] at hcs
        simp only [List.head?_cons]
        have hpeek : (consumeExactSpaces sc k).2.peek? = some c := by rw [peek_eq_head hcs]; rfl
        have hmore := peek_some_has_more hpeek
        split
        · rename_i hlb
          have ho2 := consumeNewline_offset_advance _ c hpeek hlb
          have ho2a := ho2.1
          exact ih _ _ _ _ (consumeNewline_exact hcs hlb) (by omega) (by rw [ho2.2, hie1]; exact h_ie)
        · rename_i hlb
          have hlb_f : isLineBreakBool c = false := by simpa using hlb
          simp only [hlb_f, Bool.not_false, Bool.and_true, decide_eq_true_eq]
          split
          · exact hcorr
          · by_cases hbc : blockContentChar c = true
            · have hline := collectLineContentLoop_exact (B := inputEnd)
                (inputEnd - (consumeExactSpaces sc k).2.offset + 1) hcs hbc (Nat.le_refl _)
                (by rw [hie1]; exact h_ie)
              have hpk2 := peek_eq_head hline
              simp only at hpk2
              have hbc' : isLineBreakBool c = false ∧ isPrintableBool c = true ∧ (c == '\uFEFF') = false := by
                have := hbc; simp [blockContentChar] at this
                exact ⟨this.1.1, this.1.2, by simpa using this.2⟩
              have hne_fst := collectLineContentLoop_fst_nonempty
                (consumeExactSpaces sc k).2 c ""
                (inputEnd - (consumeExactSpaces sc k).2.offset + 1) hpeek
                hlb hbc'.2.1 hbc'.2.2 (by omega)
              have hne_tw : (List.takeWhile blockContentChar (c :: rest)).isEmpty = false := by
                simp [List.takeWhile, hbc]
              rw [hpk2]
              have ho3 := collectLineContentLoop_offset_ge (consumeExactSpaces sc k).2 ""
                (inputEnd - (consumeExactSpaces sc k).2.offset + 1)
              have hie3 := collectLineContentLoop_inputEnd (consumeExactSpaces sc k).2 ""
                (inputEnd - (consumeExactSpaces sc k).2.offset + 1)
              cases hD2 : List.dropWhile blockContentChar (c :: rest) with
              | nil => rw [hD2] at hline; exact hline
              | cons b rest' =>
                rw [hD2] at hline
                simp only [List.head?_cons]
                have hpeek' := (peek_eq_head hline).trans (List.head?_cons ..)
                have hmore' := peek_some_has_more hpeek'
                split
                · rename_i hlb'
                  have ho4 := consumeNewline_offset_advance _ b hpeek' hlb'
                  have ho4a := ho4.1
                  rw [hie3, hie1] at hmore'
                  exact ih _ _ _ _ (consumeNewline_exact hline hlb') (by omega)
                    (by rw [ho4.2, hie3, hie1]; exact h_ie)
                · simp only [hne_fst, hne_tw, Bool.false_eq_true, ↓reduceIte]
                  exact hline
            · have hbc_f : blockContentChar c = false := by simpa using hbc
              have hcond : (isLineBreakBool c || !isPrintableBool c || c == '\uFEFF') = true := by
                unfold blockContentChar at hbc_f
                generalize (isLineBreakBool c || !isPrintableBool c || c == '\uFEFF') = x at hbc_f ⊢
                cases x <;> simp_all
              have hloop : collectLineContentLoop (consumeExactSpaces sc k).2 ""
                  (inputEnd - (consumeExactSpaces sc k).2.offset + 1)
                  = ("", (consumeExactSpaces sc k).2) := by
                unfold collectLineContentLoop
                simp only [hpeek, hcond, ↓reduceIte]
              rw [hloop]
              simp only [hpeek, hlb_f, Bool.false_eq_true, ↓reduceIte, String.isEmpty_iff,
                List.dropWhile, List.takeWhile, hbc_f, List.isEmpty_nil]
              exact hcorr

lemma blockAutoIndentF_fuel (n : Nat) : ∀ (f1 f2 : Nat) (cs : List Char) (col w : Nat),
    cs.length < f1 → cs.length < f2 → blockAutoIndentF n f1 cs col w = blockAutoIndentF n f2 cs col w
  | 0, _, _, _, _, h1, _ => by omega
  | _ + 1, 0, _, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, cs, col, w, h1, h2 => by
    simp only [blockAutoIndentF]
    split
    · rfl
    · rename_i c rest h
      have hd := (List.dropWhile_sublist (· == ' ') (l := cs)).length_le
      rw [h] at hd; simp only [List.length_cons] at hd
      have h3 := afterBreak_length_le c rest
      rw [blockAutoIndentF_fuel n f1 f2 (afterBreak c rest) 0 _ (by omega) (by omega)]

lemma blockAutoIndent_eq (n : Nat) (cs : List Char) (col w : Nat) :
    blockAutoIndent n cs col w =
      match cs.dropWhile (· == ' ') with
      | [] => some (max n (max w (col + (cs.takeWhile (· == ' ')).length)))
      | c :: rest =>
        if c == '\t' && col + (cs.takeWhile (· == ' ')).length < n then none
        else if isLineBreakBool c then
          blockAutoIndent n (afterBreak c rest) 0 (max w (col + (cs.takeWhile (· == ' ')).length))
        else if w > max n (col + (cs.takeWhile (· == ' ')).length) then none
        else some (max n (col + (cs.takeWhile (· == ' ')).length)) := by
  rw [blockAutoIndent, blockAutoIndentF]
  split
  · rename_i h; simp only [h]
  · rename_i c rest h
    have hd := (List.dropWhile_sublist (· == ' ') (l := cs)).length_le
    rw [h] at hd; simp only [List.length_cons] at hd
    have h3 := afterBreak_length_le c rest
    simp only [h]
    rw [blockAutoIndentF_fuel n cs.length ((afterBreak c rest).length + 1) (afterBreak c rest) 0 _
      (by omega) (by omega)]
    rfl

lemma autoDetect_exact (probe : ScannerState) (cs : List Char) (col w wl n fuel ie : Nat)
    (hcorr : ScannerSurfCorr probe ⟨cs, col⟩)
    (h_fuel : fuel ≥ ie - probe.offset + 1) (h_ie : probe.inputEnd ≤ ie)
    (hnone : (autoDetectBlockScalarIndentLoop probe w wl n fuel ie).2.2.2 = none) :
    blockAutoIndent n cs col w = some (autoDetectBlockScalarIndentLoop probe w wl n fuel ie).1 := by
  induction fuel generalizing probe cs col w wl with
  | zero => omega
  | succ fuel' ih =>
    have hs := skipSpaces_exact hcorr
    have hpk := peek_eq_head hs
    have hcol : (skipSpaces probe).col = col + (cs.takeWhile (· == ' ')).length := hs.col_eq.symm
    have ho := L4YAML.Proofs.ScannerCorrectness.skipSpaces_offset_ge probe
    have hie := skipSpaces_inputEnd probe
    simp only at hpk
    rw [blockAutoIndent_eq]
    unfold autoDetectBlockScalarIndentLoop at hnone ⊢
    dsimp only [] at hnone ⊢
    rw [hpk, hcol] at hnone ⊢
    generalize hjd : (cs.takeWhile (· == ' ')).length = j at *
    cases hD : cs.dropWhile (· == ' ') with
    | nil =>
      rw [hD] at hnone
      simp only [List.head?_nil]
      split <;> (congr 1; omega)
    | cons c rest =>
      rw [hD] at hs hnone
      simp only [List.head?_cons] at hnone ⊢
      have hpeek : (skipSpaces probe).peek? = some c := by rw [peek_eq_head hs]; rfl
      have hmore := peek_some_has_more hpeek
      split
      · rename_i h; simp [h] at hnone
      · rename_i h
        simp only [h, Bool.false_eq_true, ↓reduceIte] at hnone ⊢
        split
        · rename_i hlb
          simp only [hlb, ↓reduceIte] at hnone
          have ho2 := consumeNewline_offset_advance _ c hpeek hlb
          have ho2a := ho2.1
          have := ih _ _ _ _ _ (consumeNewline_exact hs hlb) (by omega) (by rw [ho2.2, hie]; exact h_ie) hnone
          rw [← this]
          congr 1
          split <;> omega
        · rename_i hlb
          simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hnone
          split
          · rename_i hw; simp [hw] at hnone
          · simp

lemma adv_corr {sc : ScannerState} {c : Char} {rest : List Char} {col : Nat}
    (hcorr : ScannerSurfCorr sc ⟨c :: rest, col⟩) (hlb : isLineBreakBool c = false) :
    ScannerSurfCorr sc.advance ⟨rest, col + 1⟩ := by
  have hpeek : sc.peek? = some c := by rw [peek_eq_head hcorr]; rfl
  obtain rfl : col = sc.col := hcorr.col_eq
  exact advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek)
    (by rintro rfl; revert hlb; decide) (by rintro rfl; revert hlb; decide)

lemma afterLine_step {c : Char} {rest : List Char} {col : Nat} (hlb : isLineBreakBool c = false) :
    afterLine ⟨c :: rest, col⟩ = afterLine ⟨rest, col + 1⟩ := by
  unfold afterLine
  simp only [List.dropWhile, hlb, Bool.not_false]
  split <;> simp_all <;> omega

lemma afterLine_gchar {p : Char → Prop} (hp : ∀ c, p c → isLineBreakBool c = false)
    {s s' : SurfPos} (h : GChar p s s') : afterLine s = afterLine s' := by
  cases h with
  | mk c rest col h => exact afterLine_step (hp c h)

lemma afterLine_gstar {P : SurfPos → SurfPos → Prop}
    (hP : ∀ s s', P s s' → afterLine s = afterLine s')
    {s s' : SurfPos} (h : GStar P s s') : afterLine s = afterLine s' := by
  induction h with
  | nil => rfl
  | cons _ _ _ h1 _ ih => exact (hP _ _ h1).trans ih

lemma afterLine_header {s s' : SurfPos}
    (h : GAlt (GSeq SCIndentationIndicator SCChompingIndicator)
      (GSeq SCChompingIndicator SCIndentationIndicator) s s') : afterLine s = afterLine s' := by
  have hi : ∀ a b, SCIndentationIndicator a b → afterLine a = afterLine b := by
    intro a b h
    cases h with
    | empty => rfl
    | digit =>
      rename_i h
      exact afterLine_gchar (p := fun c => '1' ≤ c ∧ c ≤ '9') (fun c hc => by
        cases hb : isLineBreakBool c with
        | false => rfl
        | true =>
          rcases (L4YAML.Proofs.ScannerProofs.isLineBreak_iff c).mp hb with rfl | rfl <;>
            exact absurd hc.1 (by decide)) h
  have hc : ∀ a b, SCChompingIndicator a b → afterLine a = afterLine b := by
    intro a b h
    cases h with
    | empty => rfl
    | strip => rename_i h; cases h; exact afterLine_step (by decide)
    | keep => rename_i h; cases h; exact afterLine_step (by decide)
  cases h with
  | left => rename_i h; cases h; rename_i h1 h2; exact (hi _ _ h1).trans (hc _ _ h2)
  | right => rename_i h; cases h; rename_i h1 h2; exact (hc _ _ h1).trans (hi _ _ h2)

lemma afterLine_white {s s' : SurfPos} (h : GStar SSWhite s s') : afterLine s = afterLine s' :=
  afterLine_gstar (fun _ _ h => by cases h <;> exact afterLine_step (by decide)) h

lemma afterLine_comment {s s' : SurfPos} (h : GOpt SCNbCommentText s s') :
    afterLine s = afterLine s' := by
  cases h with
  | none => rfl
  | some =>
    rename_i h
    cases h with
    | mk rest col s' h =>
      refine (afterLine_step (by decide)).trans (afterLine_gstar (fun a b h => ?_) h)
      exact afterLine_gchar (p := isCommentTextChar) (fun c hc => by
        cases hb : isLineBreakBool c with
        | false => rfl
        | true => exact absurd ((L4YAML.CharPredicates.isLineBreak_iff c).mp hb) hc) h

lemma consumeHeaderNewline_exact {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hok : scanBlockScalarConsumeNewline sc = .ok s') :
    ScannerSurfCorr s' (afterLine sp) := by
  obtain ⟨cs, col⟩ := sp
  unfold scanBlockScalarConsumeNewline at hok
  have hpk := peek_eq_head hcorr
  simp only at hpk
  cases cs with
  | nil =>
    rw [hpk] at hok
    simp only [List.head?_nil] at hok
    cases hok
    simpa [afterLine] using hcorr
  | cons c rest =>
    rw [hpk] at hok
    simp only [List.head?_cons] at hok
    split at hok
    · rename_i hlb
      cases hok
      have : afterLine ⟨c :: rest, col⟩ = ⟨afterBreak c rest, 0⟩ := by
        simp [afterLine, List.dropWhile, hlb]
      rw [this]; exact consumeNewline_exact hcorr hlb
    · split at hok
      · rename_i hm
        have hmore := peek_some_has_more (hpk.trans (List.head?_cons ..))
        simp [ScannerState.hasMore] at hm
        omega
      · cases hok

lemma headerDigit_exact (fuel : Nat) (s : ScannerState) (chomp : ChompStyle) (off : Option Nat)
    (cs : List Char) (col : Nat) (hcorr : ScannerSurfCorr s ⟨cs, col⟩) :
    (parseBlockHeaderLoop s chomp off fuel).2.1
      = blockHeaderDigit (decide (chomp ≠ .clip)) off fuel cs := by
  induction fuel generalizing s chomp off cs col with
  | zero => simp [parseBlockHeaderLoop, blockHeaderDigit]
  | succ fuel ih =>
    have hpk := peek_eq_head hcorr
    simp only at hpk
    unfold parseBlockHeaderLoop peekBlockHeaderIndicator?
    rw [hpk]
    cases cs with
    | nil => simp [blockHeaderDigit]
    | cons c rest =>
      simp only [List.head?_cons, blockHeaderDigit]
      by_cases h1 : c = '-'
      · subst h1
        have hadv := adv_corr hcorr (by decide)
        by_cases hch : chomp = .clip
        · subst hch; simpa using ih _ .strip off _ _ hadv
        · simp [hch]
      · by_cases h2 : c = '+'
        · subst h2
          have hadv := adv_corr hcorr (by decide)
          by_cases hch : chomp = .clip
          · subst hch; simpa using ih _ .keep off _ _ hadv
          · simp [hch]
        · simp only [h1, h2, or_self, false_and, ↓reduceIte]
          by_cases hd : c.isDigit = true ∧ off ≠ none
          · simp [hd]
          · simp only [hd, ↓reduceIte]
            split
            · rename_i hdig
              have hlb : isLineBreakBool c = false := by
                cases hb : isLineBreakBool c with
                | false => rfl
                | true =>
                  rcases (L4YAML.Proofs.ScannerProofs.isLineBreak_iff c).mp hb with rfl | rfl <;>
                    exact absurd hdig (by decide)
              exact ih _ chomp _ _ _ (adv_corr hcorr hlb)
            · rfl

lemma blockHeaderDigit_pos (fuel : Nat) (chomp : Bool) (off : Option Nat) (cs : List Char)
    (hoff : ∀ d, off = some d → 1 ≤ d) {d : Nat}
    (h : blockHeaderDigit chomp off fuel cs = some d) : 1 ≤ d := by
  induction fuel generalizing chomp off cs with
  | zero => exact hoff d (by simpa [blockHeaderDigit] using h)
  | succ fuel ih =>
    cases cs with
    | nil => exact hoff d (by simpa [blockHeaderDigit] using h)
    | cons c rest =>
      simp only [blockHeaderDigit] at h
      split at h
      · split at h
        · exact hoff d h
        · exact ih _ _ _ hoff h
      · split at h
        · exact hoff d h
        · split at h
          · rename_i hdig
            refine ih _ _ _ (fun d' hd' => ?_) h
            obtain rfl := Option.some.inj hd'
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hdig
            have h1 := hdig.1
            have h2 : c.val ≠ 48 := fun h => hdig.2 (Char.ext h)
            simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h1
            have h3 : (48 : UInt32) ≤ c.val := h1.1
            show 1 ≤ c.val.toNat - 48
            have : c.val.toNat ≠ 48 := fun h => h2 (UInt32.toNat_inj.mp h)
            have : 48 ≤ c.val.toNat := UInt32.le_iff_toNat_le.mp h3
            omega
          · exact hoff d h

lemma scanBlockScalarBody_exact
    (sc_orig sc_nl : ScannerState) (cs : List Char) (col : Nat)
    (chomp : ChompStyle) (off : Option Nat) (isLiteral : Bool) (startPos : YamlPos)
    {s' : ScannerState} (hcorr : ScannerSurfCorr sc_nl ⟨cs, col⟩)
    (h_ie : sc_nl.inputEnd ≤ sc_orig.inputEnd)
    (hok : scanBlockScalarBody sc_orig sc_nl chomp off isLiteral startPos = .ok s') :
    ∃ k, (match off with
        | some d => some (max 0 (sc_orig.currentIndent + (d : Int))).toNat
        | none => blockAutoIndent (max 0 (sc_orig.currentIndent + 1)).toNat cs col 0) = some k ∧
      ScannerSurfCorr s' (blockLoopStop k cs col) := by
  have L : ∀ ci, ScannerSurfCorr (collectBlockScalarLoop sc_nl ""
      (sc_orig.inputEnd - sc_nl.offset + 1) ci sc_orig.inputEnd).2 (blockLoopStop ci cs col) :=
    fun ci => collectBlockScalarLoop_exact sc_nl cs col "" _ ci sc_orig.inputEnd hcorr
      (Nat.le_refl _) h_ie
  unfold scanBlockScalarBody at hok
  dsimp only [] at hok
  cases off with
  | some d =>
    have hc := L (max 0 (sc_orig.currentIndent + (↑d : Int))).toNat
    dsimp only [] at hok
    split at hok
    · cases hok
    have h := Except.ok.inj hok; subst h
    exact ⟨_, rfl, ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix,
      hc.indent_cols_nonneg, hc.line_col⟩⟩
  | none =>
    have hA := autoDetect_exact sc_nl cs col 0 0 (max 0 (sc_orig.currentIndent + 1)).toNat
      (sc_orig.inputEnd - sc_nl.offset + 1) sc_orig.inputEnd hcorr (Nat.le_refl _) h_ie
    generalize h_auto : autoDetectBlockScalarIndent sc_nl
      (max 0 (sc_orig.currentIndent + 1)).toNat sc_orig.inputEnd = auto_res at hok
    obtain ⟨ci, err⟩ := auto_res
    simp only [] at hok
    unfold autoDetectBlockScalarIndent at h_auto
    simp only [Prod.mk.injEq] at h_auto
    obtain ⟨h1, h2⟩ := h_auto
    cases err with
    | some e => cases hok
    | none =>
      simp only [] at hok
      have hc := L ci
      split at hok
      · cases hok
      · have h := Except.ok.inj hok; subst h
        exact ⟨ci, by rw [← h1]; exact hA h2, ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix,
          hc.indent_cols_nonneg, hc.line_col⟩⟩

lemma scanBlockScalar_at {sc s' : ScannerState} {sp sp' : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hcorr' : ScannerSurfCorr s' sp')
    (hchar : sc.peek? = some '|' ∨ sc.peek? = some '>')
    (h_lo : -1 ≤ sc.currentIndent)
    (hok : scanBlockScalar sc = .ok s') :
    blockScalarStop (max 0 (sc.currentIndent + 1)).toNat sp = some sp' := by
  obtain ⟨sp_st, hcorr_st, h_stop⟩ := scanBlockScalar_stop hcorr hchar hok
  obtain rfl := ScannerSurfCorr_unique hcorr_st hcorr'
  obtain ⟨cs, col⟩ := sp
  have hpk := peek_eq_head hcorr
  simp only at hpk
  cases cs with
  | nil => rw [hpk] at hchar; simp at hchar
  | cons c0 rest =>
    have hadv : ScannerSurfCorr sc.advance ⟨rest, col + 1⟩ := adv_corr hcorr (by
      rw [hpk] at hchar
      rcases hchar with h | h <;> (obtain rfl := Option.some.inj h; decide))
    unfold scanBlockScalar at hok
    dsimp only [] at hok
    obtain ⟨sp_hdr, hprod_hdr, hcorr_hdr⟩ := parseBlockHeaderLoop_prod sc.advance _ hadv 2
    obtain ⟨sp_ws, hprod_ws, hcorr_ws⟩ :=
      skipWhitespace_corr (parseBlockHeaderLoop sc.advance .clip none 2).2.2 sp_hdr hcorr_hdr
    obtain ⟨sp_cmt, hprod_cmt, hcorr_cmt⟩ := scanBlockScalarSkipComment_prod _ sp_ws hcorr_ws
    have hdig := headerDigit_exact 2 sc.advance .clip none rest (col + 1) hadv
    split at hok
    · simp at hok
    · rename_i s_nl hcn
      have hnl := consumeHeaderNewline_exact hcorr_cmt hcn
      rw [← afterLine_comment hprod_cmt, ← afterLine_white hprod_ws,
        ← afterLine_header hprod_hdr] at hnl
      simp only [blockScalarStop]
      generalize afterLine ⟨rest, col + 1⟩ = s₁ at hnl ⊢
      obtain ⟨cs1, col1⟩ := s₁
      have hdig' : (parseBlockHeaderLoop sc.advance .clip none 2).2.1
          = blockHeaderDigit false none 2 rest := by simpa using hdig
      obtain ⟨k, hk, hc⟩ := scanBlockScalarBody_exact sc s_nl _ _ _ _ _ _ hnl
        (scanBlockScalar_afterNewline_inputEnd hcn) hok
      obtain rfl := ScannerSurfCorr_unique hc hcorr_st
      rw [hdig'] at hk
      dsimp only []
      cases hd : blockHeaderDigit false none 2 rest with
      | none =>
        rw [hd] at hk
        simp only [] at hk ⊢
        rw [hk]
        simp [h_stop]
      | some d =>
        rw [hd] at hk
        have hpos := blockHeaderDigit_pos 2 false none rest (fun _ h => by cases h) hd
        have hk' : (max 0 (sc.currentIndent + 1)).toNat + d - 1 = k := by
          simp only [Option.some.injEq] at hk
          omega
        simp only [Option.bind_some, hk']
        simp [h_stop]

/-- The content dispatch at `|` or `>` ends at the computed stop, at the scanner's minimum. -/
lemma dispatchContent_blockScalar_at {sc s' : ScannerState} {sp sp' : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hcorr' : ScannerSurfCorr s' sp')
    (hpeek : sc.peek? = some c) (hchar : c = '|' ∨ c = '>')
    (h_lo : -1 ≤ sc.currentIndent)
    (hok : scanNextToken_dispatchContent sc c = .ok s') :
    blockScalarStop (max 0 (sc.currentIndent + 1)).toNat sp = some sp' := by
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
          · exact scanBlockScalar_at hcorr hcorr' (by simp [hpeek]) h_lo
              (L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard hok)
          · rename_i h_neq; exact absurd rfl h_neq

/-- Above the sentinel every indent column is non-negative. -/
lemma currentIndent_ge_of_base {sc : ScannerState} {sp : SurfPos}
    (hb : L4YAML.Proofs.IndentStackBase.SentinelBase sc) (hcorr : ScannerSurfCorr sc sp) :
    -1 ≤ sc.currentIndent := by
  have hpos := hb.size_pos
  by_cases h1 : sc.indents.size ≤ 1
  · rw [hb.currentIndent_of_size_le_one h1]; omega
  · have := hcorr.indent_cols_nonneg (sc.indents.size - 1) (by omega) (by omega)
    simp only [ScannerState.currentIndent, Array.back?_eq_getElem?,
      Array.getElem?_eq_getElem (show sc.indents.size - 1 < sc.indents.size by omega)]
    omega

/-- `[170]` and `[174]` do not start at the same position. -/
lemma literal_folded_absurd {n m : Nat} {s a b : SurfPos} (hl : SCLLiteral n s a)
    (hf : SCLFolded m s b) : False := by
  cases hl; cases hf

/-- A literal read to `s'` ends at the scanner's stop `p` when `s'` is `p` and trailing comments. -/
lemma BlockScalarEnd.literal {n : Nat} {s p s' : SurfPos}
    (hp : SCLLiteral n s p ∨ SCLFolded n s p) (hl : SCLLiteral n s s')
    (h_ssl : SSLComments p s') (hstop : blockScalarStop n s = some p) :
    BlockScalarEnd (SCLLiteral n) n s s' :=
  ⟨p, hstop, hp.resolve_right (literal_folded_absurd hl), h_ssl⟩

lemma BlockScalarEnd.folded {n : Nat} {s p s' : SurfPos}
    (hp : SCLLiteral n s p ∨ SCLFolded n s p) (hf : SCLFolded n s s')
    (h_ssl : SSLComments p s') (hstop : blockScalarStop n s = some p) :
    BlockScalarEnd (SCLFolded n) n s s' :=
  ⟨p, hstop, hp.resolve_left (fun hl => literal_folded_absurd hl hf), h_ssl⟩

end

end L4YAML.Proofs.Serialization.TraceOf
