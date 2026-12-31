module

public import Tests.Guards.Proofs.StartBehindHash

/-!
# Item 1057 — the plain kind: no byte order mark behind a plain scalar off column 0 (`plain_back`)

Capstone: `parse_iff_grammar`, through `Owed.start` (`StartBehindNode`).  The plain loop, restated with what
stands behind its end: it ends where it started with its content unchanged, at column 0, or with no byte order
mark behind.  With item 1056, `CommentBlank` holds with no premise (`comment_blank_all`).  Nothing is paid here.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartBehindPlain
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling

open L4YAML.Tests.Guards.StartBehindGap (CommentBlank)
open L4YAML.Tests.Guards.StartBehindHash (PlainBack comment_blank)

/-- A stop of the plain walk returns the state and the content it stood on. -/
lemma term_same {c : Char} {s : ScannerState} {content spaces : String} {inFlow : Bool} {r : PlainScalarResult}
    (h : collectPlainScalar_terminates? c s content spaces inFlow = some r) :
    r.state = s ∧ r.content = content := by
  unfold collectPlainScalar_terminates? at h
  dsimp only [] at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩)
    | cases h

/-- The plain walk with the character behind its end (restates `collectPlainScalarLoop_corr`): it ends where it
started with the content it had, at a line start, or with no byte-order mark behind it. -/
lemma loop_back (sc : ScannerState) (sp : SurfPos) (content spaces : String) (fuel : Nat) (inFlow : Bool)
    (contentIndent : Nat) (inputEnd : Nat) {result : PlainScalarResult} (hcorr : ScannerSurfCorr sc sp)
    (hok : collectPlainScalarLoop sc content spaces fuel inFlow contentIndent inputEnd = .ok result) :
    (result.state = sc ∧ result.content = content) ∨ result.state.col = 0 ∨
      result.state.peekBack? ≠ some '\uFEFF' := by
  induction fuel generalizing sc sp content spaces result with
  | zero => simp [collectPlainScalarLoop] at hok; subst hok; exact .inl ⟨rfl, rfl⟩
  | succ fuel' ih =>
    have stay : ∀ {r : PlainScalarResult}, r.state = sc → r.content = content →
        (r.state = sc ∧ r.content = content) ∨ r.state.col = 0 ∨ r.state.peekBack? ≠ some '\uFEFF' :=
      fun h1 h2 => .inl ⟨h1, h2⟩
    have adv : ∀ {c : Char} {content' spaces' : String}, sc.peek? = some c → isLineBreakBool c = false →
        c ≠ '\uFEFF' →
        collectPlainScalarLoop sc.advance content' spaces' fuel' inFlow contentIndent inputEnd = .ok result →
        result.state.col = 0 ∨ result.state.peekBack? ≠ some '\uFEFF' := fun {c _ _} hpk hnb hnf h => by
      obtain ⟨rest, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hcorr hpk
      have hnl : c ≠ '\n' := by rintro rfl; simp [isLineBreakBool, isLineFeedBool] at hnb
      have hcr : c ≠ '\r' := by rintro rfl; simp [isLineBreakBool, isCarriageReturnBool] at hnb
      have hb := advance_peekBack_eq_peek hcorr (L4YAML.Proofs.ScalarProduction.peek_some_has_more hpk) hnl hcr
      obtain ⟨sp_adv, hcorr_adv⟩ := advance_corr sc _ hcorr (by rw [hpk]; simpa using hcr)
      rcases ih sc.advance sp_adv _ _ hcorr_adv h with ⟨h1, -⟩ | h1
      · right; rw [h1, hb]; simpa using hnf
      · exact h1
    have land : ∀ {t : ScannerState} {sp_t : SurfPos} {content' : String}, ScannerSurfCorr t sp_t →
        ∀ {inner : PlainScalarResult},
        collectPlainScalarLoop t content' "" fuel' inFlow contentIndent inputEnd = .ok inner →
        ¬ inner.content.length ≤ content'.length →
        inner.state.col = 0 ∨ inner.state.peekBack? ≠ some '\uFEFF' := fun {_ _ _} hct {inner} h hlen => by
      rcases ih _ _ _ _ hct h with ⟨-, h2⟩ | h1
      · rw [h2] at hlen; exact absurd (Nat.le_refl _) hlen
      · exact h1
    unfold collectPlainScalarLoop at hok
    split at hok
    · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
    · rename_i c hpeek
      split at hok
      · rename_i r_term h_term
        have h := Except.ok.inj hok; subst h
        exact stay (term_same h_term).1 (term_same h_term).2
      · split at hok
        · split at hok
          · split at hok
            · split at hok
              · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
              · cases hok
            · rename_i folded s_fold hfold
              obtain ⟨sp_fold, hcorr_fold⟩ := foldQuotedNewlines_corr sc sp hcorr hfold
              split at hok
              · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
              · split at hok
                · cases hok
                dsimp only [] at hok
                generalize h_loop : collectPlainScalarLoop _ _ "" fuel' inFlow contentIndent inputEnd = cont at hok
                cases cont with
                | ok inner =>
                  dsimp only [] at hok
                  split at hok
                  · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
                  · rename_i hlen
                    have h_eq := Except.ok.inj hok; subst h_eq
                    exact .inr (land hcorr_fold h_loop hlen)
                | error e => simp at hok
          · split at hok
            · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
            · rename_i pair hhandle
              obtain ⟨sp_hb, hcorr_hb⟩ :=
                handleBlockLineBreak_corr sc sp content contentIndent inputEnd hcorr hhandle
              split at hok
              · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
              · generalize h_loop : collectPlainScalarLoop _ _ "" fuel' inFlow contentIndent inputEnd = cont at hok
                cases cont with
                | ok inner =>
                  dsimp only [] at hok
                  split at hok
                  · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
                  · rename_i hlen
                    have h_eq := Except.ok.inj hok; subst h_eq
                    exact .inr (land hcorr_hb h_loop hlen)
                | error e => simp at hok
        · rename_i hnb
          split at hok
          · rename_i hw
            exact .inr (adv hpeek (by simpa using hnb) (by rintro rfl; exact absurd hw (by decide)) hok)
          · split at hok
            · have h := Except.ok.inj hok; subst h; exact stay rfl rfl
            · rename_i hsafe
              exact .inr (adv hpeek (by simpa using hnb) (by rintro rfl; revert hsafe; cases inFlow <;> decide) hok)

/-- The plain scanner: off a line start no byte-order mark stands behind its end, or it consumed nothing. -/
lemma scan_back {q s' : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr q sp)
    (h : scanPlainScalar q = .ok s') : s'.offset = q.offset ∨ s'.col = 0 ∨ s'.peekBack? ≠ some '\uFEFF' := by
  unfold scanPlainScalar at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r h_loop
    have h_eq := Except.ok.inj h
    have hf : s'.offset = r.state.offset ∧ s'.col = r.state.col ∧ s'.input = r.state.input := by
      rw [← h_eq]; exact ⟨rfl, rfl, rfl⟩
    have hpb : s'.peekBack? = r.state.peekBack? := by unfold ScannerState.peekBack?; rw [hf.1, hf.2.2]
    rw [hf.1, hf.2.1, hpb]
    rcases loop_back q sp _ _ _ _ _ _ hcorr h_loop with ⟨h1, -⟩ | h1
    · left; rw [h1]
    · right; exact h1

lemma plain_back : PlainBack := by
  intro i s s' p c path hstep hpre ha hf hcol
  obtain ⟨hs, hc, hok⟩ := ha
  obtain ⟨sp, hcs⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  obtain ⟨spp, hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcs p _ hpre
  have hcq : ScannerSurfCorr (adOf p) spp := by
    refine L4YAML.Proofs.StreamAccum.corr_congr ?_ ?_ ?_ ?_ ?_ ?_ hcp <;> (unfold adOf; split <;> rfl)
  have hpq : (adOf p).peek? = some c := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_peek p).trans
    (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre)
  have hnd : ((adOf p).col == 0 && atDocumentBoundary (adOf p)) = false := by
    have := L4YAML.Proofs.ColFloor.dispatchStructural_none_not_boundary hs
    unfold adOf; split <;> exact this
  have hsc : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow = true ∧
      scanPlainScalar (adOf p) = .ok s' := by
    unfold scanNextToken_dispatchContent at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
    split at hok
    · rename_i e; simp [h1] at e
    split at hok
    · rename_i e; simp [h2] at e
    split at hok
    · rename_i e; simp [h3] at e
    split at hok
    · rename_i e; simp [h4, h5] at e
    split at hok
    · rename_i e; simp [h6] at e
    split at hok
    · rename_i e; simp [h7] at e
    split at hok
    · rename_i hcan; exact ⟨hcan, hok⟩
    · cases hok
  rcases scan_back hcq hsc.2 with h | h | h
  · have := L4YAML.Proofs.ScannerCorrectness.scanPlainScalar_offset_lt _ _ c
      (L4YAML.Proofs.ScalarProduction.peek_some_has_more hpq) hpq hsc.1 hnd hsc.2
    omega
  · omega
  · exact h

/-- `CommentBlank`, with no premise left. -/
lemma comment_blank_all : CommentBlank := comment_blank plain_back

/-- info: 'L4YAML.Tests.Guards.StartBehindPlain.comment_blank_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms comment_blank_all

end L4YAML.Tests.Guards.StartBehindPlain
