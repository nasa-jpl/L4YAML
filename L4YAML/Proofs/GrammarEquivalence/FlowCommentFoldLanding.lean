module
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentSeparatorTransport
public import L4YAML.Proofs.Coupling.ScalarCoupling

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
open L4YAML.Tests.Guards.FlowCommentSeparatorTransport
namespace L4YAML.Tests.Guards.FlowCommentFoldLanding

/-- Both native fold outcomes are explained by the same source trivia
certificate: either a strict indentation tab interrupts the speculative
fold, or it lands at the original first significant boundary. -/
lemma fold_loop_boundary {q : SurfPos} (ht : Trivia q) :
    ∀ (s : ScannerState) (fuel count : Nat), ScannerSurfCorr s q →
      q.chars.length < fuel →
      blankLineTabUnderFloor (foldQuotedNewlinesLoop s count fuel).1 = true ∨
      ∃ r, Boundary r ∧ ScannerSurfCorr
        (skipWhitespace (foldQuotedNewlinesLoop s count fuel).1) r := by
  induction ht with
  | @boundary q r hw hb =>
    intro s fuel count hc hf
    cases fuel with
    | zero => omega
    | succ f =>
      have hsp : r.chars.head? ≠ some ' ' := by cases hb <;> simp
      have htab : r.chars.head? ≠ some '\t' := by cases hb <;> simp
      obtain ⟨hcr,_⟩ := skipWhitespace_accepts s hw hc hsp htab
      right
      refine ⟨_,hb,?_⟩
      cases hb <;> simp [foldQuotedNewlinesLoop,(peek_of_corr hcr).1,isLineBreakBool,
        isLineFeedBool,isCarriageReturnBool,hcr]
  | @blank q r t hw hb _ ih =>
    intro s fuel count hc hf
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hnsp : r.chars.head? ≠ some ' ' := by
      rw [he]; simp [lineBreak_ne_space hlb]
    have hnt : r.chars.head? ≠ some '\t' := by
      rw [he]; simp [lineBreak_ne_tab hlb]
    obtain ⟨hc₁,_⟩ := skipWhitespace_accepts s hw hc hnsp hnt
    have hp := (peek_eq_head_of_corr hc₁).trans (show r.chars.head? = some c by rw [he]; rfl)
    obtain ⟨hc₂,_⟩ := consumeNewline_accepts (skipWhitespace s) hb hc₁
    have hlen := GStar_SSWhite_length hw
    have hlt := SBBreakOk.length_lt hb
    cases fuel with
    | zero => omega
    | succ f =>
      cases htab : blankLineTabUnderFloor s
      · simpa [foldQuotedNewlinesLoop,hp,hlb,htab] using ih _ f (count+1) hc₂ (by omega)
      · exact .inl (by simpa [foldQuotedNewlinesLoop,hp,hlb,htab])

/-- A successful speculative fold cannot stop on the strict tab gate. -/
lemma fold_success_landing {s t : ScannerState} {folded : String}
    (h : foldQuotedNewlines s = .ok (folded,t)) :
    let p := (foldQuotedNewlinesLoop (consumeNewline s) 0
      (s.inputEnd-(consumeNewline s).offset+1)).1
    blankLineTabUnderFloor p=false ∧ t=skipWhitespace p := by
  dsimp only
  unfold foldQuotedNewlines at h
  dsimp only at h
  split at h
  · rename_i hfloor
    split at h
    · simp only [pure,Except.pure] at h
      split at h <;> contradiction
    · rename_i htab
      have he : t = skipWhitespace (skipSpaces
          (foldQuotedNewlinesLoop (consumeNewline s) 0
            (s.inputEnd - (consumeNewline s).offset + 1)).1) := by
        split at h <;> (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
      refine ⟨?_,he.trans (skipWhitespace_skipSpaces _)⟩
      simp [blankLineTabUnderFloor]
      intro ht; exact False.elim (htab ht)
  · rename_i hfloor
    have he : t = skipWhitespace (skipSpaces
        (foldQuotedNewlinesLoop (consumeNewline s) 0
          (s.inputEnd - (consumeNewline s).offset + 1)).1) := by
      split at h <;> (simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm)
    refine ⟨?_,he.trans (skipWhitespace_skipSpaces _)⟩
    simp [blankLineTabUnderFloor,hfloor]

/-- If folding does succeed, it lands at a source-certified boundary, not
in scalar content. This complements the separately verified rewind on error. -/
lemma successful_fold_boundary {q p r : SurfPos} {s t : ScannerState} {folded : String} {n : Nat}
    (hstop : FStop n .flowIn q) (hborrow : GStar SSWhite q p)
    (hc : ScannerSurfCorr s p) (hb : SBBreakOk p r)
    (hfold : foldQuotedNewlines s = .ok (folded,t)) :
    ∃ a, Boundary a ∧ ScannerSurfCorr t a := by
  have ht := ((trivia_of_flow_stop hstop).peel hborrow).after_break hb
  obtain ⟨hc',_⟩ := consumeNewline_accepts s hb hc
  have hlen := fuel_of_corr hc'
  have hie : (consumeNewline s).inputEnd = s.inputEnd := consumeNewline_inputEnd _
  have hland := fold_success_landing hfold
  rcases fold_loop_boundary ht (consumeNewline s) (s.inputEnd-(consumeNewline s).offset+1) 0 hc' (by omega) with htab | ⟨a,hb,hc⟩
  · rw [hland.1] at htab; cases htab
  · exact ⟨a,hb,hland.2.symm ▸ hc⟩

end L4YAML.Tests.Guards.FlowCommentFoldLanding
