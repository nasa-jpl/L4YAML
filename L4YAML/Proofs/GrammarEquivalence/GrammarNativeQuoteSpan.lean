module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
public import L4YAML.Proofs.Production.ScalarProduction

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.GrammarNativeQuoteSpan

/-- One original double quote determines the same end as every successful
native double quoted read, even when their grammar indices differ. -/
lemma dq_native_span {s t : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '"') (hg : SCDoubleQuoted n c q r)
    (hn : scanDoubleQuoted s=.ok t) : ScannerSurfCorr t r := by
  obtain ⟨z,hz,_,hcor⟩ := scanDoubleQuoted_prod s q hc hp hn
  obtain ⟨rest,col,rfl⟩ : ∃ rest col, q=⟨'"'::rest,col⟩ := by
    cases hg with
    | mk => cases ‹GLit '"' q _›; exact ⟨_,_,rfl⟩
  have he : r=z := (dq_end hg).trans (dq_end hz).symm
  exact he.symm ▸ hcor

/-- The native loop consumes a doubled quote; only the non-quote follower
can be the closing endpoint of a successful single-quoted read. -/
lemma sq_loop_stop (s : ScannerState) (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat)
    {out : String} {t : ScannerState}
    (h : collectSingleQuotedLoop s content fuel startPos inFlow currentIndent inputEnd=.ok (out,t)) :
    t.peek? ≠ some '\'' := by
  induction fuel generalizing s content with
  | zero => simp [collectSingleQuotedLoop] at h
  | succ k ih =>
    unfold collectSingleQuotedLoop at h
    split at h
    · cases h
    · dsimp only [] at h
      split at h
      · exact ih _ _ h
      · simp only [Except.ok.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        assumption
    · split at h
      · simp only [bind,Except.bind] at h
        split at h
        · cases h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · exact ih _ _ h
      · split at h
        · cases h
        · exact ih _ _ h

lemma sq_native_stop {s t : ScannerState} (h : scanSingleQuoted s=.ok t) : t.peek? ≠ some '\'' := by
  unfold scanSingleQuoted at h
  simp only [bind,Except.bind] at h
  split at h
  · simp at h
  · rename_i pair hloop
    obtain ⟨out,u⟩ := pair
    simp only [] at hloop h
    have hstop := sq_loop_stop _ _ _ _ _ _ _ hloop
    split at h
    · split at h
      · simp at h
      · cases h; exact hstop
    · cases h; exact hstop

lemma sq_native_span {s t : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '\'') (hg : SCSingleQuoted n c q r) (hgstop : NotQuote r)
    (hn : scanSingleQuoted s=.ok t) : ScannerSurfCorr t r := by
  obtain ⟨z,hz,_,hcor⟩ := scanSingleQuoted_prod s q hc hp hn
  have hstop : NotQuote z := by
    intro rest col he
    have h := sq_native_stop hn
    have hh := peek_eq_head_of_corr hcor
    rw [he] at hh
    exact h hh
  obtain ⟨rest,col,rfl⟩ : ∃ rest col, q=⟨'\''::rest,col⟩ := by
    cases hg with
    | mk => cases ‹GLit '\'' q _›; exact ⟨_,_,rfl⟩
  have he : r=z := (sq_end hg hgstop).trans (sq_end hz hstop).symm
  exact he.symm ▸ hcor

end L4YAML.Tests.Guards.GrammarNativeQuoteSpan
