module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBorrowedWhite
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainAcceptance

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.ScalarProduction
open L4YAML.Tests.Guards.GrammarFlowCommentNative
open L4YAML.Tests.Guards.GrammarPlainAcceptance
namespace L4YAML.Tests.Guards.GrammarNormalizedFold

/-- Resolve a source CRLF split without losing the original blank-line
indentation proof needed by the native scalar fold. -/
lemma empty_line_lf {n : Nat} {tail : List Char} {f : SurfPos}
    (h : SLEmptyOk n ⟨'\n'::tail,0⟩ f) : f=⟨tail,0⟩ := by
  have hh : ∀ {a : SurfPos}, GStar SSWhite ⟨'\n'::tail,0⟩ a → SBBreakOk a f → f=⟨tail,0⟩ := by
    intro a hw hb
    cases hw with
    | nil => cases hb; rfl
    | cons _ _ _ hc _ => cases hc
  cases h with
  | flow _ _ hw hb =>
    cases hw with
    | none => exact hh (.nil _) hb
    | some _ h => exact hh (flowLinePrefix_toGStar h) hb
  | flowLt _ _ hw hb =>
    obtain ⟨_,_,hind⟩ := hw
    exact hh (sindent_to_gstar_sswhite hind) hb

lemma empty_line_normalize {n : Nat} {s m : SurfPos} (h : SLEmpty n .flowIn s m) :
    SLEmptyOk n s m ∨ ∃ tail, m=⟨'\n'::tail,0⟩ ∧ SLEmptyOk n s ⟨tail,0⟩ := by
  cases h with
  | block _ _ _ _ hc _ _ => simp at hc
  | flow _ _ _ _ _ hw hb =>
    rcases break_normalize hb with hh | ⟨tail,he,hh⟩
    · exact .inl (.flow _ _ _ hw hh)
    · exact .inr ⟨tail,he,.flow _ _ _ hw hh⟩
  | flowLt _ _ _ _ _ hw hb =>
    rcases break_normalize hb with hh | ⟨tail,he,hh⟩
    · exact .inl (.flowLt _ _ _ hw hh)
    · exact .inr ⟨tail,he,.flowLt _ _ _ hw hh⟩

lemma normalized_empty_lines {n : Nat} {s f : SurfPos}
    (h : GStar (SLEmpty n .flowIn) s f) (hf : f.chars.head? ≠ some '\n') :
    GStar (SLEmptyOk n) s f := by
  induction h with
  | nil => exact .nil _
  | cons a b d hl hr ih =>
    have ht := ih hf
    rcases empty_line_normalize hl with h | ⟨tail,he,h⟩
    · exact .cons _ _ _ h ht
    · subst b
      cases ht with
      | nil => simp at hf
      | cons _ _ _ hnext hrest =>
        have he := empty_line_lf hnext
        subst he
        exact .cons _ _ _ h hrest

lemma normalized_fold_break {n : Nat} {q s f : SurfPos}
    (hbreak : SBBreak q s) (h : GStar (SLEmpty n .flowIn) s f)
    (hf : f.chars.head? ≠ some '\n') :
    ∃ a, SBBreakOk q a ∧ GStar (SLEmptyOk n) a f := by
  have ht := normalized_empty_lines h hf
  rcases break_normalize hbreak with hbr | ⟨tail,he,hbr⟩
  · exact ⟨_,hbr,ht⟩
  · subst s
    cases ht with
    | nil => simp at hf
    | cons _ _ _ hnext hrest =>
      have he := empty_line_lf hnext
      subst he
      exact ⟨_,hbr,hrest⟩



end L4YAML.Tests.Guards.GrammarNormalizedFold
