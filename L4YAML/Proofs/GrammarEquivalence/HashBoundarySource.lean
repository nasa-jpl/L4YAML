module
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonGrammar
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockOwnerPlan

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
namespace L4YAML.Tests.Guards.HashBoundarySource

/-- A source lexeme may end at a comment only at column zero; otherwise
its actual separator (or a subsequent literal) comes first. -/
def HashBoundary (q : SurfPos) : Prop := q.col=0 ∨ q.chars.head?≠some '#'

lemma hash_sepHead {q : SurfPos} (h : SepHead q) : HashBoundary q := by
  by_cases hc : q.col=0
  · exact .inl hc
  · right
    intro hh
    obtain ⟨cs,col⟩ := q
    cases cs with
    | nil => simp at hh
    | cons c cs =>
      simp at hh; subst c
      simp [SepHead] at h
      exact hc h

lemma hash_sep {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : HashBoundary q := by
  by_cases hc : q.col=0
  · exact .inl hc
  · exact hash_sepHead (sep_sepHead h (by omega))

lemma hash_comments {q r : SurfPos} (h : SSLComments q r) : HashBoundary q := by
  rcases sslComments_shape' h with ⟨_,hz⟩|hs
  · exact .inl hz
  · exact hash_sepHead hs

lemma hash_keyFollow {q : SurfPos} (h : KeyFollow q) : HashBoundary q := by
  obtain ⟨r,hsep,hc⟩ := h
  cases hsep with
  | none =>
    obtain ⟨cs,col,rfl,_⟩ := colonAt_shape hc
    exact .inr (by simp)
  | some _ hs => exact hash_sep (n:=0) (c:=.blockKey) hs


lemma hash_safeColon {q r : SurfPos} (h : GLit ':' q r) : HashBoundary q := by
  cases h; exact .inr (by simp)

lemma hash_optInline {q r : SurfPos} (h : GOpt SSeparateInLine q r) (hr : HashBoundary r) : HashBoundary q := by
  cases h with
  | none => exact hr
  | some _ hs => exact hash_sep (n:=0) (c:=.blockKey) hs
end L4YAML.Tests.Guards.HashBoundarySource
