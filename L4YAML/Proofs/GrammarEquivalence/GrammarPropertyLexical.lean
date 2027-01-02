module
public import L4YAML.Proofs.Production.Acceptance.Properties
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
namespace L4YAML.Tests.Guards.GrammarPropertyLexical

lemma gnot_max {P : Char → Prop} {q : SurfPos} (h : GNot (GChar P) q) :
    ∀ c, q.chars.head?=some c → ¬P c := by
  intro c hc hp
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => cases hc
  | cons d rest =>
    simp at hc; subst d
    exact h _ (GChar.mk _ _ _ hp)



lemma plus_head_not {P : Char → Prop} {q r : SurfPos} {c : Char}
    (h : GPlus (GChar P) q r) (hn : ¬P c) : q.chars.head?≠some c := by
  intro he
  cases h with
  | mk _ _ h1 _ =>
    cases h1
    simp at he; subst c
    exact hn (by assumption)


end L4YAML.Tests.Guards.GrammarPropertyLexical
