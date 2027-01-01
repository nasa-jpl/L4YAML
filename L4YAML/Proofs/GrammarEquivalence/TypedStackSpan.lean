module
public import L4YAML.Proofs.GrammarEquivalence.TypedFlowClosure

@[expose] public section
set_option autoImplicit true
open L4YAML
open L4YAML.Tests.Guards.TypedFlowClosure
namespace L4YAML.Tests.Guards.TypedStackSpan

/-- A typed transition that never drops below a fixed floor retains the
entire prefix of the stack below that floor, not merely its length. -/
lemma step_floor {k : Nat} {a b : List Bool} {t : YamlToken}
    (h : checkedStep (some a) t = some b) (ha : k ≤ a.length)
    (hb : k ≤ b.length) : b.take k = a.take k := by
  cases t <;> simp [checkedStep] at h
  all_goals try (subst b; rfl)
  all_goals try (subst b; exact List.take_append_of_le_length ha)
  all_goals
    obtain ⟨_,rfl⟩ := h
    rw [List.length_dropLast] at hb
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left hb]





end L4YAML.Tests.Guards.TypedStackSpan
