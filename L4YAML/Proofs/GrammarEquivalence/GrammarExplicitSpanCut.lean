module
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitSpanTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarSignificant

@[expose] public section
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead QuietAt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut (Delta colon_not_idle)
open L4YAML.Tests.Guards.GrammarExplicitSpanTape
open L4YAML.Tests.Guards.GrammarSignificant (Significant fragment_next)
namespace L4YAML.Tests.Guards.GrammarExplicitSpanCut

/-- A source explicit key can be introduced only at its original '?', and
removed only at its own following colon; unlike an implicit key, it need
not occupy one line. -/
def ExplicitDelta (d : Nat) (q : SurfPos) (role : Role) (old new : List Origin) : Prop :=
  (∀ n ∈ new, n ∈ old ∨ (n.depth=d ∧ n.start=q ∧ role=.fresh ∧ QuestionHead q)) ∧
  (∀ n ∈ old, n ∈ new ∨ (n.depth=d ∧ n.colon=q))
lemma ExplicitDelta.same (d : Nat) (q : SurfPos) (role : Role) (xs : List Origin) : ExplicitDelta d q role xs xs :=
  ⟨fun _ h => .inl h,fun _ h => .inl h⟩
lemma ExplicitDelta.keep {d q role xs ys} (h : ExplicitDelta d q role xs ys) (n : Origin) : ExplicitDelta d q role (n::xs) (n::ys) := by
  constructor <;> intro x hx <;> rcases List.mem_cons.mp hx with rfl|hx
  · exact .inl (by simp)
  · rcases h.1 x hx with h|h
    · exact .inl (by simp [h])
    · exact .inr h
  · exact .inl (by simp)
  · rcases h.2 x hx with h|h
    · exact .inl (by simp [h])
    · exact .inr h
lemma ExplicitDelta.start {d q role ys} (h : ExplicitDelta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.start=q) (hr : role=.fresh) (hh : QuestionHead q) : ExplicitDelta d q role [] (n::ys) := by
  refine ⟨?_,fun _ h => by simp at h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact .inr ⟨hd,hq,hr,hh⟩
  · exact h.1 x hx
lemma ExplicitDelta.finish {d q role ys} (h : ExplicitDelta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.colon=q) : ExplicitDelta d q role [n] ys := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases h.1 x hx with h|h
    · simp at h
    · exact .inr h
  · intro x hx
    simp at hx; subst x; exact .inr ⟨hd,hq⟩


end L4YAML.Tests.Guards.GrammarExplicitSpanCut
