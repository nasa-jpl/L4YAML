module
public import L4YAML.Proofs.GrammarEquivalence.FlowInterior

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
namespace L4YAML.Tests.Guards.FlowLoopNoSeparator

def Enough (ps : ParseState) (fuel count : Nat) : Prop :=
  ps.tokens.size - ps.pos + (if count = 0 then 2 else 1) ≤ fuel

lemma enoughNext {p q : ParseState} {k n m : Nat}
    (hb : Enough p (k+1) n) (hm : m ≠ 0) (hc : CF p q)
    (hp : n ≠ 0 → p.pos < q.pos ∧ p.pos < p.tokens.size) :
    Enough q k m := by
  unfold Enough at *
  simp only [hm, ↓reduceIte]
  rw [hc.1]
  have hpos := hc.2.1
  by_cases hn : n = 0
  · simp [hn] at hb; omega
  · simp [hn] at hb
    obtain ⟨ha, hlt⟩ := hp hn
    omega



end L4YAML.Tests.Guards.FlowLoopNoSeparator
