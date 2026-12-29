module

public import Tests.AdversarialInstantiation.AliasRest

/-! Item 1020: every state the sweeps visit through `P930.steps` is a scan prefix.  One lemma, on the constant the
sweeps evaluate, with no hypothesis: the loop's invariant is the statement itself, carried over the three mutable
variables. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1020
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)

/-- an invariant every body step keeps holds after a `for` over a list in `Id` -/
lemma forIn_inv {β : Type} {P : β → Prop} {f : Nat → β → Id (ForInStep β)}
    (hf : ∀ a b, P b → ∃ b', f a b = .yield b' ∧ P b') : ∀ (l : List Nat) (b : β), P b → P (forIn (m := Id) l b f)
  | [], _, h => h
  | a :: l, b, h => by
    obtain ⟨b', e, h'⟩ := hf a b h
    rw [List.forIn_cons, e]
    exact forIn_inv hf l b' h'

/-- the state `P930.steps` starts from is `scanSeed` -/
lemma seed_eq (i : String) : (if ((ScannerState.mk' i).emit .streamStart).peek? == some '\uFEFF'
    then ((ScannerState.mk' i).emit .streamStart).consumeBOM else (ScannerState.mk' i).emit .streamStart) = scanSeed i := by
  unfold scanSeed
  split <;> rename_i h
  · rw [eq_of_beq h]; rfl
  · split
    · rename_i e; exact absurd (by simp [e]) h
    · rfl

/-- **Item 1020.**  Every pair `P930.steps` returns is a scanner step from a scan prefix, and the state it stops at is
a scan prefix. -/
lemma steps_prefix (i : String) :
    (∀ p ∈ (P930.steps i).1, ScanPrefix i p.1 ∧ scanNextToken p.1 = .ok (some p.2)) ∧ ScanPrefix i (P930.steps i).2 := by
  unfold P930.steps
  simp only [Id.run, bind, pure, Std.Legacy.Range.forIn_eq_forIn_range', seed_eq]
  refine forIn_inv (P := fun b : ScannerState × Array (ScannerState × ScannerState) × Bool =>
      (∀ p ∈ b.2.1.toList, ScanPrefix i p.1 ∧ scanNextToken p.1 = .ok (some p.2)) ∧ ScanPrefix i b.1)
    (fun a b hb => ?_) _ _ ⟨fun p hp => by simp at hp, .seed⟩
  split
  · split
    · rename_i s' e
      exact ⟨_, rfl, fun p hp => by
        rcases Array.mem_push.1 (Array.mem_toList_iff.1 hp) with hp | rfl
        · exact hb.1 p (Array.mem_toList_iff.2 hp)
        · exact ⟨hb.2, e⟩, .step hb.2 e⟩
    · exact ⟨_, rfl, hb⟩
  · exact ⟨_, rfl, hb⟩

end Tests.AdversarialInstantiation.P1020
