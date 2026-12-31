import Tests.AdversarialInstantiation.PhaseFinalRows
import Tests.Guards.Proofs.UniqueOfCheck

/-!
# An array closed under the phase without the uniqueness test, its handles unique, has the token grammar (item 1064)

`closed_sound`: `closedN ts = true` and `HU ts` give `checkTokenGrammar ts = true`.  `checkN_done`: where `checkN`
is done at `j`, `TokenGrammar.check` answers `j`; the document rule's uniqueness test is paid by `HU` at the run
`check_sound` reads.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`, `shape.36`; nothing is paid here.
-/

namespace L4YAML.Tests.Guards.ClosedSound
open L4YAML L4YAML.Proofs.TokenGrammar L4YAML.Tests.Guards.UniqueOfCheck
open _root_.Tests.AdversarialInstantiation.P1059 _root_.Tests.AdversarialInstantiation.P1062

lemma rd_iff {ts : Array PT} {p j : Nat} {k : Option YamlToken → Res} :
    rd ts p k = .done j ↔ p < ts.size ∧ k (tok ts p) = .done j := by
  unfold rd
  split
  · simp_all
  · rename_i hp
    simp [hp]

lemma bnd_iff {r : Res} {k : Nat → Res} {j : Nat} : bnd r k = .done j ↔ ∃ m, r = .done m ∧ k m = .done j := by
  cases r <;> simp [bnd]

lemma ite_iff {b : Bool} {r : Res} {j : Nat} : ite' b r = .done j ↔ b = true ∧ r = .done j := by
  cases b <;> simp [ite']

lemma wrap_done {r : Res} {s : Sym} {j : Nat}
    (h : (match r with | .opn sp => Res.opn (s :: sp) | r => r) = .done j) : r = .done j := by
  cases r <;> simp_all

lemma checkN_done (ts : Array PT) (hu : HU ts) : ∀ f s i j, checkN ts f s i = .done j →
    L4YAML.Proofs.TokenGrammar.check ts f s i = some j := by
  intro f
  induction f with
  | zero => intro s i j h; simp [checkN] at h
  | succ f ih =>
    intro s i j h
    unfold checkN at h
    replace h := wrap_done h
    cases s
    all_goals simp only at h
    all_goals unfold L4YAML.Proofs.TokenGrammar.check
    case document =>
      obtain ⟨d, hd, h⟩ := bnd_iff.mp h
      have hd' := ih _ _ _ hd
      have hq := hu i d (check_sound ts _ _ _ _ hd')
      replace h := (rd_iff.mp h).2
      split at h
      · replace h := (rd_iff.mp h).2
        obtain ⟨hb, h⟩ := ite_iff.mp h
        have := ih _ _ _ h
        simp_all
      · obtain ⟨hb, h⟩ := ite_iff.mp h
        have := ih _ _ _ h
        simp_all
    all_goals
      repeat' first
        | split at h
        | (rw [rd_iff] at h; replace h := h.2)
        | (rw [bnd_iff] at h; obtain ⟨_, hm, h⟩ := h; replace hm := ih _ _ _ hm)
        | (rw [ite_iff] at h; obtain ⟨hb, h⟩ := h)
    all_goals first
      | exact ih _ _ _ h
      | (have := ih _ _ _ h; simp_all; done)
      | simp_all

lemma closed_sound {ts : Array PT} (h : closedN ts = true) (hu : HU ts) : checkTokenGrammar ts = true := by
  unfold closedN at h
  split at h
  · rename_i j hp
    unfold phaseN at hp
    split at hp
    · cases hp
    · split at hp
      · rename_i h0
        have hc := checkN_done ts hu _ _ _ _ hp
        simp only [checkTokenGrammar, h0, hc]
        exact h
      · cases hp
  · cases h

/-- info: 'L4YAML.Tests.Guards.ClosedSound.closed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_sound

end L4YAML.Tests.Guards.ClosedSound
