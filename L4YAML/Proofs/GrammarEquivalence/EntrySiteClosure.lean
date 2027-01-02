module
public import L4YAML.Proofs.GrammarEquivalence.NodeWalk
public import L4YAML.Proofs.Parser.StreamShapeFlow

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.NodeWalk
namespace L4YAML.Tests.Guards.EntrySiteClosure
set_option maxHeartbeats 5000000

def Safe {α : Type} (r : Except ScanError α) : Prop := ∀ e, r = .error e → e.ctorIdx ≠ 30
lemma safe_ok {α : Type} {v : α} : Safe (.ok v) := by intro e h; cases h
lemma safe_pure {α : Type} {v : α} : Safe (pure v : Except ScanError α) := safe_ok
lemma safe_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Safe f) (hg : ∀ a, f = .ok a → Safe (g a)) : Safe (f >>= g) := by
  cases hf' : f with
  | error e => exact fun e' h => hf e' (by simpa [hf',bind,Except.bind] using h)
  | ok a => exact hg a hf'



/-- A for-loop may continue only through preceding yield steps. The property
is accumulated on the visited prefix, not asserted for elements after break. -/
lemma safe_range_prefix {β : Type} (f : Nat → β → Except ScanError (ForInStep β))
    (P : Nat → Prop) (hy : ∀ i b b', f i b = .ok (.yield b') → P i)
    (start n : Nat) (init : β)
    (hf : ∀ i, start ≤ i → i < start+n → (∀ j, start ≤ j → j < i → P j) → ∀ b, Safe (f i b)) :
    Safe (forIn (List.range' start n 1) init f) := by
  induction n generalizing start init with
  | zero => rw [List.range'_zero,List.forIn_nil]; exact safe_pure
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons]
    refine safe_bind (hf start (by omega) (by omega) (fun j hj hlt => (by omega : False).elim) init) ?_
    intro r hr
    cases r with
    | done b => exact safe_pure
    | yield b =>
      refine ih (start+1) b ?_
      intro i hi hlt hpre b'
      refine hf i (by omega) (by omega) ?_ b'
      intro j hj hjlt
      by_cases he : j = start
      · subst j; exact hy start init b hr
      · exact hpre j (by omega) hjlt

def valueLine (q : ParseState) : Nat :=
  if q.pos > 0 then q.tokens[q.pos-1]!.pos.line else 0

/-- Exact local condition for S1, the two-token property run after a value. -/
def PropHeadOK (q : ParseState) (keyCol : Nat) : Prop :=
  ∀ i, q.pos ≤ i → i < min (q.pos+2) q.tokens.size →
    (∀ j, q.pos ≤ j → j < i → q.tokens[j]!.val.isNodeProperty = true) →
    q.tokens[i]!.val.isNodeProperty = true →
    q.tokens[i]!.pos.line = valueLine q ∨ keyCol < q.tokens[i]!.pos.col

/-- Exact local condition for S2. -/
def BlockHeadOK (q : ParseState) (keyHasContent : Bool) (keyLine : Nat) : Prop :=
  keyHasContent = true →
  (q.peek? = some .blockSequenceStart ∨ q.peek? = some .blockMappingStart) →
  (q.peekPos?.getD {offset := 0,line := 0,col := 0}).line ≠ keyLine

lemma entry_safe (ps : ParseState) (fuel : Nat) (khc : Bool) (kl kc : Nat)
    (hchild : ∀ p, p.tokens = ps.tokens → Safe (parseNode p fuel))
    (hprop : ps.peek? = some .value → PropHeadOK ps.advance kc)
    (hblock : ps.peek? = some .value → BlockHeadOK ps.advance khc kl) :
    Safe (parseBlockMappingEntryValue ps fuel khc kl kc) := by
  unfold parseBlockMappingEntryValue
  by_cases hv : ps.peek? = some .value
  · rw [tryConsume_of_peek ps _ hv]
    simp only [↓reduceIte]
    refine safe_bind ?_ ?_
    · rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size,Nat.add_sub_cancel,Nat.div_one]
      refine safe_range_prefix _ (fun j => ps.advance.tokens[j]!.val.isNodeProperty = true) ?_ _ _ _ ?_
      · intro j b b' hy
        split at hy
        · rename_i h; rw [h]; rfl
        · rename_i h; rw [h]; rfl
        · cases hy
      · intro i hi hlt hprev b
        have hbounds : ps.advance.pos ≤ i ∧ i < min (ps.advance.pos+2) ps.advance.tokens.size := by omega
        split
        · rename_i name ha
          have hh := hprop hv i hbounds.1 hbounds.2 hprev (by rw [ha]; rfl)
          unfold valueLine at hh
          repeat' first | exact safe_pure | split
          all_goals exfalso; simp_all; rename_i hcond; have hh := of_decide_eq_true hcond.2; omega
        · rename_i handle suffix ha
          have hh := hprop hv i hbounds.1 hbounds.2 hprev (by rw [ha]; rfl)
          unfold valueLine at hh
          repeat' first | exact safe_pure | split
          all_goals exfalso; simp_all; rename_i hcond; have hh := of_decide_eq_true hcond.2; omega
        · exact safe_pure
    intro u hu
    try dsimp only []
    split
    · exact safe_ok
    · exact safe_ok
    · exact safe_ok
    · rename_i hpk
      split
      · rename_i hc
        have hk : khc = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
        have hl := hblock hv hk (.inr hpk)
        simp_all
      · exact hchild _ rfl
    · rename_i hpk
      split
      · rename_i hc
        have hk : khc = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
        have hl := hblock hv hk (.inl hpk)
        simp_all
      · exact hchild _ rfl
    · exact hchild _ rfl
  · have htc := tc_miss (ts := ps.tokens) (ps := ps) (t := .value) rfl (by rwa [← L4YAML.Proofs.StreamShape.peek_tok rfl])
    rw [htc]
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · rename_i hk hv2
      have hv' : ps.advance.peek? = some .value := by
        rw [L4YAML.Proofs.StreamShape.peek_tok (ps := ps.advance) (ts := ps.tokens) rfl]
        change Proofs.TokenGrammar.tok ps.tokens (ps.pos+1) = _
        rw [← L4YAML.Proofs.StreamShape.peekNext_tok (ps := ps) (ts := ps.tokens) rfl]
        exact hv2
      rw [tryConsume_of_peek ps _ hk,tryConsume_of_peek ps.advance _ hv']
      dsimp only []
      split
      · exact safe_ok
      · exact safe_ok
      · exact safe_ok
      · exact hchild _ rfl
    · exact safe_ok
end L4YAML.Tests.Guards.EntrySiteClosure
