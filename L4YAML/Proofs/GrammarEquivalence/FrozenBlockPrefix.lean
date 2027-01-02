module
public import L4YAML.Proofs.GrammarEquivalence.ImplicitValueGate

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
namespace L4YAML.Tests.Guards.FrozenBlockPrefix

/-- No current or suspended reservation can write inside the frozen prefix. -/
def Frozen (s : ScannerState) (cut : Nat) : Prop :=
  cut ≤ s.tokens.size ∧ ∀ k ∈ liveKeys s, cut ≤ k.tokenIndex

lemma Frozen.step {input : String} {s q : ScannerState} {cut : Nat}
    (path : ScanPrefix input s) (h : scanNextToken s = .ok (some q))
    (hf : Frozen s cut) :
    Frozen q cut ∧ ∀ j, j < cut → q.tokens[j]? = s.tokens[j]? := by
  obtain ⟨p,n,hP,hD⟩ := step_halves path h
  have hp : p.simpleKey.possible = true → cut ≤ p.simpleKey.tokenIndex := by
    intro hk
    rcases hP.key with ⟨_,he⟩ | hfresh
    · rw [he] at hk ⊢
      exact hf.2 _ (mem_live.mpr ⟨.inl rfl,hk⟩)
    · rw [hfresh.idx]; have := hf.1; omega
  have hsz : cut ≤ p.tokens.size := by have := hP.size_le; have := hf.1; omega
  refine ⟨⟨by have := hD.size; omega,?_⟩,?_⟩
  · intro k hm
    obtain ⟨k',hm',he,_⟩ := hD.keys k hm
    rw [←he]
    obtain ⟨hk,hl⟩ := mem_live.mp hm'
    rcases hk with rfl | hk
    · exact hp hl
    · rw [hP.stack] at hk
      exact hf.2 _ (mem_live.mpr ⟨.inr hk,hl⟩)
  · intro j hj
    rcases hD.old j (by omega) with he | ⟨hk,v,he,hv⟩
    · exact he.trans (hP.old j (by have := hf.1; omega))
    · have := hp hk
      rcases hv with ⟨_,hidx⟩ | ⟨_,hidx,_,_⟩ <;> omega

/-- A suffix of actual successful scanner steps. -/
inductive Tail (start : ScannerState) : ScannerState → Prop where
  | refl : Tail start start
  | step {s q : ScannerState} : Tail start s → scanNextToken s = .ok (some q) → Tail start q

lemma frozen_tail {input : String} {start end_ : ScannerState} {cut : Nat}
    (hp : ScanPrefix input start) (h : Tail start end_) (hf : Frozen start cut) :
    ScanPrefix input end_ ∧ Frozen end_ cut ∧
      ∀ j, j < cut → end_.tokens[j]? = start.tokens[j]? := by
  induction h with
  | refl => exact ⟨hp,hf,fun _ _ => rfl⟩
  | step _ hs ih =>
    obtain ⟨hp',hf',he⟩ := ih
    obtain ⟨hf'',he'⟩ := hf'.step hp' hs
    exact ⟨.step hp' hs,hf'',fun j hj => (he' j hj).trans (he j hj)⟩

/-- Closing a block value drops the active simple key; outside flow
there are no suspended reservations. All existing tokens become frozen,
including placeholders, not only already-real markers. -/
lemma block_value_frozen {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hstack : p.simpleKeyStack = #[]) : Frozen q q.tokens.size := by
  have hk := scanValue_clears_simpleKey _ _ h
  have hs := scanValue_preserves_simpleKeyStack _ _ h
  refine ⟨Nat.le_refl _,?_⟩
  intro k hm
  obtain ⟨he,hposs⟩ := mem_live.mp hm
  rcases he with rfl | he
  · rw [hk] at hposs; cases hposs
  · rw [hs,hstack] at he
    simp at he


/-- Frozen slots survive the actual scan loop through all future
preprocessing/dispatch steps and the final unwind/stream end. -/
lemma frozen_scanLoop {input : String} (fuel : Nat) (s : ScannerState)
    (ts : Array PT) {cut : Nat} (path : ScanPrefix input s)
    (hf : Frozen s cut) (h : scanLoop s fuel = .ok ts) :
    cut ≤ ts.size ∧ ∀ j, j < cut → ts[j]? = s.tokens[j]? := by
  induction fuel generalizing s ts with
  | zero => simp [scanLoop] at h
  | succ n ih =>
    unfold scanLoop at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · cases h
              obtain ⟨E,hE,_⟩ := unwind_toks s (-1)
              have he : ((unwindIndents s (-1)).emit .streamEnd).tokens.toList =
                  s.tokens.toList ++ E ++ [⟨(unwindIndents s (-1)).currentPos,.streamEnd,(unwindIndents s (-1)).currentPos⟩] := by
                simp [ScannerState.emit,hE]
              have hsize := congrArg List.length he
              refine ⟨by simp at hsize; have := hf.1; omega,?_⟩
              intro j hj
              rw [←Array.getElem?_toList,he,List.getElem?_append_left (by simp; have := hf.1; omega),
                List.getElem?_append_left (by simp; have := hf.1; omega),Array.getElem?_toList]
    · rename_i q hq
      obtain ⟨hf',he⟩ := hf.step path hq
      obtain ⟨hb,he'⟩ := ih q ts (.step path hq) hf' h
      exact ⟨hb,fun j hj => (he' j hj).trans (he j hj)⟩

/-- In a reachable block dispatch the empty suspended-key stack is
derived from flow synchronisation, not supplied as an extra premise. -/
lemma value_receipt_frozen {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q) :
    Frozen q q.tokens.size := by
  have hf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hF := (L4YAML.Proofs.IndentReplay.repInv_of_prefix path).2
  have hF' := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre hF
  have hs := L4YAML.Proofs.BlockBalance.stack_empty hF' hf
  exact block_value_frozen h hf' (by unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero hs)


open L4YAML.Tests.Guards.FlowPropertyTransport


open L4YAML.Tests.Guards.ImplicitValueGate



end L4YAML.Tests.Guards.FrozenBlockPrefix
