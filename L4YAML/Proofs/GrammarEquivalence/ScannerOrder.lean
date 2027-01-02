module
public import L4YAML.Proofs.GrammarEquivalence.PropertyProducerOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.TopKeyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.PositionalStepFacts
namespace L4YAML.Tests.Guards.ScannerOrder

inductive Forward : ScannerState → ScannerState → Prop
  | refl (s) : Forward s s
  | cons {s t u} : scanNextToken s = .ok (some t) → Forward t u → Forward s u

lemma Forward.snoc {a b c : ScannerState} (h : Forward a b)
    (step : scanNextToken b = .ok (some c)) : Forward a c := by
  induction h with
  | refl s => exact .cons step (.refl c)
  | cons h _ ih => exact .cons h (ih step)

lemma forward_of_tail {s t : ScannerState} (h : Tail s t) : Forward s t := by
  induction h with
  | refl => exact .refl s
  | step _ hs ih => exact ih.snoc hs

lemma Forward.tail {a b : ScannerState} (h : Forward a b) : Tail a b := by
  have append {x y : ScannerState} (hxy : Tail x y) {z : ScannerState} (hyz : Tail y z) : Tail x z := by
    induction hyz with
    | refl => exact hxy
    | step _ hs ih => exact .step ih hs
  induction h with
  | refl => exact .refl
  | cons hs _ ih => exact append (.step .refl hs) ih

lemma prefix_forward {input : String} {s : ScannerState} (h : ScanPrefix input s) :
    Forward (scanSeed input) s := by
  induction h with
  | seed => exact .refl _
  | step _ hs ih => exact ih.snoc hs

/-- Determinism makes successful paths from one starting state comparable. -/
lemma Forward.comparable {a b c : ScannerState} (hb : Forward a b) (hc : Forward a c) :
    Forward b c ∨ Forward c b := by
  induction hb generalizing c with
  | refl => exact .inl hc
  | cons hab h ih =>
    cases hc with
    | refl => exact .inr (.cons hab h)
    | cons hac hc =>
      have he := Option.some.inj (Except.ok.inj (hab.symm.trans hac))
      cases he
      exact ih hc

lemma prefix_comparable {input : String} {s q : ScannerState}
    (hs : ScanPrefix input s) (hq : ScanPrefix input q) :
    Forward s q ∨ Forward q s :=
  (prefix_forward hs).comparable (prefix_forward hq)

lemma Forward.size_le {input : String} {s q : ScannerState}
    (hs : ScanPrefix input s) (h : Forward s q) : s.tokens.size ≤ q.tokens.size :=
  (tail_depth hs h.tail).2.1

/-- A smaller emitted cut has occurred before the predecessor of a
later emitting step, even if intermediate scanner steps emit nothing. -/
lemma producer_before {input : String} {a s q : ScannerState}
    (ha : ScanPrefix input a) (hs : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q))
    (hlt : a.tokens.size < q.tokens.size) : Tail a s := by
  rcases prefix_comparable ha hs with h | h
  · exact h.tail
  · cases h with
    | refl => exact .refl
    | cons hstep hrest =>
      have he := Option.some.inj (Except.ok.inj (step.symm.trans hstep))
      cases he
      have := hrest.size_le (ScanPrefix.step hs step)
      omega

lemma slots_trans {a b c : Array PT} (h1 : SlotTransport a b) (h2 : SlotTransport b c) :
    SlotTransport a c := by
  obtain ⟨hab,h1⟩ := h1
  obtain ⟨hbc,h2⟩ := h2
  refine ⟨by omega,fun j hj => ?_⟩
  rcases h1 j hj with he | ⟨hp,hb⟩
  · rcases h2 j (by omega) with he' | ⟨hp',hc⟩
    · exact .inl (he'.trans he)
    · exact .inr ⟨he ▸ hp',hc⟩
  · rcases h2 j (by omega) with he' | ⟨hp',hc⟩
    · exact .inr ⟨hp,he' ▸ hb⟩
    · rcases hb with hk | hk <;> rw [hk] at hp' <;> cases hp'

lemma step_slots {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q)) : SlotTransport s.tokens q.tokens := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  obtain ⟨_,_,hk⟩ := fn_inv_of_prefix path
  exact slots_trans (pre_slots hP) (disp_slots hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hk))

lemma tail_slots {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (tail : Tail s q) : ScanPrefix input q ∧ SlotTransport s.tokens q.tokens := by
  induction tail with
  | refl => exact ⟨path,⟨Nat.le_refl _,fun _ _ => .inl rfl⟩⟩
  | step _ h ih => exact ⟨.step ih.1 h,slots_trans ih.2 (step_slots ih.1 h)⟩

lemma prefix_slots {a b : Array PT} (h : a.toList <+: b.toList) :
    SlotTransport a b := by
  have hsz : a.size ≤ b.size := by simpa using h.length_le
  refine ⟨hsz,fun j hj => .inl ?_⟩
  have he := List.prefix_iff_getElem?.mp h j (by simpa using hj)
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem (by omega : j < b.size)] at he
  exact congrArg Positioned.val (Option.some.inj he)

end L4YAML.Tests.Guards.ScannerOrder
