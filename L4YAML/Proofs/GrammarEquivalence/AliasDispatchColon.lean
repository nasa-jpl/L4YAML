module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.GrammarEquivalence.AliasColonContinuation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.AliasColonContinuation
namespace L4YAML.Tests.Guards.AliasDispatchColon

/-- Item 931's actual successful dispatch entails a colon, not just
absence of a line-close derivation. The proof reuses the existing
scanner guard calculation before deriving its cursor consequence. -/
lemma alias_dispatch_colon {s s' : ScannerState}
    (hok : scanNextToken_dispatchContent s '*' = .ok s')
    (h_prop : ∃ t, lastRealTokenBefore? s.tokens s.tokens.size = some t ∧ t.val.isNodeProperty = true)
    (hfl : s'.inFlow = false) :
    (skipTrailingSpaces s' (s'.inputEnd - s'.offset + 1)).peek? = some ':' := by
  obtain ⟨t, h_t, h_tp⟩ := h_prop
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  split at hok
  case isFalse h_ne => exact absurd (by decide : ('*' == '*') = true) h_ne
  split at hok
  · simp at hok
  split at hok
  · simp at hok
  generalize h_scan : scanAnchorOrAlias s false = r at hok
  cases r with
  | error => simp at hok
  | ok s_a =>
    dsimp only at hok
    generalize h_val : validateAliasClose s_a = v at hok
    cases v with
    | error => simp at hok
    | ok u =>
      simp only [Except.ok.injEq] at hok; subst hok
      have h_none := (validateAliasClose_block h_val hfl).2
      obtain ⟨name, h_tok⟩ := L4YAML.Proofs.StreamAccum.scanAnchorOrAlias_tokens h_scan
      have h_colon : (skipTrailingSpaces s_a (s_a.inputEnd - s_a.offset + 1)).peek? = some ':' := by
        have h_get : ∀ k, k < s.tokens.size → s_a.tokens[k]! = s.tokens[k]! := by
          intro k hk
          rw [h_tok, getElem!_pos _ k (by rw [Array.size_push]; omega), getElem!_pos _ k hk,
            Array.getElem_push_lt hk]
        have h_bef : lastRealTokenBefore? s_a.tokens s.tokens.size = some t := by
          rw [← h_t]
          unfold lastRealTokenBefore?
          by_cases h0 : s.tokens.size > 0
          · simp only [h0, ↓reduceIte]
            rw [h_get _ (by omega)]
            by_cases h1 : s.tokens.size - 1 > 0
            · rw [h_get (s.tokens.size - 1 - 1) (by omega)]
              by_cases h2 : s.tokens.size - 1 > 1
              · rw [h_get (s.tokens.size - 1 - 2) (by omega)]
              · simp [h2]
            · simp [h1]
          · simp [h0]
        have h_sz : s_a.tokens.size = s.tokens.size + 1 := by rw [h_tok, Array.size_push]
        have h_last : s_a.tokens[s.tokens.size]!.val = .alias name := by rw [h_tok]; simp
        have h_last' : (s_a.tokens[s.tokens.size]'(by omega)).val = .alias name := by
          rw [← h_last, getElem!_pos _ _ (by omega)]
        have h_idx : lastRealTokenIdx? s_a.tokens = some s.tokens.size := by
          simp [lastRealTokenIdx?, h_sz, h_last']
        obtain ⟨a, h_tk⟩ : ∃ a, lastRealToken? s_a.tokens = some a := by
          simp [lastRealToken?, h_sz, h_last']
        unfold aliasBehindPropertyPos? at h_none
        rw [h_idx, h_tk, Option.bind_some, h_bef] at h_none
        by_cases h_ne : (skipTrailingSpaces s_a (s_a.inputEnd - s_a.offset + 1)).peek? = some ':'
        · exact h_ne
        · simp [h_tp, h_ne] at h_none
      exact h_colon

end L4YAML.Tests.Guards.AliasDispatchColon
