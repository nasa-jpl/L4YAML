module
public import L4YAML.Proofs.GrammarEquivalence.ActualBlockLineStart

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.PositionalStepFacts
namespace L4YAML.Tests.Guards.ResolvedSiblingPair

/-- A resolving colon at an existing block level cannot introduce an
extra block opener in the first reserved slot. -/
lemma resolved_same_level_first {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hk : (scanValueClearKey p).simpleKey.possible = true)
    (hfloor : (p.simpleKey.pos.col : Int) ≤ p.currentIndent)
    (hb : p.simpleKey.tokenIndex+1 < p.tokens.size) :
    q.tokens[p.simpleKey.tokenIndex]? = p.tokens[p.simpleKey.tokenIndex]? := by
  have hkey := scanValueClearKey_keeps p hk
  have hnf : (scanValueClearKey p).inFlow = false :=
    (scanValueClearKey_sameLine_reads p).2.2.2.1.trans hf
  have hI : (scanValueClearKey p).indents = p.indents := by
    unfold scanValueClearKey
    split
    · split
      · rfl
      · split <;> rfl
    · rfl
  have hci : (scanValueClearKey p).currentIndent = p.currentIndent := by
    unfold ScannerState.currentIndent; rw [hI]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h]
  unfold scanValuePrepare
  simp only [hk,hnf,Bool.not_false,↓reduceIte]
  rw [hkey,hci,if_neg (by omega : ¬ (p.currentIndent < (p.simpleKey.pos.col : Int)))]
  simp only [ScannerState.emit,scanValueClearKey_preserves_tokens]
  rw [Array.getElem?_push_lt (by simpa using (show p.simpleKey.tokenIndex < p.tokens.size by omega))]
  rw [Array.getElem?_eq_getElem (by omega : p.simpleKey.tokenIndex < p.tokens.size)]
  congr 1
  apply Array.getElem_setIfInBounds_ne
  omega

/-- Once the sibling's resolving colon has returned outside flow, both
the weightless slot and the real key survive through the complete scan. -/
lemma final_same_level_pair {input : String} {p q : ScannerState} {raw : Array PT} {fuel : Nat}
    (hpath : ScanPrefix input q) (hscan : scanLoop q fuel = .ok raw)
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hstack : p.simpleKeyStack = #[])
    (hk : (scanValueClearKey p).simpleKey.possible = true)
    (hfloor : (p.simpleKey.pos.col : Int) ≤ p.currentIndent)
    (hb : p.simpleKey.tokenIndex+1 < p.tokens.size)
    (hph : p.tokens[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true) :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  have hh := resolved_key_token h hf hk hb
  have hsz : p.simpleKey.tokenIndex+1 < q.tokens.size := by
    by_cases hbad : p.simpleKey.tokenIndex+1 < q.tokens.size
    · exact hbad
    · rw [Array.getElem?_eq_none (by omega)] at hh; cases hh
  obtain ⟨_,he⟩ := frozen_scanLoop fuel q raw hpath (block_value_frozen h hf hstack) hscan
  rw [he _ (by omega),he _ hsz,resolved_same_level_first h hf hk hfloor hb,hh]
  exact ⟨hph,rfl⟩

end L4YAML.Tests.Guards.ResolvedSiblingPair
