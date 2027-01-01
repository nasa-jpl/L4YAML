module
public import L4YAML.Proofs.GrammarEquivalence.AllBlockTop
public import L4YAML.Proofs.Serialization.ScannerShape
public import L4YAML.Proofs.Parser.ParserWellBehaved

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.ScannerShape
open L4YAML.Tests.Guards.AllBlockTop

namespace L4YAML.Tests.Guards.FlowInterior
abbrev Toks := Array (Positioned YamlToken)

lemma flow_at_end {input : String} {ts : Toks} (h : scanFiltered input = .ok ts)
    (i : Nat) (hi : ts.size ≤ i) : flowNesting ts i = 0 := by
  have hm := scan_flow_brackets_matched input ts h
  unfold FlowBracketsMatched at hm
  unfold flowNesting at *
  rw [flowNesting_go_split ts 0 ts.size i 0 (by omega) hi,
      flowNesting_go_oob ts ts.size i _ (by omega)]
  exact hm

lemma open_positive {ts : Toks} {p : ParseState} (ht : p.tokens = ts)
    (hp : p.peek? = some .flowSequenceStart ∨ p.peek? = some .flowMappingStart) :
    0 < flowNesting ts p.advance.pos := by
  have hi : p.pos < ts.size := by
    rw [← ht]
    rcases hp with h | h <;> exact pos_lt_of_peek h
  have hh : (ts[p.pos]'hi).val = .flowSequenceStart ∨
    (ts[p.pos]'hi).val = .flowMappingStart := by
    rcases hp with h | h
    · left
      rw [peek_eq_tok, ht] at h
      unfold tok at h
      rw [Array.getElem?_eq_getElem hi] at h
      exact Option.some.inj h
    · right
      rw [peek_eq_tok, ht] at h
      unfold tok at h
      rw [Array.getElem?_eq_getElem hi] at h
      exact Option.some.inj h
  exact flowNesting_pos_after_flow_start ts _ hi hh

/-- Every successful return from a flow loop, even with arbitrary fuel, is still
inside flow, at an index strictly before the final stream-end. -/
lemma inside_before_end {input : String} {ts : Toks} {q : ParseState}
    (hs : scanFiltered input = .ok ts) (ht : q.tokens = ts)
    (hd : flowNesting ts q.pos > 0) :
    q.pos < ts.size - 1 ∧ q.peek? ≠ some .blockSequenceStart ∧
      q.peek? ≠ some .blockMappingStart ∧ q.peek? ≠ some .streamEnd := by
  have hlt : q.pos < ts.size := by
    by_cases hh : q.pos < ts.size
    · exact hh
    · have := flow_at_end hs q.pos (by omega)
      omega
  have hl := scanFiltered_streamEnd_last input ts hs
  have hnotEnd : q.pos ≠ ts.size - 1 := by
    intro he
    have hv : (ts[q.pos]'hlt).val = .streamEnd := by
      have hk := hl.2
      rw [← he] at hk
      unfold tok at hk
      rw [Array.getElem?_eq_getElem hlt] at hk
      exact Option.some.inj hk
    have hn := flowNesting_non_flow_step ts q.pos hlt
       (by rw [hv]; decide) (by rw [hv]; decide)
       (by rw [hv]; decide) (by rw [hv]; decide)
    have hend := flow_at_end hs (q.pos + 1) (by omega)
    omega
  have hpos : q.pos < ts.size - 1 := by omega
  have htop := top_filtered hs q.pos hlt
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro hh
    rw [peek_eq_tok, ht] at hh
    unfold tok at hh
    rw [Array.getElem?_eq_getElem hlt] at hh
    have h := htop (.inr (Option.some.inj hh))
    omega
  · intro hh
    rw [peek_eq_tok, ht] at hh
    unfold tok at hh
    rw [Array.getElem?_eq_getElem hlt] at hh
    have h := htop (.inl (Option.some.inj hh))
    omega
  · intro hh
    rw [peek_eq_tok, ht] at hh
    exact hnotEnd (scanFiltered_streamEnd_index input ts hs q.pos hh)



end L4YAML.Tests.Guards.FlowInterior
