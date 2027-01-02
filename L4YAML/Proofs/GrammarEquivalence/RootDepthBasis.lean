module
public import L4YAML.Proofs.GrammarEquivalence.BlockLoopStops

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.InitialExpect
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.DocumentProgress
namespace L4YAML.Tests.Guards.RootDepthBasis

lemma scanned_block_nonneg {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (i : Nat) : 0 ≤ df ts 0 i := by
  have h := df_eq_dep ts 0 i
  simp only [Nat.zero_add,List.take_zero,L4YAML.Proofs.BlockBalance.dep, List.map_nil,List.sum_nil,Int.sub_zero] at h
  rw [h]
  exact ((L4YAML.Proofs.BlockBalance.scanFiltered_closed_blocks input ts hs).1 i).1

lemma marker_flow_zero {input : String} {ts : Array (Positioned YamlToken)} {i : Nat} {t : YamlToken}
    (hs : scanFiltered input = .ok ts) (ht : tok ts i = some t)
    (hm : t = .documentStart ∨ t = .documentEnd ∨ t = .streamStart ∨ t = .streamEnd ∨
      (∃ a b, t = .versionDirective a b) ∨ (∃ a b, t = .tagDirective a b)) :
    flowNesting ts i = 0 ∧ flowNesting ts (i+1) = 0 := by
  have hii := tok_lt ht
  have hv : ts[i].val = t := by
    unfold tok at ht
    rw [Array.getElem?_eq_getElem hii] at ht
    exact Option.some.inj ht
  have hz : flowNesting ts i = 0 := by
    by_cases h : flowNesting ts i = 0
    · exact h
    have ha := alphabet_filtered hs i hii (by omega)
    rw [hv] at ha
    rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;>
      simp [Allowed,plainTok,isBracket] at ha
  have he := flowNesting_non_flow_step ts i hii
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
  exact ⟨hz,he.trans hz⟩

lemma boundary_block_zero {input : String} {ts : Array (Positioned YamlToken)} {i : Nat}
    (hs : scanFiltered input = .ok ts) (hb : isBoundary (tok ts i) = true) :
    df ts 0 i = 0 := by
  have h1 := scanFiltered_BlocksClosed input ts hs 0 i (by omega) hb
  have h2 := scanned_block_nonneg hs i
  omega

lemma after_marker_depth_zero {input : String} {ts : Array (Positioned YamlToken)} {i : Nat} {t : YamlToken}
    (hs : scanFiltered input = .ok ts) (ht : tok ts i = some t)
    (hm : t = .documentStart ∨ t = .documentEnd) :
    df ts 0 (i+1) = 0 ∧ flowNesting ts (i+1) = 0 := by
  have hb : isBoundary (tok ts i) = true := by rw [ht]; rcases hm with rfl | rfl <;> rfl
  have hz := boundary_block_zero hs hb
  have hf := (marker_flow_zero hs ht (hm.imp_right Or.inl)).2
  rw [df_add ts (Nat.zero_le i) (Nat.le_succ i),df_one,hz]
  change 0 + wt (tok ts i) = 0 ∧ flowNesting ts (i+1) = 0
  rw [ht]
  exact ⟨by rcases hm with rfl | rfl <;> rfl,hf⟩

lemma initial_depth_zero {input : String} {ts : Array (Positioned YamlToken)} (hs : scanFiltered input = .ok ts) :
    df ts 0 1 = 0 ∧ flowNesting ts 1 = 0 := by
  have ht := filtered_head hs
  have hf := (marker_flow_zero hs ht (.inr (.inr (.inl rfl)))).2
  exact ⟨by rw [df_one]; change wt (tok ts 0) = 0; rw [ht]; rfl,hf⟩


end L4YAML.Tests.Guards.RootDepthBasis
