module
public import L4YAML.Proofs.GrammarEquivalence.RootPropertyRun
public import L4YAML.Proofs.GrammarEquivalence.BoundaryOnlyFrontier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.DirectiveRuns (toks)
open L4YAML.Tests.Guards.RootDepthBasis
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.TypedDepthBridge
open L4YAML.Tests.Guards.TypedFlowClosure
open L4YAML.Tests.Guards.BoundaryOnlyFrontier
namespace L4YAML.Tests.Guards.RootHeadDepth

lemma zero_flow_no_closer {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size)
    (hf : flowNesting ts i = 0) : ts[i].val ≠ .flowSequenceEnd ∧ ts[i].val ≠ .flowMappingEnd := by
  obtain ⟨a,ha,hal⟩ := checked_prefix_depth hs i (by omega)
  obtain ⟨b,hb,_⟩ := checked_prefix_depth hs (i+1) (by omega)
  rw [hf] at hal
  have hnil : a = [] := List.length_eq_zero_iff.mp hal
  subst a
  have h := prefix_step hi ha hb
  constructor <;> intro he <;> rw [he] at h <;> simp [checkedStep] at h

lemma zero_block_no_closer {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size)
    (hb : df ts 0 i = 0) : ts[i].val ≠ .blockEnd := by
  intro he
  have h := scanned_block_nonneg hs (i+1)
  rw [df_step_token _ _ hi,hb,he] at h
  simp [wt] at h

lemma boundary_flow_zero {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) {i : Nat}
    (hb : isBoundary (tok ts i) = true) :
    flowNesting ts i = 0 := by
  cases he : tok ts i with
  | none =>
    have hge : ts.size ≤ i := by
      by_cases h : ts.size ≤ i
      · exact h
      ·
        have hi : i < ts.size := by omega
        simp [tok,Array.getElem?_eq_getElem hi] at he
    have hm := scan_flow_brackets_matched input ts hs
    change flowNesting ts ts.size = 0 at hm
    unfold flowNesting at *
    rw [flowNesting_go_split ts 0 ts.size i 0 (by omega) hge,
       flowNesting_go_oob ts ts.size i _ (by omega),hm]
  | some t =>
    have hm : t = .documentStart ∨ t = .documentEnd ∨ t = .streamStart ∨ t = .streamEnd ∨
      (∃ a b, t = .versionDirective a b) ∨ (∃ a b, t = .tagDirective a b) := by
      rw [he] at hb
      cases t <;> simp_all [isBoundary]
    exact (marker_flow_zero hs he hm).1

/-- Actual document heads are either the cursor immediately after the
initial stream marker, the cursor after a document marker, or a boundary.
This deliberately does not assume uniqueness of streamStart at arbitrary indices. -/
lemma actual_head_depth_zero {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) {i : Nat}
    (h : i = 1 ∨ (0 < i ∧ (tok ts (i-1) = some .documentStart ∨ tok ts (i-1) = some .documentEnd)) ∨
      isBoundary (tok ts i) = true) :
    df ts 0 i = 0 ∧ flowNesting ts i = 0 := by
  rcases h with rfl | ⟨hp,he | he⟩ | hbd
  · exact initial_depth_zero hs
  · have hpos : i-1+1 = i := by omega
    have h := after_marker_depth_zero hs he (.inl rfl)
    rwa [hpos] at h
  · have hpos : i-1+1 = i := by omega
    have h := after_marker_depth_zero hs he (.inr rfl)
    rwa [hpos] at h
  · exact ⟨boundary_block_zero hs hbd,boundary_flow_zero hs hbd⟩

end L4YAML.Tests.Guards.RootHeadDepth
