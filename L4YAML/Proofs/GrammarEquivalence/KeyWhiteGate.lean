module
public import L4YAML.Proofs.GrammarEquivalence.KeySeqGate

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.KeyWhiteGate

private lemma whites_chars {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ ws : List Char, a.chars = ws ++ b.chars ∧ ∀ x ∈ ws, x = ' ' ∨ x = '\t' := by
  induction h with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a b z hw _ ih =>
    obtain ⟨ws,hws,hwc⟩ := ih
    cases hw with
    | space cs k =>
      refine ⟨' ' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inl rfl
      · exact hwc x hm
    | tab cs k =>
      refine ⟨'\t' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inr rfl
      · exact hwc x hm

/-- The second white-run arm really reports a tab to the scanner's backward
whitespace walk. Not merely a tab somewhere in the column. -/
lemma key_white_run_geometry_or_tab {s p : ScannerState}
    (h : KeyWhiteRun s p) (hin : p.input = s.input) :
    (s.col ≠ 0 ∧ p.col + s.offset = s.col + p.offset) ∨ p.hasTabInPrecedingWhitespace = true := by
  obtain ⟨spS,spP,spL,hS,hP,hw,⟨rfl,hc⟩ | ⟨h0,⟨t,ht⟩,sa,sb,hw1,hs,hh,hw2⟩⟩ := h
  · exact .inl (stayRun_offsets ⟨_,_,hS,hP,hw,hc⟩ hin)
  · obtain ⟨w1,hw1c,hw1all⟩ := whites_chars hw1
    obtain ⟨w2,hw2c,hw2all⟩ := whites_chars hw2
    obtain ⟨pre,hpre,_⟩ := hS.input_prefix
    obtain ⟨pre',hpre',hb'⟩ := hP.input_prefix
    have hsa : sa.chars = '\t' :: sb.chars := by
      cases hs with
      | space rest col => simp at hh
      | tab rest col => rfl
    have hp : pre' = (pre ++ t) ++ (w1 ++ '\t' :: w2) := by
      apply List.append_cancel_right (bs := spP.chars)
      rw [← hpre',hin,hpre,← ht,hw1c,hsa,hw2c]; simp
    have hsplit : p.input.toList = (pre ++ t) ++ (w1 ++ '\t' :: w2) ++ spP.chars := by
      rw [← hp]; exact hpre'
    have hall : ∀ x ∈ w1 ++ '\t' :: w2, x = ' ' ∨ x = '\t' := by
      intro x hx
      rcases List.mem_append.mp hx with hm | hm
      · exact hw1all x hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inr rfl
        · exact hw2all x hm
    have hlen := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le (w1 ++ '\t' :: w2)
    have hbytes : listByteSize ((pre ++ t) ++ (w1 ++ '\t' :: w2)) = p.offset := by rw [← hp]; exact hb'
    have hsize : (w1 ++ '\t' :: w2).length ≤ p.offset := by
      rw [← hbytes,listByteSize_append]; omega
    right
    unfold ScannerState.hasTabInPrecedingWhitespace
    rw [← hbytes]
    exact L4YAML.Proofs.TabIndentBridge.hasTabLoop_of_run p.input _ _ _ _ hsplit hall (by simp) (by rw [hbytes]; exact hsize)

/-- At a fresh key the tab branch is impossible for every inherited-colon
demand, including a flow close, because the colon checks the saved offset. -/
lemma demanded_white_run_fresh {input : String} {s p t : ScannerState}
    (path : ScanPrefix input t) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hw : KeyWhiteRun s p) (hin : p.input = s.input) (htin : t.input = p.input)
    (hoff : t.simpleKey.pos.offset = p.offset) :
    s.col ≠ 0 ∧ p.col + s.offset = s.col + p.offset := by
  rcases key_white_run_geometry_or_tab hw hin with h | h
  · exact h
  · have hno := inherited_colon_no_key_tab path h0 hd
    rw [htin,hoff] at hno
    unfold ScannerState.hasTabInPrecedingWhitespace at h
    rw [h] at hno
    cases hno

end L4YAML.Tests.Guards.KeyWhiteGate
