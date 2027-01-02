module
public import L4YAML.Proofs.GrammarEquivalence.RawRootAtomFollower
public import L4YAML.Proofs.GrammarEquivalence.FilteredRootBlockFollower

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.TokenGrammar
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RawRootBlockFollower
open L4YAML.Tests.Guards.RawRootAtomFollower
open L4YAML.Tests.Guards.FilteredRootBlockFollower
namespace L4YAML.Tests.Guards.FilteredRootAtomFollower
lemma filtered_root_atom_follower {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val.completesFlowValue = true) (hz : df ts 0 (i+1) = 0)
    (hfl : flowNesting ts (i+1) = 0) :
    isBoundary (tok ts (i+1)) = true := by
  have hnext : i+1 < ts.size := by
    by_cases hh : i+1 < ts.size
    · exact hh
    have he : i=ts.size-1 := by omega
    have hlast := (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_streamEnd_last input ts hs).2
    rw [←he] at hlast
    change L4YAML.Proofs.TokenGrammar.tok ts i = some .streamEnd at hlast
    unfold tok at hlast
    rw [Array.getElem?_eq_getElem hi] at hlast
    simp only [Option.map_some] at hlast
    rw [Option.some.inj hlast] at hv
    cases hv
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i+1 < (raw.filter keep).size at hnext
    change (raw.filter keep)[i].val.completesFlowValue = true at hv
    change flowNesting (raw.filter keep) (i+1) = 0 at hfl
    change df (raw.filter keep) 0 (i+1) = 0 at hz
    change isBoundary (tok (raw.filter keep) (i+1)) = true
    obtain ⟨j,hj,he,hkeep,hcount,hdepth⟩ := filter_site raw i hi
    obtain ⟨k,hk,he2,hkeep2,hcount2,hdepth2⟩ := filter_site raw (i+1) hnext
    have hgap := filter_gap (show FilterSite raw i j from ⟨hj,he,hkeep,hcount,hdepth⟩)
      (show FilterSite raw (i+1) k from ⟨hk,he2,hkeep2,hcount2,hdepth2⟩)
    rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hj] at he
    rw [he] at hv
    have hkeepJ : keep raw.toList[j] = true := by rw [getElem!_pos raw j hj] at hkeep; exact hkeep
    have hc := count_succ_true raw.toList keep j (by simpa using hj) hkeepJ
    have hzz := df_filter_count raw (j+1) (by omega)
    rw [hc,←hcount,hz] at hzz
    have hflRaw : flowNesting raw (j+1) = 0 := by
      unfold flowNesting at *
      have he := flowNesting_go_filter_equiv raw (j+1) (by omega) 0
      change flowNesting.go raw 0 (j+1) 0 = flowNesting.go (raw.filter keep) 0 (countBefore raw.toList keep (j+1)) 0 at he
      rw [hc,←hcount,hfl] at he
      exact he
    obtain ⟨m,hm,hjm,hmark,hmid⟩ := raw_root_atom_follower hraw hj hv hzz hflRaw
    have hkm : k = m := by
      rcases Nat.lt_trichotomy k m with h | h | h
      · have ht := hmid k hk hgap.1 h
        rw [getElem!_pos raw _ hk] at hkeep2
        simp [keep,ht] at hkeep2
      · exact h
      · have ht := hgap.2 m hjm h
        rw [getElem!_pos raw _ hm] at ht
        rcases hmark with hm' | hm'
        · rcases hm' with h | h <;> rw [h] at ht <;> cases ht
        · rw [hm'] at ht; cases ht
    subst k
    rw [getElem!_pos (raw.filter keep) _ hnext,getElem!_pos raw _ hm] at he2
    unfold tok
    rw [Array.getElem?_eq_getElem hnext,he2]
    simp only [Option.map_some]
    rcases hmark with hh | hh
    · rcases hh with h | h <;> rw [h] <;> rfl
    · rw [hh]; rfl
  · cases hs

end L4YAML.Tests.Guards.FilteredRootAtomFollower
