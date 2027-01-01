module
public import L4YAML.Proofs.GrammarEquivalence.RootAtomTransition

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RawRootBlockFollower
open L4YAML.Tests.Guards.RootAtomProducer
open L4YAML.Tests.Guards.RootAtomTransition
namespace L4YAML.Tests.Guards.RawRootAtomFollower

def AtomExit (s : ScannerState) : Prop :=
  ∀ j (hj : j < s.tokens.size), s.tokens[j].val.completesFlowValue = true →
    df s.tokens 0 (j+1) = 0 → flowNesting s.tokens (j+1) = 0 →
    j+1 = s.tokens.size ∨
      ∃ k, ∃ hk : k < s.tokens.size, j < k ∧ Marker s.tokens[k].val ∧
        (∀ l (hl : l < s.tokens.size), j < l → l < k → s.tokens[l].val = .placeholder) ∧
        Frozen s (k+1)

lemma atom_seed (input : String) : AtomExit (scanSeed input) := by
  intro j hj hv _ _
  have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact consumeBOM_preserves_tokens _
    · rfl
  have hj0 : j = 0 := by rw [he] at hj; simp [ScannerState.emit,ScannerState.mk'] at hj; omega
  subst j
  simp [he,ScannerState.emit,ScannerState.mk',YamlToken.completesFlowValue] at hv

lemma atom_last_node {s : ScannerState} {j : Nat} (hj : j < s.tokens.size)
    (hv : s.tokens[j].val.completesFlowValue = true) (hl : j+1 = s.tokens.size) :
    NodeLast s := by
  refine ⟨s.tokens[j],?_,?_⟩
  · rw [Array.back?_eq_getElem?,show s.tokens.size-1=j by omega,Array.getElem?_eq_getElem hj]
  · cases h : s.tokens[j].val <;> simp_all [YamlToken.completesFlowValue,YamlToken.isNodeBody]

lemma atom_exit_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hroot : AtomExit s) : AtomExit q := by
  intro j hj hval hzero hflow
  have hslots := step_slots path hstep
  by_cases hold : j < s.tokens.size
  · have hvalOld : s.tokens[j].val.completesFlowValue = true := by
      rcases hslots.2 j hold with he | ⟨_,he | he⟩
      · rwa [he] at hval
      · rw [he] at hval; cases hval
      · rw [he] at hval; cases hval
    have hmo := prefix_block_depth_monotone hslots (j+1) (by omega)
    have hnn := balanced_prefix_nonneg (balance_of_prefix path) (j+1)
    have hzeroOld : df s.tokens 0 (j+1) = 0 := by omega
    have hflowOld : flowNesting s.tokens (j+1) = 0 := by
      rw [depth_kept (step_depth path hstep) (j+1) (by omega)] at hflow
      exact hflow
    rcases hroot j hold hvalOld hzeroOld hflowOld with hlast | ⟨k,hk,hjk,hm,hgap,hf⟩
    · right
      have hbase : s.indents.size ≤ 1 := by
        have he := actual_cut_depth path
        rw [←hlast,hzeroOld] at he
        omega
      have hf : s.flowLevel = 0 := by
        have he := (fn_inv_of_prefix path).2.1
        unfold FlowNestingInv at he
        rw [←hlast,hflowOld] at he; exact he.symm
      have hnode := atom_last_node hold hvalOld hlast
      obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path hstep
      rcases root_atom_step_marker_or_depth path hpre hstep hbase hf hnode with he | he
      · obtain ⟨E,t,ht,hE,hm,hfrozen⟩ := he
        have hsz := congrArg List.length ht
        simp at hsz
        let k := s.tokens.size+E.length
        have hk : k < q.tokens.size := by dsimp [k]; omega
        have hget : q.tokens[k]? = some t := by
          rw [←Array.getElem?_toList,ht,List.getElem?_append_right (by simp [k])]
          simp [k]
        rw [Array.getElem?_eq_getElem hk] at hget
        refine ⟨k,hk,by dsimp [k]; omega,?_,?_,?_⟩
        · rw [Option.some.inj hget]; exact hm
        · intro l hl h1 h2
          have hlE : l-s.tokens.size < E.length := by dsimp [k] at h2; omega
          have hget' : q.tokens[l]? = E[l-s.tokens.size]? := by
            rw [←Array.getElem?_toList,ht,List.getElem?_append_left (by simp;dsimp [k] at h2;omega),
              List.getElem?_append_right (by simp;omega)]
            rfl
          rw [Array.getElem?_eq_getElem hl,List.getElem?_eq_getElem hlE] at hget'
          rw [Option.some.inj hget']; exact hE _ (List.getElem_mem hlE)
        · exact ⟨by omega,fun x hx => by have := hfrozen.2 x hx; omega⟩
      · rw [←hlast,hzero] at he
        omega
    · right
      obtain ⟨hf',hpres⟩ := hf.step path hstep
      have hkq : k < q.tokens.size := by have := hslots.1; omega
      have hmk := hpres k (by omega)
      rw [Array.getElem?_eq_getElem hk,Array.getElem?_eq_getElem hkq] at hmk
      refine ⟨k,hkq,hjk,?_,?_,hf'⟩
      · rw [Option.some.inj hmk]; exact hm
      · intro l hl h1 h2
        have hls : l < s.tokens.size := by omega
        have he := hpres l (by omega)
        rw [Array.getElem?_eq_getElem hls,Array.getElem?_eq_getElem hl] at he
        rw [Option.some.inj he]; exact hgap l hls h1 h2
  · obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path hstep
    by_cases hprej : j < p.tokens.size
    · have hk := (fn_inv_of_prefix path).2.2
      have hpslots := disp_slots hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hk)
      have hvp : p.tokens[j].val.completesFlowValue = true := by
        rcases hpslots.2 j hprej with he | ⟨_,he | he⟩
        · rwa [he] at hval
        · rw [he] at hval; cases hval
        · rw [he] at hval; cases hval
      obtain ⟨t,ht,hv,_⟩ := hP.mid (by omega) hprej
      rw [Array.getElem?_eq_getElem hprej] at ht
      rw [Option.some.inj ht] at hvp
      rcases hv with he | he <;> rw [he] at hvp <;> cases hvp
    · exact .inl (new_atom_last hpre hstep (by omega) hj hval)

lemma atom_exit_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) : AtomExit s := by
  induction path with
  | seed => exact atom_seed input
  | step hp hs ih => exact atom_exit_step hp hs ih

lemma raw_root_atom_follower {input : String} {raw : Array PT}
    (hs : scan input = .ok raw) {j : Nat} (hj : j < raw.size)
    (hv : raw[j].val.completesFlowValue = true) (hz : df raw 0 (j+1) = 0)
    (hfl : flowNesting raw (j+1) = 0) :
    ∃ k, ∃ hk : k < raw.size, j < k ∧ BoundaryMarker raw[k].val ∧
      ∀ l (hl : l < raw.size), j < l → l < k → raw[l].val = .placeholder := by
  have hscan := hs
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok raw at hscan
  obtain ⟨s,E,path,hend,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) hscan
  have hp : s.tokens.toList <+: raw.toList := ⟨E,he.symm⟩
  have hslots := prefix_slots hp
  have hsize := congrArg List.length he
  simp at hsize
  by_cases hjold : j < s.tokens.size
  · have hvold := hslots.2 j hjold
    have hget : s.tokens[j]? = raw[j]? := by
      rw [←Array.getElem?_toList,←Array.getElem?_toList,he,
        List.getElem?_append_left (by simpa using hjold)]
    rw [Array.getElem?_eq_getElem hjold,Array.getElem?_eq_getElem hj] at hget
    have hval : s.tokens[j].val.completesFlowValue = true := by rw [Option.some.inj hget,hv]
    have hmo := prefix_block_depth_monotone hslots (j+1) (by omega)
    have hnn := balanced_prefix_nonneg (balance_of_prefix path) (j+1)
    have hzero : df s.tokens 0 (j+1) = 0 := by omega
    have hflOld : flowNesting s.tokens (j+1) = 0 := by
      rwa [depth_kept (prefix_depth hp) (j+1) (by omega)] at hfl
    rcases atom_exit_prefix path j hjold hval hzero hflOld with hlast | ⟨k,hk,hjk,hm,hgap,_⟩
    · have hnext : j+1 < raw.size := by
        by_cases hh : j+1 < raw.size
        · exact hh
        have hjlast : j = raw.size-1 := by omega
        have he' := scan_last_is_streamEnd input raw hs (by omega)
        rw [←getElem!_pos raw _ (by omega),←hjlast,getElem!_pos raw _ hj] at he'
        rw [he'] at hv
        cases hv
      have hEidx : j+1-s.tokens.size < E.length := by omega
      have hgetN : raw[j+1]? = E[j+1-s.tokens.size]? := by
        rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simp;omega)]
        rfl
      rw [Array.getElem?_eq_getElem hnext,List.getElem?_eq_getElem hEidx] at hgetN
      have hvalN := hE _ (List.getElem_mem hEidx)
      have hvnext : raw[j+1].val = .blockEnd ∨ raw[j+1].val = .streamEnd := by rw [Option.some.inj hgetN]; exact hvalN
      refine ⟨j+1,hnext,by omega,?_,fun l _ ha hb => by omega⟩
      rcases hvnext with h | h
      · have hG := (scan_closed_blocks input raw hs).1
        have hnn := (hG (j+2)).1
        have hdep := df_eq_dep raw 0 (j+2)
        have hnil : dep [] = 0 := rfl
        simp only [Nat.zero_add,List.take_zero,hnil,Int.sub_zero] at hdep
        rw [←hdep,show j+2=j+1+1 by omega,df_step_token _ _ hnext,hz,h] at hnn
        simp [L4YAML.Proofs.StreamShape.wt] at hnn
      · exact .inr h
    ·
      have hkr : k < raw.size := by omega
      refine ⟨k,hkr,hjk,.inl ?_,?_⟩
      · have hget' : s.tokens[k]? = raw[k]? := by
          rw [←Array.getElem?_toList,←Array.getElem?_toList,he,
            List.getElem?_append_left (by simpa using hk)]
        rw [Array.getElem?_eq_getElem hk,Array.getElem?_eq_getElem hkr] at hget'
        rwa [←Option.some.inj hget']
      · intro l hl ha hb
        have hls : l < s.tokens.size := by omega
        have hget' : s.tokens[l]? = raw[l]? := by
          rw [←Array.getElem?_toList,←Array.getElem?_toList,he,
            List.getElem?_append_left (by simpa using hls)]
        rw [Array.getElem?_eq_getElem hls,Array.getElem?_eq_getElem hl] at hget'
        rw [←Option.some.inj hget']; exact hgap l hls ha hb
  · have hEidx : j-s.tokens.size < E.length := by omega
    have hget : raw[j]? = E[j-s.tokens.size]? := by
      rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simp;omega)]
      rfl
    rw [Array.getElem?_eq_getElem hj,List.getElem?_eq_getElem hEidx] at hget
    have hv' := hE _ (List.getElem_mem hEidx)
    rw [Option.some.inj hget] at hv
    rcases hv' with h | h <;> rw [h] at hv <;> cases hv

end L4YAML.Tests.Guards.RawRootAtomFollower
