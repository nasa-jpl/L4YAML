module
public import L4YAML.Proofs.GrammarEquivalence.DispatchRootEnd

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.RootBoundaryGuards
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.DispatchRootEnd
namespace L4YAML.Tests.Guards.RawRootBlockFollower

def Marker (t : YamlToken) : Prop := t = .documentStart ∨ t = .documentEnd

/-- A completed root block on a reachable prefix already has its marker,
and the entire intervening reservation prefix is frozen. -/
def RootExit (s : ScannerState) : Prop :=
  ∀ j (hj : j < s.tokens.size), s.tokens[j].val = .blockEnd →
    df s.tokens 0 (j+1) = 0 →
    ∃ k, ∃ hk : k < s.tokens.size, j < k ∧ Marker s.tokens[k].val ∧
      (∀ l (hl : l < s.tokens.size), j < l → l < k → s.tokens[l].val = .placeholder) ∧
      Frozen s (k+1)

lemma root_exit_seed (input : String) : RootExit (scanSeed input) := by
  intro j hj hv _
  have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens _
    · rfl
  have hj0 : j = 0 := by rw [he] at hj; simp [ScannerState.emit,ScannerState.mk'] at hj; omega
  subst j
  simp [he,ScannerState.emit,ScannerState.mk'] at hv

lemma rooted_blockEnd_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hroot : RootExit s) : RootExit q := by
  intro j hj hval hzero
  have hqpath : ScanPrefix input q := .step path hstep
  have hslots := step_slots path hstep
  by_cases hold : j < s.tokens.size
  · have hvalOld : s.tokens[j].val = .blockEnd := by
      rcases hslots.2 j hold with he | ⟨_,he | he⟩
      · rwa [he] at hval
      · rw [he] at hval; cases hval
      · rw [he] at hval; cases hval
    have hmo := prefix_block_depth_monotone hslots (j+1) (by omega)
    have hnn := balanced_prefix_nonneg (balance_of_prefix path) (j+1)
    have hzeroOld : df s.tokens 0 (j+1) = 0 := by omega
    obtain ⟨k,hk,hjk,hm,hgap,hf⟩ := hroot j hold hvalOld hzeroOld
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
      have hvalp : p.tokens[j].val = .blockEnd := by
        rcases hpslots.2 j hprej with he | ⟨_,he | he⟩
        · rwa [he] at hval
        · rw [he] at hval; cases hval
        · rw [he] at hval; cases hval
      have hmo := prefix_block_depth_monotone hpslots (j+1) (by omega)
      have hnn := balanced_prefix_nonneg (BalInv_preprocess s p c hpre (balance_of_prefix path)) (j+1)
      have hz : df p.tokens 0 (j+1) = 0 := by omega
      obtain ⟨t,ht,hm,hgap⟩ := pre_root_block_end path hpre hstep hP (by omega) hprej hvalp hz
      have hkq : p.tokens.size < q.tokens.size := by rw [ht]; simp
      have hlast : q.tokens.back? = some t := by rw [ht,Array.back?_push]
      have hp : p.indents.size ≤ 1 := by
        have hbal := BalInv_preprocess s p c hpre (balance_of_prefix path)
        have hzz : df p.tokens 0 p.tokens.size = 0 := by
          -- Every token after j is weightless.
          have hflat : ∀ k, j+1 ≤ k → k ≤ p.tokens.size → df p.tokens 0 k = 0 := by
            intro k h1 h2
            induction k using Nat.strongRecOn with
            | ind k ih =>
              by_cases he : k = j+1
              · rwa [he]
              · have hkk : k-1 < p.tokens.size := by omega
                have hh := ih (k-1) (by omega) (by omega) (by omega)
                rw [show k=(k-1)+1 by omega,df_step_token _ _ hkk,hh,hgap _ hkk (by omega)]
                rfl
          exact hflat _ (by omega) (Nat.le_refl _)
        have hdep := prepared_cut_depth path hpre
        rw [hzz] at hdep
        omega
      have hs : 1 < s.indents.size := by
        by_cases he : 1 < s.indents.size
        · exact he
        have hss : s.tokens.size < p.tokens.size := by omega
        have hfirst : s.tokens.size < s.tokens.size+n := by
          by_cases hn : n=0
          · rcases hP.key with ⟨he,_⟩ | hf
            · omega
            · have hslot := hf.slots j (by have := hf.size; omega)
              rw [Array.getElem?_eq_getElem hprej] at hslot
              rw [Option.some.inj hslot] at hvalp
              cases hvalp
          · omega
        obtain ⟨u,hu,huv,_⟩ := hP.ends s.tokens.size (Nat.le_refl _) hfirst
        rw [Array.getElem?_eq_getElem hss] at hu
        have hnn := balanced_prefix_nonneg (BalInv_preprocess s p c hpre (balance_of_prefix path)) (s.tokens.size+1)
        rw [df_step_token _ _ hss,Option.some.inj hu,huv,
          pre_prefix_depth_eq hP _ (Nat.le_refl _),actual_cut_depth path] at hnn
        simp [L4YAML.Proofs.StreamShape.wt] at hnn
        omega
      have hdisp : q = scanDocumentStart p ∨ scanDocumentEnd p = .ok q := by
        rcases root_unwind_dispatch path hpre hstep hs hp with h | h
        · exact .inl h.2
        · exact .inr h.2
      have hf := frozen_document_marker hqpath hlast hm hdisp
      refine ⟨p.tokens.size,hkq,by omega,?_,?_,?_⟩
      · rw [←getElem!_pos q.tokens _ hkq,ht,push_getElem!_top]
        exact hm
      · intro l hl h1 h2
        rw [←getElem!_pos q.tokens _ hl,ht,push_getElem!_below _ h2,getElem!_pos p.tokens _ h2]
        exact hgap l h2 h1
      · have he : p.tokens.size+1=q.tokens.size := by rw [ht]; simp
        rwa [he]
    · obtain ⟨hk,hm,hf⟩ := dispatch_root_block_end path hpre hstep (by omega) hj hval hzero
      exact ⟨j+1,hk,by omega,hm,fun l _ h1 h2 => by omega,⟨by omega,fun k hk => by have := hf.2 k hk; omega⟩⟩

lemma root_exit_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) : RootExit s := by
  induction path with
  | seed => exact root_exit_seed input
  | step hp hs ih => exact rooted_blockEnd_step hp hs ih

def BoundaryMarker (t : YamlToken) : Prop := Marker t ∨ t = .streamEnd

/-- Universal scanner-output theorem: every root-closing blockEnd has a
document boundary as its next real token, including the EOF unwind. -/
lemma raw_root_block_follower {input : String} {raw : Array PT}
    (hs : scan input = .ok raw) {j : Nat} (hj : j < raw.size)
    (hv : raw[j].val = .blockEnd) (hz : df raw 0 (j+1) = 0) :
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
    have hval : s.tokens[j].val = .blockEnd := by rw [Option.some.inj hget,hv]
    have hmo := prefix_block_depth_monotone hslots (j+1) (by omega)
    have hnn := balanced_prefix_nonneg (balance_of_prefix path) (j+1)
    have hzero : df s.tokens 0 (j+1) = 0 := by omega
    obtain ⟨k,hk,hjk,hm,hgap,_⟩ := root_exit_of_prefix path j hjold hval hzero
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
  · have hnext : j+1 < raw.size := by
      by_cases hh : j+1 < raw.size
      · exact hh
      have hjlast : j = raw.size-1 := by omega
      have hlast := scan_last_is_streamEnd input raw hs (by omega)
      rw [←getElem!_pos raw _ (by omega),←hjlast,getElem!_pos raw _ hj,hv] at hlast
      cases hlast
    have hEidx : j+1-s.tokens.size < E.length := by omega
    have hget : raw[j+1]? = E[j+1-s.tokens.size]? := by
      rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simp;omega)]
      rfl
    rw [Array.getElem?_eq_getElem hnext,List.getElem?_eq_getElem hEidx] at hget
    have hval := hE _ (List.getElem_mem hEidx)
    have hrawval : raw[j+1].val = .blockEnd ∨ raw[j+1].val = .streamEnd := by rw [Option.some.inj hget]; exact hval
    refine ⟨j+1,hnext,by omega,?_ ,fun l _ ha hb => by omega⟩
    rcases hrawval with h | h
    · have hG := (scan_closed_blocks input raw hs).1
      have hnn := (hG (j+2)).1
      have hdep := df_eq_dep raw 0 (j+2)
      have hnil : dep [] = 0 := rfl
      simp only [Nat.zero_add,List.take_zero,hnil,Int.sub_zero] at hdep
      rw [←hdep,show j+2=j+1+1 by omega,df_step_token _ _ hnext,hz,h] at hnn
      simp [L4YAML.Proofs.StreamShape.wt] at hnn
    · exact .inr h

end L4YAML.Tests.Guards.RawRootBlockFollower
