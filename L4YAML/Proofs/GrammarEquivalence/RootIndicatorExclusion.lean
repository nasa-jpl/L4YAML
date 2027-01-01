module
public import L4YAML.Proofs.GrammarEquivalence.RootAtomicParser

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.IndentStackBase
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.RootAtomColon
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.FilteredRootBlockFollower
open L4YAML.Tests.Guards.FrozenKeyPrefix
namespace L4YAML.Tests.Guards.RootIndicatorExclusion

lemma replay_prefix_len {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (n : Nat) (hn : n ≤ ts.size) :
    ((replayL (ts.toList.take n)).length : Int) = df ts 0 n := by
  induction n with
  | zero => simp [replayL]
  | succ k ih =>
    have hk : k < ts.size := by omega
    have h := ih (by omega)
    rw [List.take_add_one,List.getElem?_eq_getElem (by simpa using hk),Option.toList_some,replayL_append]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [df_step_token _ _ hk]
    change ((act (replayL (ts.toList.take k)) ts[k]).length : Int) =
      df ts 0 k + L4YAML.Proofs.StreamShape.wt (some ts[k].val)
    have hnn := L4YAML.Tests.Guards.RootDepthBasis.scanned_block_nonneg hs (k+1)
    rw [df_step_token _ _ hk] at hnn
    cases ht : ts[k].val <;> simp_all [act,L4YAML.Proofs.StreamShape.wt,List.length_dropLast]
    all_goals omega

lemma zero_depth_not_key {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size)
    (hb : df ts 0 i = 0) (hf : flowNesting ts i = 0) : ts[i].val ≠ .key := by
  intro he
  have hdep := replay_prefix_len hs (i+1) (by omega)
  rw [df_step_token _ _ hi,hb,he] at hdep
  simp [L4YAML.Proofs.StreamShape.wt] at hdep
  have hr := filtered_key_owner hs hi he hf
  rw [hdep] at hr
  cases hr

lemma prepared_value_has_block {p q : ScannerState}
    (hb : SentinelBase p) (hs : Sound p) (hf : p.inFlow = false)
    (h : scanValue p = .ok q) : 1 < q.indents.size := by
  have hi := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq h
  by_cases hroot : p.indents.size ≤ 1
  · have hfl : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
    have hek := sentinel_no_explicit hb hs hroot hfl
    have hci := hb.currentIndent_of_size_le_one hroot
    have hsz : p.indents.size = 1 := by have := hb.size_pos; omega
    rw [scanValueClearKey_id_of_ek_none hek] at hi
    unfold scanValuePrepare at hi
    by_cases hk : p.simpleKey.possible = true
    · have hgt : (p.simpleKey.pos.col : Int) > p.currentIndent := by rw [hci]; omega
      simp [hk,hf,hgt] at hi
      rw [hi,Array.size_push,hsz]; decide
    · simp [hk,hf,hek] at hi
      rw [hi]
      unfold pushMappingIndent
      have hgt : (p.col : Int) > p.currentIndent := by rw [hci]; omega
      simp [hgt,hsz,ScannerState.emit]
  · let k := scanValueClearKey p
    have hki : k.indents = p.indents := by
      rcases L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear p with he | he <;> change (scanValueClearKey p).indents = p.indents <;> rw [he]
    change q.indents = (scanValuePrepare k).indents at hi
    rw [hi]
    unfold scanValuePrepare
    repeat' split
    all_goals try (simp [hki]; omega)
    unfold pushMappingIndent
    split <;> simp [ScannerState.emit,hki] <;> omega

lemma zero_depth_not_value {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size)
    (hb : df ts 0 i = 0) (hf : flowNesting ts i = 0) : ts[i].val ≠ .value := by
  intro hv
  obtain ⟨raw,j,v,s,p,q,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,hc,hscan,hpf,hjlast,hqv,htail,hprefix,_⟩ :=
    block_value_origin hs hi hv hf
  have hqpath : ScanPrefix input q := .step hpath hstep
  have hb' := preprocess_base hpre (base_of_prefix hpath)
  have sB := scanBundle_of_prefix hpath
  have hpSound := L4YAML.Proofs.PendingKeySound.preprocess_sound hpre sB.sound sB.mono
  have hadbase : SentinelBase (adOf p) := by unfold adOf; split <;> exact hb'
  have hadSound : Sound (adOf p) := by
    unfold adOf; split
    · exact hpSound.of_eq rfl rfl rfl rfl rfl rfl
    · exact hpSound
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
  have hpos := prepared_value_has_block hadbase hadSound hadf hscan
  have hcut := actual_cut_depth hqpath
  have hslots := slots_trans (tail_slots hqpath htail).2 (prefix_slots hprefix)
  have hmo := prefix_block_depth_monotone hslots q.tokens.size (Nat.le_refl _)
  have hjr := hj.1
  have hjl : j < raw.toList.length := by simpa using hjr
  have hkeep : keep raw.toList[j] = true := by
    have hk := hj.2.2.1
    rw [getElem!_pos raw j hj.1] at hk
    exact hk
  have hcount := count_succ_true raw.toList keep j hjl hkeep
  have hdf := df_filter_count raw (j+1) (by have := hj.1; omega)
  rw [hcount,←hj.2.2.2.1,←hts,df_step_token _ _ hi,hb,hv] at hdf
  simp [L4YAML.Proofs.StreamShape.wt] at hdf
  rw [←hjlast,hdf] at hmo
  rw [←hjlast] at hcut
  omega

end L4YAML.Tests.Guards.RootIndicatorExclusion
