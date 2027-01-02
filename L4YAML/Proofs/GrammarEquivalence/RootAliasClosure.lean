module
public import L4YAML.Proofs.GrammarEquivalence.RootAliasPredecessor
public import L4YAML.Proofs.GrammarEquivalence.RootPropertyParserDepth

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FilteredRootBlockFollower
open L4YAML.Tests.Guards.RawRootAtomFollower
open L4YAML.Tests.Guards.RawAliasOrigin
open L4YAML.Tests.Guards.RootAliasPredecessor
open L4YAML.Tests.Guards.AliasDispatchColon
open L4YAML.Tests.Guards.RootAliasDepth
open L4YAML.Tests.Guards.RootPropertyRun
open L4YAML.Proofs.ParserWellBehaved
namespace L4YAML.Tests.Guards.RootAliasClosure

/-- At the document root, a property cannot be immediately followed
by an alias in a successful final scanner output. This is the full
actual-scan refutation of the parser's otherwise-empty property case. -/
lemma raw_root_no_prop_alias {input : String} {raw : Array PT}
    (hraw : scan input = .ok raw) {j k : Nat} (hj : j < raw.size) (hk : k < raw.size)
    (hgap : Gap raw j k) (hp : raw[j].val.isNodeProperty = true)
    (ha : isAlias raw[k].val = true)
    (hf : flowNesting raw (k+1) = 0) (hb : df raw 0 (k+1) = 0) : False := by
  obtain ⟨end_,⟨s,p,q,path,step,hpre,hdis,hsize,hget,htail⟩,_,hpref,_⟩ :=
    raw_alias_origin hraw (Array.getElem?_eq_getElem hk) ha
  have hqpath : ScanPrefix input q := .step path step
  have hslots := slots_trans (tail_slots hqpath htail).2 (prefix_slots hpref)
  have hdepth := depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref)
  have hroot : df raw 0 q.tokens.size = 0 := by rwa [←hsize]
  have hbase : q.indents.size ≤ 1 := by
    have hm := prefix_block_depth_monotone hslots q.tokens.size (Nat.le_refl _)
    rw [hroot,actual_cut_depth hqpath] at hm
    omega
  have hflow : q.flowLevel = 0 := by
    have he := (fn_inv_of_prefix hqpath).2.1
    unfold FlowNestingInv at he
    rw [←hsize,←depth_kept hdepth (k+1) (by omega),hf] at he
    exact he.symm
  have hqin : q.inFlow = false := by simp [ScannerState.inFlow,hflow]
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  obtain ⟨t,ht,_⟩ := dispatchContent_pushPlain (adOf p) '*' q hdis
  have hsz := congrArg List.length ht
  simp [vals,toks,hadtok] at hsz
  have hkP : k = p.tokens.size := by omega
  have hprev := alias_prev_reader path hpre step htail hpref hj hkP hgap hp
  have hc := alias_dispatch_colon hdis hprev hqin
  have hflP : p.flowLevel = 0 := by
    have he := dispatchContent_preserves_flowLevel _ _ _ hdis
    have had : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    rw [had,hflow] at he; exact he.symm
  have hpf : p.inFlow = false := by simp [ScannerState.inFlow,hflP]
  have hsf : s.inFlow = false := by
    unfold ScannerState.inFlow
    rw [←L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hpre,hflP]; rfl
  have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hsf hpre
  have hadnic : (adOf p).needIndentCheck = false := by unfold adOf; split <;> exact hnic
  have hqnic := dispatchContent_needIndentCheck_false hdis (by decide) (by decide) (by decide) (by decide) hadnic
  have hki : k < q.tokens.size := by omega
  have hcomp : q.tokens[k].val.completesFlowValue = true := by
    rw [Array.getElem?_eq_getElem hki] at hget
    rw [Option.some.inj hget]
    cases hv : raw[k].val <;> simp_all [isAlias,YamlToken.completesFlowValue]
  have hnode := atom_last_node hki hcomp hsize
  have hpositive := colon_raises_final_cut hqpath hraw hbase hflow hnode hqnic hc
  omega

lemma root_no_prop_alias {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i+1 < ts.size)
    (hb : df ts 0 i = 0) (hf : flowNesting ts i = 0)
    (hp : (ts[i]'(by omega)).val.isNodeProperty = true)
    (ha : isAlias ts[i+1].val = true) : False := by
  have hi0 : i < ts.size := by omega
  have hw : L4YAML.Proofs.StreamShape.wt (some ts[i+1].val) = 0 := by
    cases ht : ts[i+1].val <;> simp_all [isAlias,L4YAML.Proofs.StreamShape.wt]
  have hb2 : df ts 0 (i+2) = 0 := by
    rw [show i+2=i+1+1 by omega,df_step_token _ _ hi,df_step_token _ _ hi0,hb,
      prop_weightless hp,hw]; rfl
  have hf1 := prop_preserves_flow hi0 hp
  have hf2 : flowNesting ts (i+2) = 0 := by
    rw [show i+2=i+1+1 by omega]
    have hstep := L4YAML.Tests.Guards.TypedDepthBridge.depth_step (i+1) hi
    rw [hf1,hf] at hstep
    cases ht : ts[i+1].val <;> simp_all [isAlias,depthStep]
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i < (raw.filter keep).size at hi0
    change i+1 < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val.isNodeProperty = true at hp
    change isAlias (raw.filter keep)[i+1].val = true at ha
    change df (raw.filter keep) 0 (i+2) = 0 at hb2
    change flowNesting (raw.filter keep) (i+2) = 0 at hf2
    obtain ⟨j,hj⟩ := filter_site raw i hi0
    obtain ⟨k,hk⟩ := filter_site raw (i+1) hi
    have hgap := filter_gap hj hk
    have hpropJ : (raw[j]'hj.1).val.isNodeProperty = true := by
      have he := hj.2.1
      rw [getElem!_pos (raw.filter keep) _ hi0,getElem!_pos raw _ hj.1] at he
      rwa [he] at hp
    have haliasK : isAlias (raw[k]'hk.1).val = true := by
      have he := hk.2.1
      rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hk.1] at he
      rwa [he] at ha
    have hfraw : flowNesting raw (k+1) = 0 := by
      have hstep := L4YAML.Tests.Guards.TypedDepthBridge.depth_step k hk.1
      have hfilt := L4YAML.Tests.Guards.TypedDepthBridge.depth_step (i+1) hi
      rw [hk.2.2.2.2] at hfilt
      have he := hk.2.1
      rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hk.1] at he
      rw [he] at hfilt
      change flowNesting (raw.filter keep) (i+1+1) = _ at hfilt
      rw [hf2] at hfilt
      exact hstep.trans hfilt.symm
    have hkeep : keep (raw.toList[k]'(by simpa using hk.1)) = true := by
      have he := hk.2.2.1
      rw [getElem!_pos raw k hk.1] at he
      exact he
    have hc := count_succ_true raw.toList keep k (by simpa using hk.1) hkeep
    have hz := df_filter_count raw (k+1) (by have := hk.1; omega)
    rw [hc,←hk.2.2.2.1,show i+1+1=i+2 by omega,hb2] at hz
    exact raw_root_no_prop_alias hraw hj.1 hk.1 hgap hpropJ haliasK hfraw hz
  · cases hs

end L4YAML.Tests.Guards.RootAliasClosure
