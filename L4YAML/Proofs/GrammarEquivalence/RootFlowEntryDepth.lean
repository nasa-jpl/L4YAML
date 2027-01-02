module
public import L4YAML.Proofs.GrammarEquivalence.RootAliasClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.RootFlowEntryDepth
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FlowFollowTransport
set_option maxHeartbeats 5000000
lemma append_no_flow_entry {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, t ≠ .flowEntry)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) :
    b[j].val ≠ .flowEntry := by
  have eq := congrArg (fun l : List YamlToken => l[j]?) he
  rw [List.getElem?_append_right (by simpa [toks] using hlo)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
    Option.map_some,List.length_map,Array.length_toList] at eq
  exact hn _ (List.mem_of_getElem? eq.symm)

lemma append_tokens_no_flow_entry {a b : Array PT} {L : List PT}
    (he : b.toList = a.toList ++ L) (hn : ∀ t ∈ L, t.val ≠ .flowEntry)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) : b[j].val ≠ .flowEntry := by
  apply append_no_flow_entry (L := L.map Positioned.val) (by simp [toks,he]) ?_ hlo hj
  intro t hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hn u hu

lemma structural_no_flow_entry {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .flowEntry := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : (scanDocumentStart p).tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentStart,(unwindIndents p (-1)).currentPos⟩]) := by
      unfold scanDocumentStart
      simp [advanceN_preserves_tokens,ScannerState.emit,hE]; rfl
    apply append_tokens_no_flow_entry ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp []
    · obtain rfl : t = _ := by simpa using hm
      simp []
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : q.tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentEnd,(unwindIndents p (-1)).currentPos⟩]) := by
      rw [scanDocumentEnd_tokens_eq _ _ he]
      simp [ScannerState.emit,hE]; rfl
    apply append_tokens_no_flow_entry ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp []
    · obtain rfl : t = _ := by simpa using hm
      simp []
  · rcases scanDirective_toks hd with ht | ⟨t,ht,_,hv⟩
    · rw [ht] at hj; omega
    · -- Directives emit only version/tag directives, or no token.
      -- The exact scanner's quiet-output fact will be used below.
      unfold scanDirective at hd
      split at hd
      · contradiction
      · simp only [] at hd
        split at hd
        · split at hd
          · rename_i r hr
            have he := Except.ok.inj hd; subst he
            simp only [skipToEndOfLine_preserves_tokens] at hj ⊢
            unfold scanYamlDirective at hr
            simp only [bind,Except.bind] at hr
            repeat' split at hr
            all_goals try contradiction
            all_goals (simp only [Except.ok.injEq] at hr; subst hr)
            all_goals
              simp only [ScannerState.emitAt, skipWhitespace_preserves_tokens,
                collectVersionMinorLoop_preserves_tokens, collectVersionMajorLoop_preserves_tokens,
                collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj ⊢
            all_goals
              have hj' : j = p.tokens.size := by simp at hj; omega
              subst j
              simp []
          · contradiction
        · split at hd
          · split at hd
            · rename_i r hr
              have he := Except.ok.inj hd; subst he
              simp only [skipToEndOfLine_preserves_tokens] at hj ⊢
              unfold scanTagDirective at hr
              dsimp only [] at hr
              simp only [bind,Except.bind] at hr
              repeat' split at hr
              all_goals try contradiction
              all_goals (simp only [Except.ok.injEq] at hr; subst hr)
              all_goals
                simp only [ScannerState.emitAt, collectTagPrefixLoop_preserves_tokens,
                  skipWhitespace_preserves_tokens, collectTagHandleDirectiveLoop_preserves_tokens,
                  collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj ⊢
              all_goals
                have hj' : j = p.tokens.size := by simp at hj; omega
                subst j
                simp []
            · contradiction
          · simp only [Except.ok.injEq] at hd; subst hd
            simp [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
              collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj
            omega


lemma blockEntry_no_flow_entry {p q : ScannerState} (h : scanBlockEntry p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .flowEntry := by
  have ht := scanBlockEntry_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushSeq_toks p p.col).2 with he | he
    · apply append_tokens_no_flow_entry (L := [⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp []
    · apply append_tokens_no_flow_entry (L := [⟨p.currentPos,.blockSequenceStart,p.currentPos⟩,⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp []
  · rw [if_neg hf] at ht
    apply append_tokens_no_flow_entry (L := [⟨p.currentPos,.blockEntry,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp []

lemma key_no_flow_entry {p q : ScannerState} (h : scanKey p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .flowEntry := by
  have ht := scanKey_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushMap_toks p p.col).2 with he | he
    · apply append_tokens_no_flow_entry (L := [⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp []
    · apply append_tokens_no_flow_entry (L := [⟨p.currentPos,.blockMappingStart,p.currentPos⟩,⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp []
  · rw [if_neg hf] at ht
    apply append_tokens_no_flow_entry (L := [⟨p.currentPos,.key,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp []

lemma prepare_no_new_flow_entry {p : ScannerState} {j : Nat}
    (hlo : p.tokens.size ≤ j) (hj : j < (scanValuePrepare p).tokens.size) :
    (scanValuePrepare p).tokens[j]!.val ≠ .flowEntry := by
  by_cases hk : p.simpleKey.possible = true
  · by_cases hf : p.inFlow = false
    · by_cases hc : (p.simpleKey.pos.col : Int) > p.currentIndent
      · simp [scanValuePrepare,hk,hf,hc] at hj; omega
      · simp [scanValuePrepare,hk,hf,hc] at hj; omega
    · have ht : p.inFlow = true := by simpa using hf
      simp [scanValuePrepare,hk,ht] at hj; omega
  · cases he : p.explicitKeyLine with
    | some _ => simp [scanValuePrepare,hk,he] at hj; omega
    | none =>
      by_cases hf : p.inFlow = false
      · simp [scanValuePrepare,hk,he,hf] at hj ⊢
        rcases (pushMap_toks p p.col).2 with he | he
        · rw [he] at hj; omega
        · rw [he] at hj ⊢
          have e : j = p.tokens.size := by simp at hj; omega
          subst j
          rw [push_getElem!_top]
          simp []
      · have ht : p.inFlow = true := by simpa using hf
        simp [scanValuePrepare,hk,he,ht] at hj; omega

lemma value_no_flow_entry {p q : ScannerState} (h : scanValue p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) :
    q.tokens[j].val ≠ .flowEntry := by
  let k := scanValueClearKey p
  have htok : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  rw [←getElem!_pos q.tokens j hj]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h] at hj ⊢
  change j < ((scanValuePrepare k).tokens.push _).size at hj
  change ((scanValuePrepare k).tokens.push _)[j]!.val ≠ .flowEntry
  by_cases he : j < (scanValuePrepare k).tokens.size
  · rw [push_getElem!_below _ he]
    exact prepare_no_new_flow_entry (p:=k) (by rwa [htok]) he
  · have ej : j = (scanValuePrepare k).tokens.size := by simp at hj; omega
    rw [ej,push_getElem!_top]; simp



lemma comma_dispatch_level {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q))
    (hl : (vals q).getLast? = some .flowEntry) : 0 < p.flowLevel := by
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h)
    subst hs
    simp [scanFlowSequenceStart_vals] at hl
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hs := Option.some.inj (Except.ok.inj h)
            subst hs
            simp [scanFlowSequenceEnd_vals] at hl
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h)
        subst hs
        simp [scanFlowMappingStart_vals] at hl
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hs := Option.some.inj (Except.ok.inj h)
                subst hs
                simp [scanFlowMappingEnd_vals] at hl
        · split at h
          · split at h
            · simp at h
            · rename_i hzero
              simp at hzero
              omega
          · simp at h

lemma new_comma_producer {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : q.tokens[j].val = .flowEntry) :
    0 < p.flowLevel ∧ j = p.tokens.size := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact (structural_no_flow_entry hstr hlo hj hv).elim
  · obtain ⟨t,ht,_⟩ := flow_push_mark hflow
    have hsz := congrArg List.length ht
    simp [vals,toks,hadt] at hsz
    have hlast : (vals q).getLast? = some .flowEntry := by
      unfold vals toks
      rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
        show q.tokens.size-1=j by omega,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
      simp [hv]
    have hh := comma_dispatch_level hflow hlast
    have hadfl : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    exact ⟨hadfl ▸ hh,by omega⟩
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
    · exact (blockEntry_no_flow_entry he hlo' hj hv).elim
    · exact (key_no_flow_entry he hlo' hj hv).elim
    · exact (value_no_flow_entry he hlo' hj hv).elim
  · obtain ⟨t,ht,hplain⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    have hn : ∀ u ∈ [t], u ≠ .flowEntry := by
      intro u hu
      obtain rfl : u = t := by simpa using hu
      intro he; rw [he] at hplain; cases hplain
    exact (append_no_flow_entry ht hn hlo' hj hv).elim

def CommaDepth (s : ScannerState) : Prop :=
  ∀ j (hj : j < s.tokens.size), s.tokens[j].val = .flowEntry → 0 < flowNesting s.tokens j

lemma comma_depth_seed (input : String) : CommaDepth (scanSeed input) := by
  intro j hj hv
  have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact consumeBOM_preserves_tokens _
    · rfl
  have hj0 : j = 0 := by rw [he] at hj; simp [ScannerState.emit,ScannerState.mk'] at hj; omega
  subst j; simp [he,ScannerState.emit,ScannerState.mk'] at hv

lemma comma_depth_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q)) (ih : CommaDepth s) : CommaDepth q := by
  intro j hj hv
  have hslots := step_slots path step
  by_cases hold : j < s.tokens.size
  · have hv' : s.tokens[j].val = .flowEntry := by
      rcases hslots.2 j hold with he | ⟨_,he | he⟩
      · rwa [he] at hv
      · rw [he] at hv; cases hv
      · rw [he] at hv; cases hv
    rw [depth_kept (step_depth path step) j (by omega)]
    exact ih j hold hv'
  · obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
    have hak := (fn_inv_of_prefix path).2.2
    have hka := preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hak
    by_cases hpj : j < p.tokens.size
    · have hpslots := disp_slots hD hka
      have hvp : p.tokens[j].val = .flowEntry := by
        rcases hpslots.2 j hpj with he | ⟨_,he | he⟩
        · rwa [he] at hv
        · rw [he] at hv; cases hv
        · rw [he] at hv; cases hv
      obtain ⟨t,ht,hv',_⟩ := hP.mid (by omega) hpj
      rw [Array.getElem?_eq_getElem hpj] at ht
      rw [Option.some.inj ht] at hvp
      rcases hv' with he | he <;> rw [he] at hvp <;> cases hvp
    · obtain ⟨hlevel,he⟩ := new_comma_producer hpre step (by omega) hj hv
      have hfn := preprocess_preserves_FlowNestingInv s p c (fn_inv_of_prefix path).2.1 hpre
      unfold FlowNestingInv at hfn
      rw [depth_kept (disp_depth hD hka) j (by omega),he,hfn]
      exact hlevel

lemma comma_depth_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    CommaDepth s := by
  induction path with
  | seed => exact comma_depth_seed input
  | step hp hs ih => exact comma_depth_step hp hs ih

lemma raw_comma_depth {input : String} {raw : Array PT} (hs : scan input = .ok raw)
    {j : Nat} (hj : j < raw.size) (hv : raw[j].val = .flowEntry) : 0 < flowNesting raw j := by
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok raw at hs
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) hs
  have hp : s.tokens.toList <+: raw.toList := ⟨E,he.symm⟩
  by_cases h : j < s.tokens.size
  · have hslt := prefix_slots hp
    have hv' : s.tokens[j].val = .flowEntry := by
      rcases hslt.2 j h with he | ⟨_,he | he⟩
      · rwa [he] at hv
      · rw [he] at hv; cases hv
      · rw [he] at hv; cases hv
    rw [depth_kept (prefix_depth hp) j (by omega)]
    exact comma_depth_of_prefix path j h hv'
  · have hget : raw.toList[j]? = some raw[j] := by simp [Array.getElem?_toList,Array.getElem?_eq_getElem hj]
    rw [he,List.getElem?_append_right (by simpa using Nat.le_of_not_lt h)] at hget
    rcases hE _ (List.mem_of_getElem? hget) with he | he <;> rw [he] at hv <;> cases hv

lemma zero_flow_not_comma {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size)
    (hf : flowNesting ts i = 0) : ts[i].val ≠ .flowEntry := by
  intro hv
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    obtain ⟨j,hj,he,hkeep,hcount,hflow⟩ := filter_site raw i hi
    change i < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val = .flowEntry at hv
    change flowNesting (raw.filter keep) i = 0 at hf
    rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hj] at he
    have ho : raw[j].val = .flowEntry := by rwa [he] at hv
    have h := raw_comma_depth hraw hj ho
    omega
  · cases hs

end L4YAML.Tests.Guards.RootFlowEntryDepth
