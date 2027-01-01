module
public import L4YAML.Proofs.GrammarEquivalence.FlowFollowTransport

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowFollowTransport
namespace L4YAML.Tests.Guards.FlowAlphabet

def Allowed (t : YamlToken) : Prop :=
  plainTok t = true ∨ isBracket t = true ∨ t = .flowEntry ∨ t = .key ∨ t = .value ∨ t = .placeholder

def Alphabet (ts : Array PT) : Prop :=
  ∀ i (hi : i < ts.size), 0 < flowNesting ts i → Allowed ts[i].val

lemma old_allowed {a b : Array PT}
    (hslot : SlotTransport a b) (hdep : DepthKept a b)
    (hb : TopBlocks b) (ha : Alphabet a)
    (i : Nat) (hi : i < a.size) (hbi : i < b.size)
    (hd : 0 < flowNesting b i) : Allowed b[i].val := by
  have he := depth_kept hdep i (by omega)
  obtain ⟨_,hslot⟩ := hslot
  rcases hslot i hi with hv | ⟨_,hv | hv⟩
  · rw [hv]
    exact ha i hi (by omega)
  · exact .inr (.inr (.inr (.inl hv)))
  · have hz := hb i hbi hv
    omega

lemma pre_alphabet {s p : ScannerState} {n : Nat} {c : Char}
    (h : Pre s p n) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hb : TopBlocks s.tokens) (hfn : FlowNestingInv s) (ha : Alphabet s.tokens) :
    Alphabet p.tokens := by
  intro j hj hflow
  by_cases hold : j < s.tokens.size
  · exact old_allowed (pre_slots h) (pre_depth h) (pre_blocks h hb) ha j hold hj hflow
  · have hdep := extend_depth (pre_depth h) j (by omega) (fun k hk1 hk2 hk3 => by
      obtain ⟨t,ht,hv,-⟩ := h.mid hk1 hk3
      rw [Array.getElem?_eq_getElem hk3] at ht
      rw [Option.some.inj ht]
      rcases hv with h | h <;> rw [h] <;> simp)
    rw [hfn] at hdep
    have hflowS : s.inFlow = true := by
      unfold ScannerState.inFlow
      simp only [decide_eq_true_eq]
      omega
    rcases preprocess_tokens_of_inFlow hflowS hpre with he | ⟨t,ht,he⟩
    · have hlt : j < s.tokens.size := by rwa [←he]
      omega
    · have hsz : j < (s.tokens.push t |>.push t).size := by rw [←he]; exact hj
      have hjCases : j = s.tokens.size ∨ j = s.tokens.size+1 := by simp only [Array.size_push] at hsz; omega
      have hp : p.tokens[j]!.val = .placeholder := by
        rw [he]
        rcases hjCases with rfl | rfl
        · rw [push_getElem!_below _ (by simp [Array.size_push]),push_getElem!_top]
          exact ht
        · have e : s.tokens.size+1 = (s.tokens.push t).size := by simp
          rw [e,push_getElem!_top]
          exact ht
      rw [getElem!_pos p.tokens j hj] at hp
      exact .inr (.inr (.inr (.inr (.inr hp))))

lemma flow_push_allowed {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q)) :
    ∃ t, vals q = vals p ++ [t] ∧ Allowed t := by
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h)
    subst hs
    exact ⟨_,scanFlowSequenceStart_vals p,.inr (.inl rfl)⟩
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hs := Option.some.inj (Except.ok.inj h)
            subst hs
            exact ⟨_,scanFlowSequenceEnd_vals p,.inr (.inl rfl)⟩
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h)
        subst hs
        exact ⟨_,scanFlowMappingStart_vals p,.inr (.inl rfl)⟩
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hs := Option.some.inj (Except.ok.inj h)
                subst hs
                exact ⟨_,scanFlowMappingEnd_vals p,.inr (.inl rfl)⟩
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i sfe hfe
                have hs := Option.some.inj (Except.ok.inj h)
                subst hs
                exact ⟨_,L4YAML.Proofs.BlockBalance.scanFlowEntry_vals p _ hfe,.inr (.inr (.inl rfl))⟩
          · simp at h

lemma last_allowed_of_step {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hpf : p.inFlow = true) :
    ∃ t, (vals q).getLast? = some t ∧ Allowed t := by
  have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hs : s.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hpf
  have ha := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hs)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  obtain ⟨p',c',he,harms⟩ := step_arms hscan
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · exact (dispatchStructural_inFlow_no_success p q c hpf ha hstruct).elim
  · obtain ⟨t,ht,hallow⟩ := flow_push_allowed hflow
    exact ⟨t,by simp [ht],hallow⟩
  · have hfa : (adOf p).inFlow = true := hadflow.trans hpf
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · unfold scanNextToken_dispatchBlockIndicators at hblock
      simp [hfa,pure,Except.pure] at hblock
    · have he := scanKey_inFlow_tokens hfa e
      exact ⟨.key,by simp [vals,toks,he],.inr (.inr (.inr (.inl rfl)))⟩
    · exact ⟨.value,by simp [scanValue_vals _ _ e],.inr (.inr (.inr (.inr (.inl rfl))))⟩
  · obtain ⟨t,ht,ha⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    exact ⟨t,by simp [ht],.inl ha⟩

lemma disp_alphabet {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (hb : TopBlocks q.tokens) (ha : Alphabet p.tokens) : Alphabet q.tokens := by
  intro j hj hflow
  by_cases hold : j < p.tokens.size
  · exact old_allowed (disp_slots hD hk) (disp_depth hD hk) hb ha j hold hj hflow
  · obtain ⟨_,hsize⟩ := actual_positive_append path hpre hscan hD hk hfn j (by omega) hj hflow
    have hpf := flow_of_single_append hD hk hfn hsize j (by omega) hj hflow
    obtain ⟨t,ht,ha⟩ := last_allowed_of_step path hpre hscan hpf
    have hlast : (vals q).getLast? = some q.tokens[j].val := by
      unfold vals toks
      rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
        show q.tokens.size-1 = j by omega,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
      rfl
    rw [hlast] at ht
    exact (Option.some.inj ht).symm ▸ ha

lemma alphabet_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hf : Alphabet s.tokens)
    (h : scanNextToken s = .ok (some q)) : Alphabet q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  have hb := (top_of_prefix path).2
  have hbf := (top_of_prefix (path.step h)).2
  have hPfollow := pre_alphabet hP hpre hb hfn hf
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have fin : Disp p q → Alphabet q.tokens := fun hD =>
    disp_alphabet path hpre h hD hkaP hfnP hbf hPfollow
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : L4YAML.Proofs.FlowSync.FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := L4YAML.Proofs.FlowSync.FlowSync_preprocess s p c hpre hsync
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  rcases harm with hstruct | hflow | hblock | ⟨hstruct,hcontent⟩
  · rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [L4YAML.Tests.Guards.TopKeyTransport.stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow, hfl] using hnf) hpre
      exact fin (disp_docStart (docStart_line hcp hat hnic) hst)
    · exact fin (disp_docEnd he)
    · exact fin (disp_directive hd)
  · exact fin (disp_ad (disp_flow hflow))
  · refine fin (disp_ad ?_)
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact fin (disp_ad (disp_content hcontent))

lemma alphabet_seed (input : String) : Alphabet (scanSeed input).tokens := by
  have hs : Alphabet ((ScannerState.mk' input).emit .streamStart).tokens := by
    intro i hi hd
    have hiz : i = 0 := by
      simp [ScannerState.emit,ScannerState.mk'] at hi
      omega
    subst i
    simp [flowNesting,flowNesting.go] at hd
  unfold scanSeed
  split
  · rw [consumeBOM_preserves_tokens]
    exact hs
  · exact hs

lemma alphabet_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Alphabet s.tokens := by
  induction path with
  | seed => exact alphabet_seed input
  | step prev h ih => exact alphabet_step prev ih h

lemma alphabet_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) :
    Alphabet ts := by
  have hmatch := scan_FlowBracketsMatched input ts h
  have hb := top_raw h
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hf := alphabet_of_prefix path
  have hsz : s.tokens.size ≤ ts.size := by
    have hlen := congrArg List.length he
    simp at hlen
    omega
  have hpre : ∀ j (hj : j < s.tokens.size), (ts[j]'(by omega)).val = s.tokens[j].val := by
    intro j hj
    have e : ts.toList[j]'(by simpa using (show j < ts.size by omega)) = s.tokens.toList[j]'(by simpa using hj) := by
      grind only [List.getElem_append_left]
    exact congrArg Positioned.val e
  have hslots : SlotTransport s.tokens ts := ⟨hsz,fun j hj => .inl (hpre j hj)⟩
  have hdep : DepthKept s.tokens ts := ⟨hsz,fun j hj d => by rw [hpre j hj]⟩
  have hnew : ∀ j, s.tokens.size ≤ j → (hj : j < ts.size) → isBracket ts[j].val = false := by
    intro j hleft hj
    have hm : ts[j] ∈ E := by
      have hmem := List.getElem_mem (l := E) (n := j-s.tokens.size) (by
        have hlen := congrArg List.length he; simp at hlen; omega)
      have heq : ts[j] = E[j-s.tokens.size]'(by
        have hlen := congrArg List.length he; simp at hlen; omega) := by
        change ts.toList[j]'(by simpa using hj) = _
        have hleft' : s.tokens.toList.length ≤ j := by simpa using hleft
        have e : ts.toList[j]? = E[j-s.tokens.size]? := by
          rw [he,List.getElem?_append_right hleft']
          rfl
        have hj' : j < ts.toList.length := by simpa using hj
        have hr : j-s.tokens.size < E.length := by
          have hlen := congrArg List.length he; simp at hlen; omega
        rw [List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hr] at e
        exact Option.some.inj e
      rwa [heq]
    rcases hE _ hm with hh | hh <;> rw [hh] <;> rfl
  have noFlow (j : Nat) (hlo : s.tokens.size ≤ j) : flowNesting ts j = flowNesting s.tokens s.tokens.size := by
    apply extend_depth hdep j hlo
    intro k hk1 _ hk3
    have hk := hnew k hk1 hk3
    cases heq : ts[k].val <;> simp_all [isBracket]
  have hz : flowNesting s.tokens s.tokens.size = 0 := by
    rw [←noFlow ts.size hsz]
    exact hmatch
  intro j hj hflow
  by_cases hold : j < s.tokens.size
  · exact old_allowed hslots hdep hb hf j hold hj hflow
  · have hzero := noFlow j (by omega)
    omega

lemma alphabet_filtered {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts) :
    Alphabet ts := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    intro i hi hflow
    let p := fun (t : PT) => t.val != YamlToken.placeholder
    let filtered := raw.filter p
    have hi_list : i < (raw.toList.filter p).length := by
      rwa [←Array.toList_filter, show (raw.filter p).toList.length = (raw.filter p).size from rfl]
    obtain ⟨j,hj_lt,val_eq,p_j,count_eq⟩ := list_filter_origIdx raw.toList p i hi_list
    have hj_arr : j < raw.size := by simpa using hj_lt
    have val_eq_arr : filtered[i] = raw[j] := by
      have hi_list2 : i < (raw.filter p).toList.length := by
        rwa [show (raw.filter p).toList.length = (raw.filter p).size from rfl]
      have hj_list2 : j < raw.toList.length := by simpa using hj_arr
      show (raw.filter p).toList[i]'hi_list2 = raw.toList[j]'hj_list2
      simp only [Array.toList_filter]; exact val_eq
    have h_nest_eq : flowNesting filtered i = flowNesting raw j := by
      unfold flowNesting
      rw [count_eq]
      exact (flowNesting_go_filter_equiv raw j (by omega) 0).symm
    have h := alphabet_raw hraw j hj_arr (by rwa [←h_nest_eq])
    change Allowed filtered[i].val
    rw [val_eq_arr]
    exact h
  · cases hs


end L4YAML.Tests.Guards.FlowAlphabet
