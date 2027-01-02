module
public import L4YAML.Proofs.GrammarEquivalence.TopKeyTransport
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepAssembly
public import L4YAML.Proofs.Scanner.FlowReplay

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopKeyTransport
namespace L4YAML.Tests.Guards.AllBlockTop
set_option maxHeartbeats 4000000

def TopBlocks (ts : Array PT) : Prop :=
  ∀ j (hj : j < ts.size), (ts[j].val = .blockMappingStart ∨ ts[j].val = .blockSequenceStart) → flowNesting ts j = 0

lemma pre_depth {s p : ScannerState} {n : Nat} (h : Pre s p n) : DepthKept s.tokens p.tokens := by
  refine ⟨h.size_le, fun j hj d => ?_⟩
  obtain e := h.old j hj
  rw [Array.getElem?_eq_getElem (by have := h.size_le; omega), Array.getElem?_eq_getElem hj] at e
  rw [Option.some.inj e]

lemma disp_depth {p q : ScannerState} (h : Disp p q) (hk : AllKeysPlaceholderInv p) :
    DepthKept p.tokens q.tokens := by
  refine ⟨h.size, fun j hj d => ?_⟩
  rcases h.old j hj with e | ⟨hp,v,hq,hv⟩
  · rw [Array.getElem?_eq_getElem (by have := h.size; omega),Array.getElem?_eq_getElem hj] at e
    rw [Option.some.inj e]
  · rw [Array.getElem?_eq_getElem (by have := h.size; omega)] at hq
    have e := Option.some.inj hq
    rw [e]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _, _⟩
    · rw [(hk.1 hp).2.2.2 hj]; rfl
    · rw [(hk.1 hp).2.2.1 hj]; rfl

lemma pre_keys {s p : ScannerState} {n : Nat} (h : Pre s p n)
    (hs : TopKeys s) (hf : FlowNestingInv s) (hl : p.flowLevel = s.flowLevel) : TopKeys p := by
  have hd := pre_depth h
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases h.key with ⟨_,hk⟩ | fresh
    · rw [hk]
      exact (hs.active (hl ▸ hz)).keep hd
    · intro _
      refine ⟨by rw [fresh.idx,fresh.size]; omega, ?_⟩
      rw [fresh.idx]
      have he := extend_depth hd (s.tokens.size+n) (by omega) (fun j hj hlt hsize => by
        obtain ⟨t,he,hv,-⟩ := h.ends j hj hlt
        rw [Array.getElem?_eq_getElem hsize] at he
        rw [Option.some.inj he,hv]
        simp)
      exact he.trans (hf.trans (hl.symm.trans hz))
  · rw [h.stack] at hz ⊢
    exact (hs.parked hz).keep hd

lemma pre_blocks {s p : ScannerState} {n : Nat} (h : Pre s p n) (hb : TopBlocks s.tokens) :
    TopBlocks p.tokens := by
  intro j hj he
  by_cases ho : j < s.tokens.size
  · have e := h.old j ho
    rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem ho] at e
    refine (depth_kept (pre_depth h) j (by omega)).trans (hb j ho ?_)
    rw [←Option.some.inj e]; exact he
  · obtain ⟨t,ht,hv,-⟩ := h.mid (by omega) hj
    rw [Array.getElem?_eq_getElem hj] at ht
    rw [Option.some.inj ht] at he
    rcases hv with h | h <;> rw [h] at he <;> rcases he with he | he <;> cases he

lemma disp_blocks {p q : ScannerState} (h : Disp p q) (hk : AllKeysPlaceholderInv p)
    (hb : TopBlocks p.tokens) (hz : TopKeys p) (hf : FlowNestingInv p) : TopBlocks q.tokens := by
  intro j hj he
  have hd := disp_depth h hk
  by_cases ho : j < p.tokens.size
  · rcases h.old j ho with e | ⟨hp,v,hq,hv⟩
    · rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem ho] at e
      refine (depth_kept hd j (by omega)).trans (hb j ho ?_)
      rw [←Option.some.inj e]; exact he
    · rw [Array.getElem?_eq_getElem hj] at hq
      rw [Option.some.inj hq] at he
      rcases hv with ⟨rfl,_⟩ | ⟨rfl,hidx,_,bms⟩
      · rcases he with he | he <;> cases he
      · have hzero : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using bms.1
        rw [hidx]
        exact (depth_kept hd _ (hz.active hzero hp).1).trans (hz.active hzero hp).2
  · have hs : BlockStartAt q.tokens j := by
      unfold BlockStartAt valAt
      rw [Array.getElem?_eq_getElem hj]
      rcases he with he | he
      · right; simp [he]
      · left; simp [he]
    rcases h.kind with ⟨_,hm⟩ | ⟨_,_,hb⟩
    · exact (marker_new hm (by omega) hj hs).elim
    · obtain ⟨hidx,bms,_,_⟩ := hb j (by omega) hs
      subst j
      have hzero : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using bms.1
      exact (depth_kept hd _ (Nat.le_refl _)).trans (hf.trans hzero)


lemma keyMove_ad {p q : ScannerState} (hm : KeyMove (adOf p) q) : KeyMove p q := by
  unfold adOf at hm
  split at hm <;> exact hm

lemma keyMove_structural {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q)) : KeyMove p q := by
  left
  refine ⟨dispatchStructural_preserves_simpleKeyStack p c q h, ?_⟩
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · exact keyCleared_ok (scanDocumentStart_clears_simpleKey _)
  · exact keyCleared_ok (scanDocumentEnd_clears_simpleKey _ _ he)
  · exact keyEq_ok (scanDirective_preserves_simpleKey _ _ hd)

lemma keyMove_block {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators p c = .ok (some q)) : KeyMove p q := by
  left
  refine ⟨dispatchBlockIndicators_preserves_simpleKeyStack p c q h, ?_⟩
  rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
  · exact keyEq_ok (scanBlockEntry_preserves_simpleKey _ _ he)
  · exact keyCleared_ok (scanKey_clears_simpleKey _ _ he)
  · exact keyCleared_ok (scanValue_clears_simpleKey _ _ he)

lemma keyMove_content {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent p c = .ok q) : KeyMove p q :=
  Or.inl ⟨dispatchContent_preserves_simpleKeyStack p c q h, (dispatchContent_shape p c q h).2⟩

open L4YAML.Proofs.FlowAdjacency in
lemma keyMove_flow {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q)) : KeyMove p q := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h))
  all_goals first
    | (cases h; done)
    | (rename_i v hv
       exact Or.inl ⟨scanFlowEntry_preserves_simpleKeyStack _ _ hv,
         keyCleared_ok (scanFlowEntry_clears_simpleKey _ _ hv)⟩)
    | exact Or.inr (Or.inl ⟨scanFlowSequenceStart_stack_pushed p, scanFlowSequenceStart_simpleKey_cleared p⟩)
    | exact Or.inr (Or.inl ⟨scanFlowMappingStart_stack_pushed p, scanFlowMappingStart_simpleKey_cleared p⟩)
    | exact Or.inr (Or.inr ⟨scanFlowSequenceEnd_stack_popped p, scanFlowSequenceEnd_simpleKey_restored p⟩)
    | exact Or.inr (Or.inr ⟨scanFlowMappingEnd_stack_popped p, scanFlowMappingEnd_simpleKey_restored p⟩)

/-- The existing scanner invariant, exposed at a prefix rather than only a
complete scan. It is used for the freshly saved key's depth. -/
lemma fn_inv_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    FlowContextPSV s.tokens ∧ FlowNestingInv s ∧ AllKeysPlaceholderInv s := by
  induction path with
  | seed => exact seed_flow_inv input _ rfl
  | step _ h ih => exact scanNextToken_preserves_FlowInv _ _ ih.1 ih.2.1 ih.2.2 h

open L4YAML.Proofs.CouplingBridge (ScannerSurfCorr) in
lemma top_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (hs : TopKeys s) (hb : TopBlocks s.tokens) (h : scanNextToken s = .ok (some q)) :
    TopKeys q ∧ TopBlocks q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  have hflow := (L4YAML.Proofs.FlowReplay.flowInv_of_prefix path)
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hsyncQ := FlowSync_scanNextToken s q hsync h
  have hfl := preprocess_preserves_flowLevel s p c hpre
  have hpkeys := pre_keys hP hs hfn hfl
  have hpblocks := pre_blocks hP hb
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have fin : Disp p q → KeyMove p q → TopKeys q ∧ TopBlocks q.tokens := fun hD hm =>
    ⟨keys_transfer hpkeys (disp_depth hD hkaP) hsyncP hsyncQ hm,
      disp_blocks hD hkaP hpblocks hpkeys hfnP⟩
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  rcases harm with hstruct | hflow | hblock | ⟨hstruct,hcontent⟩
  · have hm := keyMove_structural hstruct
    rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow, hfl] using hnf) hpre
      exact fin (disp_docStart (docStart_line hcp hat hnic) hst) hm
    · exact fin (disp_docEnd he) hm
    · exact fin (disp_directive hd) hm
  · exact fin (disp_ad (disp_flow hflow)) (keyMove_ad (keyMove_flow hflow))
  · have hm := keyMove_ad (keyMove_block hblock)
    refine fin (disp_ad ?_) hm
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact fin (disp_ad (disp_content hcontent)) (keyMove_ad (keyMove_content hcontent))



lemma top_seed (input : String) : TopKeys (scanSeed input) ∧ TopBlocks (scanSeed input).tokens := by
  have hs : TopKeys ((ScannerState.mk' input).emit .streamStart) := by
    constructor <;> simp [KeyAtZero,ScannerState.emit,ScannerState.mk']
  have hb : TopBlocks ((ScannerState.mk' input).emit .streamStart).tokens := by
    intro j hj he
    have hj0 : j = 0 := by
      simp [ScannerState.emit,ScannerState.mk'] at hj
      omega
    subst j
    simp [ScannerState.emit,ScannerState.mk'] at he
  unfold scanSeed
  split
  · refine ⟨?_, ?_⟩
    · constructor
      · rw [consumeBOM_preserves_flowLevel, consumeBOM_preserves_tokens,consumeBOM_preserves_simpleKey]
        exact hs.active
      · rw [consumeBOM_preserves_tokens,consumeBOM_preserves_simpleKeyStack]
        exact hs.parked
    · rw [consumeBOM_preserves_tokens]; exact hb
  · exact ⟨hs,hb⟩

lemma top_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    TopKeys s ∧ TopBlocks s.tokens := by
  induction path with
  | seed => exact top_seed input
  | step prev h ih => exact top_step prev ih.1 ih.2 h

lemma top_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) : TopBlocks ts := by
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hb := (top_of_prefix path).2
  have hsz : s.tokens.size ≤ ts.size := by
    have hlen := congrArg List.length he
    simp at hlen
    omega
  have hpre : ∀ j (hj : j < s.tokens.size), (ts[j]'(by omega)).val = s.tokens[j].val := by
    intro j hj
    have e : ts.toList[j]'(by simpa using (show j < ts.size by omega)) = s.tokens.toList[j]'(by simpa using hj) := by
      grind only [List.getElem_append_left]
    exact congrArg Positioned.val e
  intro j hj hval
  by_cases hold : j < s.tokens.size
  · have hv := hpre j hold
    exact (flowNesting_prefix_stable _ _ hsz hpre _ (by omega)).trans (hb j hold (hv ▸ hval))
  · have hm : ts[j] ∈ E := by
      have hmem := List.getElem_mem (l := E) (n := j-s.tokens.size) (by
        have hlen := congrArg List.length he; simp at hlen; omega)
      have heq : ts[j] = E[j-s.tokens.size]'(by
        have hlen := congrArg List.length he; simp at hlen; omega) := by
        change ts.toList[j]'(by simpa using hj) = _
        have hleft : s.tokens.toList.length ≤ j := by simpa using (Nat.le_of_not_lt hold)
        have e : ts.toList[j]? = E[j-s.tokens.size]? := by
          rw [he,List.getElem?_append_right hleft]
          rfl
        have hj' : j < ts.toList.length := by simpa using hj
        have hr : j-s.tokens.size < E.length := by
          have hlen := congrArg List.length he; simp at hlen; omega
        rw [List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hr] at e
        exact Option.some.inj e
      rwa [heq]
    rcases hE _ hm with hh | hh <;> rw [hh] at hval <;> rcases hval with hval | hval <;> cases hval

lemma top_filtered {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts) :
    TopBlocks ts := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    intro i hi hval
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
    exact h_nest_eq.trans (top_raw hraw j hj_arr (congrArg Positioned.val val_eq_arr ▸ hval))
  · cases hs


end L4YAML.Tests.Guards.AllBlockTop
