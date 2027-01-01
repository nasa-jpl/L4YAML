module
public import L4YAML.Proofs.GrammarEquivalence.TopBlockClosure
public import L4YAML.Proofs.GrammarEquivalence.FlowFollowGate
public import L4YAML.Proofs.GrammarEquivalence.TypedFlowClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.FlowFollowTransport

/-- A key can appear between two real tokens by filling an earlier
placeholder; it does not complete a flow value. -/
def Delim (t : YamlToken) : Prop :=
  t = .flowEntry ∨ t = .flowSequenceEnd ∨ t = .flowMappingEnd ∨ t = .value ∨ t = .key

/-- Follow relation on raw positions: the real token after a completed
value may only be a delimiter; intervening reservation slots are ignored. -/
def FollowRaw (ts : Array PT) : Prop :=
  ∀ i j (hi : i < ts.size) (hj : j < ts.size), i < j →
    0 < flowNesting ts j →
    ts[i].val.completesFlowValue = true → ts[j].val ≠ .placeholder →
    (∀ k, i < k → k < j → (hk : k < ts.size) → ts[k].val = .placeholder) →
    Delim ts[j].val

/-- Permitted edits to existing positions, independent of appended suffix. -/
def SlotTransport (old new : Array PT) : Prop :=
  ∃ hm : old.size ≤ new.size,
    ∀ i (hi : i < old.size),
      (new[i]'(by omega)).val = old[i].val ∨
      (old[i].val = .placeholder ∧
        ((new[i]'(by omega)).val = .key ∨ (new[i]'(by omega)).val = .blockMappingStart))

/-- Existing consecutive-real pairs survive retroactive key insertion.
A new block start cannot be a flow delimiter because it is at depth zero. -/
lemma old_pair {a b : Array PT} (h : SlotTransport a b) (hd : DepthKept a b)
    (hb : TopBlocks b) (hf : FollowRaw a)
    (i j : Nat) (hi : i < a.size) (hj : j < a.size)
    (hij : i < j) (hflow : 0 < flowNesting b j)
    (hc : (b[i]'(by obtain ⟨h,_⟩ := h; omega)).val.completesFlowValue = true)
    (hn : (b[j]'(by obtain ⟨h,_⟩ := h; omega)).val ≠ .placeholder)
    (hmid : ∀ k, i < k → k < j → (hk : k < b.size) → b[k].val = .placeholder) :
    Delim (b[j]'(by obtain ⟨h,_⟩ := h; omega)).val := by
  obtain ⟨hm,ht⟩ := h
  have hbi : i < b.size := by omega
  have hbj : j < b.size := by omega
  have hdep := depth_kept hd j (by omega)
  have hf' : 0 < flowNesting a j := by omega
  rcases ht j hj with hje | ⟨hja,hkey | hblock⟩
  · have hie : (b[i]'hbi).val = a[i].val := by
      rcases ht i hi with hkeep | ⟨_,hkey | hblock⟩
      · exact hkeep
      · rw [hkey] at hc; cases hc
      · rw [hblock] at hc; cases hc
    rw [hje]
    refine hf i j hi hj hij hf' (hie ▸ hc) (by rwa [hje] at hn) ?_
    intro k hk1 hk2 hk
    have hbk : k < b.size := by omega
    have hv := hmid k hk1 hk2 hbk
    rcases ht k hk with hke | ⟨hkph,-⟩
    · exact hke.symm.trans hv
    · exact hkph
  · exact Or.inr (Or.inr (Or.inr (Or.inr hkey)))
  · have hzero := hb j hbj hblock
    omega

lemma pre_slots {s p : ScannerState} {n : Nat} (h : Pre s p n) :
    SlotTransport s.tokens p.tokens := by
  refine ⟨h.size_le,fun i hi => .inl ?_⟩
  have e := h.old i hi
  rw [Array.getElem?_eq_getElem (by have := h.size_le; omega),Array.getElem?_eq_getElem hi] at e
  exact congrArg Positioned.val (Option.some.inj e)

lemma disp_slots {p q : ScannerState} (h : Disp p q) (hk : AllKeysPlaceholderInv p) :
    SlotTransport p.tokens q.tokens := by
  refine ⟨h.size,fun j hj => ?_⟩
  rcases h.old j hj with e | ⟨hp,v,hq,hv⟩
  · rw [Array.getElem?_eq_getElem (by have := h.size; omega),Array.getElem?_eq_getElem hj] at e
    exact .inl (congrArg Positioned.val (Option.some.inj e))
  · rw [Array.getElem?_eq_getElem (by have := h.size; omega)] at hq
    have e := Option.some.inj hq
    rw [e]
    rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_,_⟩
    · exact .inr ⟨(hk.1 hp).2.2.2 hj,.inl rfl⟩
    · exact .inr ⟨(hk.1 hp).2.2.1 hj,.inr rfl⟩

open L4YAML.Proofs.StreamAccum L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A preprocessed positive-depth state appends only placeholders, so it
cannot originate a new real-token adjacency inside flow. -/
lemma pre_follow {s p : ScannerState} {n : Nat} {c : Char}
    (h : Pre s p n) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hb : TopBlocks s.tokens) (hfn : FlowNestingInv s) (hf : FollowRaw s.tokens) :
    FollowRaw p.tokens := by
  intro i j hi hj hij hflow hc hn hm
  by_cases hold : j < s.tokens.size
  · exact old_pair (pre_slots h) (pre_depth h) (pre_blocks h hb) hf i j (by omega) hold hij hflow hc hn hm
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
      exact (hn hp).elim

open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.FlowFollowGate
open L4YAML.Proofs.DirectiveRuns

/-- At a flow landing the latest real token of the preceding scan state
survives, even if preprocessing appends two placeholders. -/
lemma preceding_complete {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : s.directivesPresent = false)
    (hf : s.inFlow = true) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hslots : SlotTransport p.tokens q.tokens) (i : Nat) (hi : i < p.tokens.size)
    (hcomplete : (q.tokens[i]'(by obtain ⟨h,_⟩ := hslots; omega)).val.completesFlowValue = true)
    (hmid : ∀ k, i < k → k < p.tokens.size → (hk : k < q.tokens.size) → q.tokens[k].val = .placeholder) :
    ∃ t, lastRealTokenVal? s.tokens = some t ∧ t.completesFlowValue = true := by
  have hr := lastReal_of_prefix path hdp
  obtain ⟨hsize,hs⟩ := hslots
  have hqi : i < q.tokens.size := by omega
  have hpi : p.tokens[i].val.completesFlowValue = true := by
    rcases hs i hi with he | ⟨_,he | he⟩
    · rwa [he] at hcomplete
    · rw [he] at hcomplete; cases hcomplete
    · rw [he] at hcomplete; cases hcomplete
  have hpmid : ∀ k, i < k → (hk : k < p.tokens.size) → p.tokens[k].val = .placeholder := by
    intro k hk hpk
    have hn := hmid k hk hpk (by omega)
    rcases hs k hpk with he | ⟨ho,_⟩
    · rwa [he] at hn
    · exact ho
  rcases preprocess_tokens_of_inFlow hf hpre with he | ⟨t,ht,he⟩
  · have hreal : i = s.tokens.size - 1 := by
      have hil : i < s.tokens.size := by rwa [←he]
      by_cases hn : i = s.tokens.size-1
      · exact hn
      · have him : i < s.tokens.size-1 := by omega
        have hj : s.tokens.size-1 < p.tokens.size := by rw [he]; omega
        have hh := hpmid _ him hj
        have hval : p.tokens[s.tokens.size-1]!.val = .placeholder := by rwa [getElem!_pos p.tokens _ hj]
        rw [he] at hval
        exact (hr.2 hval).elim
    refine ⟨s.tokens[s.tokens.size-1]!.val,hr.lastRealTokenVal,?_⟩
    have hb : p.tokens[i]!.val.completesFlowValue = true := by rwa [getElem!_pos p.tokens i hi]
    rwa [he,hreal] at hb
  · have his : i < s.tokens.size := by
      by_cases hlt : i < s.tokens.size
      · exact hlt
      · have hsz : i < ((s.tokens.push t).push t).size := by rwa [←he]
        have hic : i = s.tokens.size ∨ i = s.tokens.size+1 := by simp only [Array.size_push] at hsz; omega
        have hph : p.tokens[i]!.val = .placeholder := by
          rw [he]
          rcases hic with rfl | rfl
          · rw [push_getElem!_below _ (by simp [Array.size_push]),push_getElem!_top]; exact ht
          · have e : s.tokens.size+1 = (s.tokens.push t).size := by simp
            rw [e,push_getElem!_top]; exact ht
        rw [getElem!_pos p.tokens i hi] at hph
        rw [hph] at hpi; cases hpi
    have hsiz : s.tokens.size < p.tokens.size := by rw [he]; simp [Array.size_push]; omega
    have hreal : i = s.tokens.size-1 := by
      by_cases hn : i = s.tokens.size-1
      · exact hn
      · have him : i < s.tokens.size-1 := by omega
        have hj : s.tokens.size-1 < p.tokens.size := by omega
        have hh := hpmid _ him hj
        have hval : p.tokens[s.tokens.size-1]!.val = .placeholder := by rwa [getElem!_pos p.tokens _ hj]
        rw [he,push_getElem!_below _ (by simp; omega),push_getElem!_below _ (by omega)] at hval
        exact (hr.2 hval).elim
    refine ⟨s.tokens[s.tokens.size-1]!.val,hr.lastRealTokenVal,?_⟩
    have hb : p.tokens[i]!.val.completesFlowValue = true := by rwa [getElem!_pos p.tokens i hi]
    rw [he,push_getElem!_below _ (by simp; omega),push_getElem!_below _ his,hreal] at hb
    exact hb

lemma disp_single_follow {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : s.directivesPresent = false)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (hb : TopBlocks q.tokens) (hf : FollowRaw p.tokens)
    (hsingle : q.tokens.size = p.tokens.size+1) : FollowRaw q.tokens := by
  intro i j hi hj hij hflow hc hn hm
  have hslot := disp_slots hD hk
  have hdep := disp_depth hD hk
  by_cases hold : j < p.tokens.size
  · exact old_pair hslot hdep hb hf i j (by omega) hold hij hflow hc hn hm
  · have hjp : j = p.tokens.size := by omega
    have hpi : i < p.tokens.size := by omega
    have hd := depth_kept hdep j (by omega)
    rw [hjp,hfn] at hd
    rw [hjp] at hflow
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow
      simp only [decide_eq_true_eq]
      omega
    have hs : s.inFlow = true := by
      unfold ScannerState.inFlow at hpf ⊢
      rw [←L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre]
      exact hpf
    obtain ⟨t,ht,hcomp⟩ := preceding_complete path hdp hs hpre hslot i hpi hc
      (fun k hk hk2 hq => hm k hk (by omega) hq)
    obtain ⟨u,hu,hd⟩ := emits_delimiter_of_reachable_complete path hdp hs ht hcomp hpre hscan
    have hlast : (vals q).getLast? = some q.tokens[j].val := by
      unfold vals toks
      rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
        show q.tokens.size-1 = j by omega,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
      rfl
    rw [hlast] at hu
    obtain rfl := Option.some.inj hu
    rcases hd with hd | hd | hd | hd
    · exact .inl hd
    · exact .inr (.inl hd)
    · exact .inr (.inr (.inl hd))
    · exact .inr (.inr (.inr (.inl hd)))

/-- Every positive-depth append is a single-token flow step. This is
the exact dispatcher-side premise needed for transport, rather than a
separate adjacency theorem for every old placeholder shape. -/
def PositiveAppend (s p q : ScannerState) : Prop :=
  ∀ j, p.tokens.size ≤ j → j < q.tokens.size → 0 < flowNesting q.tokens j →
    s.directivesPresent = false ∧ q.tokens.size = p.tokens.size + 1

lemma disp_follow_of_positive_append {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (hb : TopBlocks q.tokens) (hf : FollowRaw p.tokens)
    (hpos : PositiveAppend s p q) : FollowRaw q.tokens := by
  intro i j hi hj hij hflow hc hn hm
  by_cases hold : j < p.tokens.size
  · exact old_pair (disp_slots hD hk) (disp_depth hD hk) hb hf i j (by omega) hold hij hflow hc hn hm
  · obtain ⟨hdp,hsize⟩ := hpos j (by omega) hj hflow
    exact disp_single_follow path hdp hpre hscan hD hk hfn hb hf hsize i j hi hj hij hflow hc hn hm

open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.TypedFlowClosure

lemma toks_at (a : Array PT) (j : Nat) (hj : j < a.size) :
    (toks a)[j]? = some a[j].val := by
  unfold toks
  rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
  rfl

/-- In-place key rewrites preserve the complete bracket word of every
existing prefix. -/
lemma word_prefix_eq {a b : Array PT} (h : SlotTransport a b) (n : Nat) (hn : n ≤ a.size) :
    word ((toks b).take n) = word ((toks a).take n) := by
  obtain ⟨hs,hslot⟩ := h
  induction n with
  | zero => rfl
  | succ n ih =>
    have ha : n < a.size := by omega
    have hb : n < b.size := by omega
    rw [List.take_add_one,List.take_add_one,toks_at a n ha,toks_at b n hb]
    simp only [Option.toList_some,word,List.filter_append]
    have he : List.filter isBracket ((toks b).take n) = List.filter isBracket ((toks a).take n) :=
      ih (by omega)
    rw [he]
    rcases hslot n ha with eq | ⟨hp,hk | hm⟩
    · rw [eq]
    · simp [hk,hp,isBracket]
    · simp [hm,hp,isBracket]

/-- If a dispatcher preserves the bracket word, and old slots satisfy
SlotTransport, none of its appended tokens can be a bracket. -/
lemma new_nonbracket_of_word {a b : Array PT}
    (h : SlotTransport a b) (hw : word (toks b) = word (toks a))
    (j : Nat) (hlo : a.size ≤ j) (hj : j < b.size) : isBracket b[j].val = false := by
  have he := word_prefix_eq h a.size (Nat.le_refl _)
  have ht : word ((toks a).take a.size) = word (toks a) := by
    rw [List.take_of_length_le (by simp [toks])]
  rw [ht] at he
  have hsplit : word (toks b) = word ((toks b).take a.size) ++ word ((toks b).drop a.size) := by
    unfold word
    rw [← List.filter_append,List.take_append_drop]
  rw [hsplit,he] at hw
  have hempty : word ((toks b).drop a.size) = [] := by
    have hh := congrArg List.length hw
    simp at hh
    exact hh
  have hm : b[j].val ∈ (toks b).drop a.size := by
    have hh : ((toks b).drop a.size)[j-a.size]? = some b[j].val := by
      rw [List.getElem?_drop,show a.size+(j-a.size)=j by omega,toks_at b j hj]
    exact List.mem_of_getElem? hh
  cases heq : isBracket b[j].val with
  | false => rfl
  | true =>
    have hh : b[j].val ∈ word ((toks b).drop a.size) := List.mem_filter.mpr ⟨hm,heq⟩
    rw [hempty] at hh
    cases hh

lemma positive_append_requires_flow {p q : ScannerState}
    (hslots : SlotTransport p.tokens q.tokens) (hdep : DepthKept p.tokens q.tokens)
    (hfn : FlowNestingInv p) (hword : word (vals q) = word (vals p))
    (j : Nat) (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hflow : 0 < flowNesting q.tokens j) : p.inFlow = true := by
  have h := extend_depth hdep j hlo (fun k hk1 hk2 hk3 => by
    have hn := new_nonbracket_of_word hslots hword k hk1 hk3
    cases he : q.tokens[k].val <;> simp_all [isBracket])
  rw [hfn] at h
  unfold ScannerState.inFlow
  simp only [decide_eq_true_eq]
  omega

open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerDirectivesPresent

lemma no_directive_in_flow_of_prefix {input : String} {s : ScannerState}
    (path : ScanPrefix input s) : s.inFlow = true → s.allowDirectives = false := by
  induction path with
  | seed =>
    intro hf
    unfold scanSeed at hf
    split at hf
    · unfold ScannerState.inFlow at hf
      rw [consumeBOM_preserves_flowLevel] at hf
      simp [ScannerState.emit,ScannerState.mk'] at hf
    · simp [ScannerState.inFlow,ScannerState.emit,ScannerState.mk'] at hf
  | step prev h ih =>
    rename_i a q
    intro hq
    obtain ⟨p,c,hpre,harm⟩ := step_arms h
    have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel a p c hpre
    have had := preprocess_preserves_allowDirectives a p c hpre
    have had' : (adOf p).allowDirectives = false := by unfold adOf; split <;> simp_all
    rcases harm with hs | hf | hb | ⟨_,hc⟩
    · have hqlev := dispatchStructural_preserves_flowLevel p c q hs
      have hp : p.inFlow = true := by simpa [ScannerState.inFlow,hqlev] using hq
      have ha : a.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hp
      exact (dispatchStructural_inFlow_no_success p q c hp (had.trans (ih ha)) hs).elim
    · rw [dispatchFlowIndicators_preserves_allowDirectives hf,had']
    · rw [dispatchBlockIndicators_preserves_allowDirectives hb,had']
    · rw [dispatchContent_preserves_allowDirectives _ _ _ hc,had']

lemma no_pending_in_flow_of_prefix {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (hf : s.inFlow = true) : s.directivesPresent = false := by
  have ha := no_directive_in_flow_of_prefix path hf
  have hdir := (dirInv_of_prefix path).2
  by_cases hd : s.directivesPresent = true
  · have hh := hdir.dpAD hd; rw [ha] at hh; cases hh
  · cases hd' : s.directivesPresent <;> simp_all

lemma flow_of_single_append {p q : ScannerState} (hD : Disp p q)
    (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (hsingle : q.tokens.size = p.tokens.size+1) (j : Nat)
    (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hflow : 0 < flowNesting q.tokens j) : p.inFlow = true := by
  have hje : j = p.tokens.size := by omega
  have hd := depth_kept (disp_depth hD hk) j (by omega)
  rw [hje,hfn] at hd
  rw [hje] at hflow
  unfold ScannerState.inFlow
  simp only [decide_eq_true_eq]
  omega

lemma pending_false_of_pre_flow {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = true) : s.directivesPresent = false := by
  have hl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  apply no_pending_in_flow_of_prefix path
  unfold ScannerState.inFlow at hf ⊢
  rwa [hl] at hf

lemma block_inFlow_one {p q : ScannerState} {c : Char}
    (hf : p.inFlow = true) (h : scanNextToken_dispatchBlockIndicators p c = .ok (some q)) :
    q.tokens.size = p.tokens.size + 1 := by
  rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
  · unfold scanNextToken_dispatchBlockIndicators at h
    simp [hf,pure,Except.pure] at h
  · rw [scanKey_inFlow_tokens hf he,Array.size_push]
  · have hkc : (scanValueClearKey p).inFlow = true := by
      unfold ScannerState.inFlow at hf ⊢
      rwa [L4YAML.Proofs.EmitterScannability.scanValueClearKey_preserves_flowLevel]
    have hv := scanValue_vals p q he
    have hsz := congrArg List.length hv
    simp [vals,toks] at hsz
    rcases scanValuePrepare_inFlow_tokens hkc with ⟨_,ht⟩ | ⟨_,ht⟩
    · rw [ht,scanValueClearKey_preserves_tokens] at hsz
      exact hsz
    · rw [ht,Array.size_setIfInBounds,scanValueClearKey_preserves_tokens] at hsz
      exact hsz

lemma actual_positive_append {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p) :
    PositiveAppend s p q := by
  intro j hlo hj hflow
  have hdep := disp_depth hD hk
  have hslots := disp_slots hD hk
  have hkey := (WordKeep_preprocess s p c hpre (flowInv_of_prefix path).2.1).1
  have hadkey : KeyInv (adOf p) := by
    unfold adOf
    split
    · exact ⟨fun hp => hkey.key hp,fun j hj hp => hkey.stack j hj hp⟩
    · exact hkey
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have finish (hsingle : q.tokens.size = p.tokens.size+1) :
      s.directivesPresent = false ∧ q.tokens.size = p.tokens.size+1 :=
    ⟨pending_false_of_pre_flow path hpre (flow_of_single_append hD hk hfn hsingle j hlo hj hflow),hsingle⟩
  obtain ⟨p',c',hp',harms⟩ := step_arms hscan
  rw [hpre] at hp'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp'))
  rcases harms with hstruct | hflowDisp | hblock | ⟨_,hcontent⟩
  · have hw := (WordKeep_dispatchStructural p c q hstruct hkey).2
    have hp := positive_append_requires_flow hslots hdep hfn hw j hlo hj hflow
    have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
    have hs : s.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hp
    have had := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hs)
    exact (dispatchStructural_inFlow_no_success p q c hp had hstruct).elim
  · obtain ⟨tok,ht,_,_,_⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchFlow_pushes hflowDisp
    exact finish (by rw [ht,hadtok,Array.size_push])
  · have hw := (WordKeep_dispatchBlock (adOf p) c q hblock hadkey).2
    have hw' : word (vals q) = word (vals p) := by simpa only [vals,hadtok] using hw
    have hp := positive_append_requires_flow hslots hdep hfn hw' j hlo hj hflow
    have hsize := block_inFlow_one (by rwa [hadflow]) hblock
    rw [hadtok] at hsize
    exact finish hsize
  · obtain ⟨t,ht,_⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    have hlen := congrArg List.length ht
    simp [vals,toks,hadtok] at hlen
    exact finish hlen

/-- Lift the actual next-character guard through every reachable token
rewrite and append. No parser or grammar assumption. -/
lemma follow_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hf : FollowRaw s.tokens)
    (h : scanNextToken s = .ok (some q)) : FollowRaw q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  have hb := (top_of_prefix path).2
  have hbf := (top_of_prefix (path.step h)).2
  have hPfollow := pre_follow hP hpre hb hfn hf
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have fin : Disp p q → FollowRaw q.tokens := fun hD =>
    disp_follow_of_positive_append path hpre h hD hkaP hfnP hbf hPfollow
      (actual_positive_append path hpre h hD hkaP hfnP)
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

lemma follow_seed (input : String) : FollowRaw (scanSeed input).tokens := by
  have hs : FollowRaw ((ScannerState.mk' input).emit .streamStart).tokens := by
    intro i j hi hj hij
    simp [ScannerState.emit,ScannerState.mk'] at hj
    omega
  unfold scanSeed
  split
  · rw [consumeBOM_preserves_tokens]
    exact hs
  · exact hs

lemma follow_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    FollowRaw s.tokens := by
  induction path with
  | seed => exact follow_seed input
  | step prev h ih => exact follow_step prev ih h

lemma follow_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) :
    FollowRaw ts := by
  have hmatch := scan_FlowBracketsMatched input ts h
  have hb := top_raw h
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hf := follow_of_prefix path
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
  intro i j hi hj hij hflow hc hn hm
  by_cases hold : j < s.tokens.size
  · exact old_pair hslots hdep hb hf i j (by omega) hold hij hflow hc hn hm
  · have hzero := noFlow j (by omega)
    omega

def countBefore {α : Type} (xs : List α) (p : α → Bool) (i : Nat) : Nat :=
  ((xs.take i).filter p).length

lemma count_mono {α : Type} (xs : List α) (p : α → Bool) {i j : Nat}
    (h : i ≤ j) : countBefore xs p i ≤ countBefore xs p j := by
  unfold countBefore
  rw [show j = i+(j-i) by omega,List.take_add,List.filter_append,List.length_append]
  omega

lemma count_succ_true {α : Type} (xs : List α) (p : α → Bool) (i : Nat)
    (hi : i < xs.length) (h : p xs[i] = true) :
    countBefore xs p (i+1) = countBefore xs p i + 1 := by
  unfold countBefore
  rw [List.take_add_one,List.getElem?_eq_getElem hi]
  simp only [Option.toList_some,List.filter_append,List.filter_cons_of_pos h,List.filter_nil,List.length_append,List.length_cons,List.length_nil]

/-- The actual filtered scanner token following a completed flow value
is a delimiter, including the retrospective key marker. -/
lemma follow_filtered {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i+1 < ts.size)
    (hflow : 0 < flowNesting ts (i+1))
    (hc : (ts[i]'(by omega)).val.completesFlowValue = true) :
    Delim ts[i+1].val := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hr
    cases hs
    let p := fun (t : PT) => t.val != YamlToken.placeholder
    let filtered := raw.filter p
    change i+1 < filtered.size at hi
    change 0 < flowNesting filtered (i+1) at hflow
    change (filtered[i]'(by omega)).val.completesFlowValue = true at hc
    change Delim filtered[i+1].val
    have hi1 : i < (raw.toList.filter p).length := by
      rw [←Array.toList_filter,show (raw.filter p).toList.length = (raw.filter p).size from rfl]
      change i < filtered.size
      omega
    have hi2 : i+1 < (raw.toList.filter p).length := by
      rwa [←Array.toList_filter,show (raw.filter p).toList.length = (raw.filter p).size from rfl]
    obtain ⟨j,hjl,he1,hp1,ct1⟩ := list_filter_origIdx raw.toList p i hi1
    obtain ⟨k,hkl,he2,hp2,ct2⟩ := list_filter_origIdx raw.toList p (i+1) hi2
    have hj : j < raw.size := by simpa using hjl
    have hk : k < raw.size := by simpa using hkl
    have he1' : (filtered[i]'(by omega)) = raw[j] := by
      change (raw.filter p).toList[i]'(by rwa [Array.toList_filter]) = raw.toList[j]'hjl
      simp only [Array.toList_filter]; exact he1
    have he2' : filtered[i+1] = raw[k] := by
      change (raw.filter p).toList[i+1]'(by rwa [Array.toList_filter]) = raw.toList[k]'hkl
      simp only [Array.toList_filter]; exact he2
    have hp1' : p raw.toList[j] = true := hp1
    have hp2' : p raw.toList[k] = true := hp2
    have hcount1 : i = countBefore raw.toList p j := ct1
    have hcount2 : i+1 = countBefore raw.toList p k := ct2
    have hjk : j < k := by
      by_cases hh : j < k
      · exact hh
      · have hm := count_mono raw.toList p (show k ≤ j by omega)
        omega
    have hmid : ∀ r, j < r → r < k → (hrr : r < raw.size) → raw[r].val = .placeholder := by
      intro r hr1 hr2 hrr
      by_cases he : raw[r].val = .placeholder
      · exact he
      · have hrl : r < raw.toList.length := by simpa using hrr
        have hpr : p raw.toList[r] = true := by simp [p,he]
        have hstep1 := count_succ_true raw.toList p j hjl hp1'
        have hstep2 := count_succ_true raw.toList p r hrl hpr
        have hm1 := count_mono raw.toList p (show j+1 ≤ r by omega)
        have hm2 := count_mono raw.toList p (show r+1 ≤ k by omega)
        omega
    have hnest : flowNesting filtered (i+1) = flowNesting raw k := by
      unfold flowNesting
      rw [ct2]
      exact (flowNesting_go_filter_equiv raw k (by omega) 0).symm
    rw [he2']
    apply follow_raw hr j k hj hk hjk
    · rw [←hnest]; exact hflow
    · have hh : filtered[i].val.completesFlowValue = true := hc
      rwa [he1'] at hh
    · simpa [p] using hp2'
    · exact hmid
  · cases hs

end L4YAML.Tests.Guards.FlowFollowTransport
