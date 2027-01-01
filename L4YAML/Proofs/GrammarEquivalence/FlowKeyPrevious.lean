module
public import L4YAML.Proofs.GrammarEquivalence.FlowKeyCarrier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.FlowIndentStable
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopKeyTransport
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowFollowGate
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowKeyOrigin
open L4YAML.Tests.Guards.FlowKeyCarrier
namespace L4YAML.Tests.Guards.FlowKeyPrevious

def KeyPrevious (a : Array PT) : Prop :=
  ∀ j, j < a.size → 0 < flowNesting a j → a[j]!.val = .key →
    ∃ i, Gap a i j ∧ a[i]!.val.opensFlowEntry = true

lemma gap_depth {a : Array PT} {i j k : Nat} (hj : j ≤ a.size)
    (hg : Gap a i j) (hik : i < k) (hkj : k ≤ j) :
    flowNesting a k = flowNesting a j := by
  have hgap : ∀ m, k ≤ m → m < j → a[m]!.val = .placeholder :=
    fun m hm1 hm2 => hg.2 m (by omega) hm2
  clear hg hik i
  induction j generalizing k with
  | zero =>
    have he : k = 0 := by omega
    rw [he]
  | succ j ih =>
    by_cases he : k = j+1
    · subst k; rfl
    have hik : k ≤ j := by omega
    have hj' : j < a.size := by omega
    have hph := hgap j hik (by omega)
    rw [getElem!_pos a j hj'] at hph
    have hs := flowNesting_non_flow_step a j hj'
      (by rw [hph]; decide) (by rw [hph]; decide)
      (by rw [hph]; decide) (by rw [hph]; decide)
    exact (ih (by omega) hik (fun m h1 h2 => hgap m h1 (by omega))).trans hs.symm

lemma retro_positive {p q : ScannerState} (hD : Disp p q)
    (hkeys : TopKeys p) (hk : AllKeysPlaceholderInv p)
    (j : Nat) (hj : j < p.tokens.size) (hflow : 0 < flowNesting q.tokens j)
    (hph : p.tokens[j]!.val = .placeholder) (hkey : q.tokens[j]!.val = .key) :
    p.inFlow = true := by
  have hsize := hD.size
  have hqj : j < q.tokens.size := by omega
  rcases hD.old j hj with h | ⟨hp,v,he,hv⟩
  · rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem hqj] at h
    have eqv := congrArg Positioned.val (Option.some.inj h)
    rw [getElem!_pos p.tokens j hj] at hph
    rw [getElem!_pos q.tokens j hqj] at hkey
    rw [hph,hkey] at eqv
    cases eqv
  · rw [Array.getElem?_eq_getElem hqj] at he
    have hev := congrArg Positioned.val (Option.some.inj he)
    rw [getElem!_pos q.tokens j hqj] at hkey
    rw [hkey] at hev
    rcases hv with ⟨rfl,hidx⟩ | ⟨rfl,_,_,_⟩
    · cases hf : p.inFlow with
      | true => rfl
      | false =>
        have hzero : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
        obtain ⟨hidxbd,hdep⟩ := hkeys.active hzero hp
        have hi : p.simpleKey.tokenIndex < p.tokens.size := by omega
        have hph' := (hk.1 hp).2.2.1 hi
        have hs := flowNesting_non_flow_step p.tokens p.simpleKey.tokenIndex hi
          (by rw [hph']; decide) (by rw [hph']; decide)
          (by rw [hph']; decide) (by rw [hph']; decide)
        have he := depth_kept (disp_depth hD hk) j (by omega)
        rw [hidx,hs,hdep] at he
        rw [hidx,he] at hflow; omega
    · cases hev

lemma unchanged_push {a b : Array PT} {t : PT} (he : b = a.push t) {j : Nat}
    (hj : j < a.size) : b[j]! = a[j]! := by
  rw [he,push_getElem!_below _ hj]

/-- An actual old placeholder rewritten to key at positive flow nesting
is a colon resolution whose reserved head is an entry opener/comma. -/
lemma changed_key {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hkeys : TopKeys p) (hk : AllKeysPlaceholderInv p)
    (ho : Origins p)
    (j : Nat) (hj : j < p.tokens.size) (hflow : 0 < flowNesting q.tokens j)
    (hph : p.tokens[j]!.val = .placeholder) (hknew : q.tokens[j]!.val = .key) :
    p.inFlow = true ∧ p.simpleKey.possible = true ∧
    j = p.simpleKey.tokenIndex+1 ∧ 0 < p.simpleKey.tokenIndex ∧
    p.tokens[p.simpleKey.tokenIndex-1]!.val.opensFlowEntry = true ∧
    q.tokens[p.simpleKey.tokenIndex-1]!.val = p.tokens[p.simpleKey.tokenIndex-1]!.val ∧
    q.tokens[p.simpleKey.tokenIndex]!.val = .placeholder := by
  have hpf := retro_positive hD hkeys hk j hj hflow hph hknew
  have hslevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hslevel] using hpf
  have haa := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hsf)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have hadkey : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadphi : AllKeysPlaceholderInv (adOf p) := by unfold adOf; split <;> exact hk
  have hoad : Origin (adOf p).tokens (adOf p).simpleKey := by rw [hadtok,hadkey]; exact ho.active hpf
  have noChange (t : PT) (he : q.tokens = (adOf p).tokens.push t) : False := by
    have he' : q.tokens = p.tokens.push t := by rwa [hadtok] at he
    have heq := unchanged_push he' hj
    rw [heq,hph] at hknew; cases hknew
  obtain ⟨p',c',he,harms⟩ := step_arms hscan
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · exact (dispatchStructural_inFlow_no_success p q c hpf haa hstruct).elim
  · obtain ⟨t,ht,_,_,_⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchFlow_pushes hflow
    exact (noChange t ht).elim
  · have hpfa : (adOf p).inFlow = true := hadflow.trans hpf
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · unfold scanNextToken_dispatchBlockIndicators at hblock
      simp [hpfa,pure,Except.pure] at hblock
    · exact (noChange _ (scanKey_inFlow_tokens hpfa e)).elim
    · have hchanged := retro_key_origin hpfa hoad hadphi e j (by rwa [hadtok]) (by rwa [hadtok]) hknew
      rw [hadtok,hadkey] at hchanged
      have hposs : p.simpleKey.possible = true := by
        rcases hD.old j hj with heq | ⟨hp,_,_,_⟩
        · rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem (by have := hD.size; omega)] at heq
          have e := congrArg Positioned.val (Option.some.inj heq)
          rw [getElem!_pos p.tokens j hj] at hph
          rw [getElem!_pos q.tokens j (by have := hD.size; omega)] at hknew
          rw [hph,hknew] at e; cases e
        · exact hp
      exact ⟨hpf,hposs,hchanged⟩
  · obtain ⟨t,_,he⟩ := dispatchContent_tokens_push_node hcontent
    exact (noChange _ he).elim


lemma key_dispatch_predecessor {p q : ScannerState}
    (h : scanNextToken_dispatchBlockIndicators p '?' = .ok (some q)) :
    flowKeyPredecessorOk p = true := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · rename_i he; simp at he
  · split at h
    · rename_i he
      cases hp : flowKeyPredecessorOk p
      · rw [hp] at he; simp at he
      · rfl
    · split at h
      · rename_i he; simp at he
      · simp at h

lemma pre_entry_tail {input : String} {s p : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (hP : Pre s p n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : s.inFlow = true)
    (hpred : flowKeyPredecessorOk p = true) :
    ∃ i, Gap p.tokens i p.tokens.size ∧ p.tokens[i]!.val.opensFlowEntry = true := by
  have hdp := no_pending_in_flow_of_prefix path hf
  have hreal := lastReal_of_prefix path hdp
  have hind := preprocess_indents_of_inFlow hf hpre
  have hlast := preprocess_lastRealTokenVal_of_indents_eq hind hreal hpre
  have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hpf : p.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hf
  obtain ⟨t,ht,hopen⟩ := opensFlowEntry_of_flowKeyPredecessorOk hpf hpred
  rw [hlast,hreal.lastRealTokenVal] at ht
  have heq := Option.some.inj ht
  have hi : s.tokens.size-1 < s.tokens.size := by have := hreal.1; omega
  have hsz := hP.size_le
  have hip : s.tokens.size-1 < p.tokens.size := by omega
  have hkeep := hP.old (s.tokens.size-1) hi
  rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hip] at hkeep
  have hv : p.tokens[s.tokens.size-1]!.val.opensFlowEntry = true := by
    rw [getElem!_pos p.tokens _ hip,Option.some.inj hkeep]
    rw [getElem!_pos s.tokens _ hi] at heq
    rwa [heq]
    -- The preceding rewrite has the same val as the scanner's last real token.
  refine ⟨s.tokens.size-1,⟨hip,?_⟩,hv⟩
  intro k h1 h2
  rcases preprocess_tokens_of_inFlow hf hpre with he | ⟨t,ht,he⟩
  · rw [he] at h2; omega
  · have hsz' : k < ((s.tokens.push t).push t).size := by rwa [←he]
    have hcases : k = s.tokens.size ∨ k = s.tokens.size+1 := by simp only [Array.size_push] at hsz'; omega
    rw [he]
    rcases hcases with rfl | rfl
    · rw [push_getElem!_below _ (by simp [Array.size_push]),push_getElem!_top]; exact ht
    · rw [show s.tokens.size+1 = (s.tokens.push t).size by simp,push_getElem!_top]; exact ht

lemma appended_key {input : String} {s p q : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (hP : Pre s p n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q)) (hD : Disp p q)
    (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (j : Nat) (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hflow : 0 < flowNesting q.tokens j) (hkey : q.tokens[j]!.val = .key) :
    ∃ i, Gap q.tokens i j ∧ q.tokens[i]!.val.opensFlowEntry = true := by
  obtain ⟨_,hsize⟩ := actual_positive_append path hpre hscan hD hk hfn j hlo hj hflow
  have hje : j = p.tokens.size := by omega
  have hpf := flow_of_single_append hD hk hfn hsize j hlo hj hflow
  have hslevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hslevel] using hpf
  have haa := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hsf)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have hadpred : flowKeyPredecessorOk (adOf p) = flowKeyPredecessorOk p := by
    unfold flowKeyPredecessorOk; rw [hadtok,hadflow]
  have hlast : (vals q).getLast? = some .key := by
    unfold vals toks
    rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
      show q.tokens.size-1 = j by omega,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
    rw [getElem!_pos q.tokens j hj] at hkey
    simp [hkey]
  obtain ⟨p',c',he,harms⟩ := step_arms hscan
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · exact (dispatchStructural_inFlow_no_success p q c hpf haa hstruct).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    rw [ht] at hlast
    simp at hlast
    subst t
    simp [L4YAML.Proofs.FlowReplay.isBracket] at hm
  · have hpfa : (adOf p).inFlow = true := hadflow.trans hpf
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · unfold scanNextToken_dispatchBlockIndicators at hblock
      simp [hpfa,pure,Except.pure] at hblock
    · have hpred := key_dispatch_predecessor hblock
      rw [hadpred] at hpred
      obtain ⟨i,hg,hopen⟩ := pre_entry_tail path hP hpre hsf hpred
      have ht := scanKey_inFlow_tokens hpfa e
      rw [hadtok] at ht
      refine ⟨i,⟨by rw [hje]; exact hg.1,?_⟩,?_⟩
      · intro k h1 h2
        rw [hje] at h2
        rw [ht,push_getElem!_below _ h2]
        exact hg.2 k h1 h2
      · rw [ht,push_getElem!_below _ hg.1]
        exact hopen
    · rw [scanValue_vals _ _ e] at hlast
      simp at hlast
  · obtain ⟨t,ht,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hcontent
    rw [ht] at hlast; simp at hlast
    subst t; simp [L4YAML.Proofs.FlowReplay.plainTok] at hplain


lemma pre_keyPrevious {s p : ScannerState} {n : Nat} (hP : Pre s p n)
    (h : KeyPrevious s.tokens) : KeyPrevious p.tokens := by
  intro j hj hf hk
  by_cases hold : j < s.tokens.size
  · have he := hP.old j hold
    rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hold] at he
    have heq := Option.some.inj he
    have hkold : s.tokens[j]!.val = .key := by
      rw [getElem!_pos p.tokens j hj,heq] at hk
      rwa [getElem!_pos s.tokens j hold]
    have hd := depth_kept (pre_depth hP) j (by omega)
    obtain ⟨i,hg,ho⟩ := h j hold (by omega) hkold
    have hi : i < s.tokens.size := by have := hg.1; omega
    have hip : i < p.tokens.size := by have := hP.size_le; omega
    have hei := hP.old i hi
    rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hip] at hei
    refine ⟨i,⟨hg.1,?_⟩,?_⟩
    · intro k h1 h2
      have hka : k < s.tokens.size := by omega
      have hkb : k < p.tokens.size := by omega
      have he := hP.old k hka
      rw [Array.getElem?_eq_getElem hka,Array.getElem?_eq_getElem hkb] at he
      rw [getElem!_pos p.tokens k hkb,Option.some.inj he]
      have hh := hg.2 k h1 h2
      rwa [getElem!_pos s.tokens k hka] at hh
    · rw [getElem!_pos p.tokens i hip,Option.some.inj hei]
      rwa [getElem!_pos s.tokens i hi] at ho
  · rcases pre_new_plain hP (by omega) hj with he | he <;> rw [he] at hk <;> cases hk

lemma disp_keyPrevious {input : String} {s p q : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (hP : Pre s p n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q)) (hD : Disp p q)
    (hkeys : TopKeys p) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (ho : Origins p) (hb : TopBlocks q.tokens) (hkp : KeyPrevious p.tokens) :
    KeyPrevious q.tokens := by
  intro j hj hf hkey
  have hslot := disp_slots hD hk
  have hdep := disp_depth hD hk
  by_cases hold : j < p.tokens.size
  · obtain ⟨hsize,he⟩ := hslot
    rcases he j hold with hkeep | ⟨hph,hnew | hblock⟩
    · have hkold : p.tokens[j]!.val = .key := by
        rw [getElem!_pos q.tokens j hj,hkeep] at hkey
        rwa [getElem!_pos p.tokens j hold]
      have hd := depth_kept hdep j (by omega)
      obtain ⟨i,hg,hopen⟩ := hkp j hold (by omega) hkold
      have hi : i < p.tokens.size := by have := hg.1; omega
      have hiq : i < q.tokens.size := by omega
      refine ⟨i,⟨hg.1,?_⟩,?_⟩
      · intro k h1 h2
        have hka : k < p.tokens.size := by omega
        have hkb : k < q.tokens.size := by omega
        have hph := hg.2 k h1 h2
        have hph' := hph
        rw [getElem!_pos p.tokens k hka] at hph'
        have hdk := depth_kept hdep k (by omega)
        have hdp := gap_depth (by omega : j ≤ p.tokens.size) hg h1 (by omega)
        have hflowk : 0 < flowNesting q.tokens k := by omega
        rcases he k hka with hke | ⟨_,hnew | hnew⟩
        · rw [getElem!_pos q.tokens k hkb,hke,hph']
        · have hn : q.tokens[k]!.val = .key := by rw [getElem!_pos q.tokens k hkb,hnew]
          obtain ⟨hpf,hposs,hidx,_,_,_,_⟩ := changed_key path hpre hscan hD hkeys hk ho k hka hflowk hph hn
          have hi' : p.simpleKey.tokenIndex+2 < p.tokens.size := by omega
          obtain ⟨hnph,hnkey⟩ := ready_body path hP hpre hpf hposs hi'
          by_cases heq : p.simpleKey.tokenIndex+2 = j
          · exact (hnkey (heq ▸ hkold)).elim
          · exact (hnph (hg.2 (p.simpleKey.tokenIndex+2) (by omega) (by omega))).elim
        · have hz := hb k hkb hnew
          omega
      · rw [getElem!_pos p.tokens i hi] at hopen
        rw [getElem!_pos q.tokens i hiq]
        rcases he i hi with hke | ⟨hph,_⟩
        · rwa [hke]
        · rw [hph] at hopen; cases hopen
    · have hph' : p.tokens[j]!.val = .placeholder := by rw [getElem!_pos p.tokens j hold,hph]
      obtain ⟨_,_,hidx,hn,hop,hkeep',hgap⟩ := changed_key path hpre hscan hD hkeys hk ho j hold hf hph' hkey
      refine ⟨p.simpleKey.tokenIndex-1,⟨by omega,?_⟩,?_⟩
      · intro k h1 h2
        have heq : k = p.simpleKey.tokenIndex := by omega
        rwa [heq]
      · rwa [hkeep']
    · rw [getElem!_pos q.tokens j hj,hblock] at hkey
      cases hkey
  · exact appended_key path hP hpre hscan hD hk hfn j (by omega) hj hf hkey

lemma keyPrevious_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (ho : KeyPrevious s.tokens) (h : scanNextToken s = .ok (some q)) : KeyPrevious q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  have hbf := (top_of_prefix (path.step h)).2
  have horigin := origin_pre path (origins_of_prefix path) hP hpre
  have hPfollow := pre_keyPrevious hP ho
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : L4YAML.Proofs.FlowSync.FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := L4YAML.Proofs.FlowSync.FlowSync_preprocess s p c hpre hsync
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hpkeys := pre_keys hP (top_of_prefix path).1 hfn hfl
  have fin : Disp p q → KeyPrevious q.tokens := fun hD =>
    disp_keyPrevious path hP hpre h hD hpkeys hkaP hfnP horigin hbf hPfollow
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
        (by simpa [ScannerState.inFlow,hfl] using hnf) hpre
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

lemma keyPrevious_seed (input : String) : KeyPrevious (scanSeed input).tokens := by
  have hs : KeyPrevious ((ScannerState.mk' input).emit .streamStart).tokens := by
    intro j hj hf hk
    have he : j = 0 := by simp [ScannerState.emit,ScannerState.mk'] at hj; omega
    subst j
    simp [ScannerState.emit,ScannerState.mk'] at hk
  unfold scanSeed
  split
  · rw [consumeBOM_preserves_tokens]
    exact hs
  · exact hs

lemma keyPrevious_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    KeyPrevious s.tokens := by
  induction path with
  | seed => exact keyPrevious_seed input
  | step prev h ih => exact keyPrevious_step prev ih h


open L4YAML.Tests.Guards.TypedFlowClosure
lemma keyPrevious_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) :
    KeyPrevious ts := by
  have hmatch := scan_FlowBracketsMatched input ts h
  have hb := top_raw h
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hf := keyPrevious_of_prefix path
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
  intro j hj hflow hk
  by_cases hold : j < s.tokens.size
  · have he := hpre j hold
    have hkold : s.tokens[j]!.val = .key := by
      rw [getElem!_pos ts j hj,he] at hk
      rwa [getElem!_pos s.tokens j hold]
    have hh := depth_kept hdep j (by omega)
    obtain ⟨i,hg,hop⟩ := hf j hold (by omega) hkold
    have hi : i < s.tokens.size := by have := hg.1; omega
    have hit : i < ts.size := by omega
    refine ⟨i,⟨hg.1,?_⟩,?_⟩
    · intro k h1 h2
      have hka : k < s.tokens.size := by omega
      have hkb : k < ts.size := by omega
      rw [getElem!_pos ts k hkb,hpre k hka]
      have hv := hg.2 k h1 h2
      rwa [getElem!_pos s.tokens k hka] at hv
    · rw [getElem!_pos ts i hit,hpre i hi]
      rwa [getElem!_pos s.tokens i hi] at hop
  · have hzero := noFlow j (by omega)
    omega

lemma count_gap {raw : Array PT} {i j : Nat} (hj : j ≤ raw.size)
    (hg : Gap raw i j) (hkeep : keep raw[i]! = true) :
    countBefore raw.toList keep j = countBefore raw.toList keep i+1 := by
  have hip : i < raw.size := by have := hg.1; omega
  have hil : i < raw.toList.length := by simpa using hip
  rw [getElem!_pos raw i hip] at hkeep
  have hstep := count_succ_true raw.toList keep i hil hkeep
  have hgap : ∀ m, i < m → m < j → raw[m]!.val = .placeholder := hg.2
  have hij := hg.1
  clear hg
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i; exact hstep
    · have hlt : i < j := by omega
      have he' := ih (by omega) (fun m h1 h2 => hgap m h1 (by omega)) hlt
      have hj' : j < raw.size := by omega
      have hjl : j < raw.toList.length := by simpa using hj'
      have hp := hgap j hlt (by omega)
      rw [getElem!_pos raw j hj'] at hp
      have hkeep' : keep raw.toList[j] = false := by simp [keep,hp]
      unfold countBefore at ⊢
      rw [List.take_add_one,List.getElem?_eq_getElem hjl]
      have hkeep'' : keep raw[j] = false := by simp [keep,hp]
      simp [hkeep'',countBefore] at he' ⊢
      exact he'

lemma filter_keyPrevious {raw : Array PT} (h : KeyPrevious raw) (j : Nat)
    (hj : j < (raw.filter keep).size) (hf : 0 < flowNesting (raw.filter keep) j)
    (hk : (raw.filter keep)[j]!.val = .key) :
    0 < j ∧ (raw.filter keep)[j-1]!.val.opensFlowEntry = true := by
  obtain ⟨k,hkmap⟩ := filter_site raw j hj
  obtain ⟨hkl,hval,hkeep,hct,hdep⟩ := hkmap
  have hkr : raw[k]!.val = .key := by rwa [hval] at hk
  obtain ⟨i,hg,hop⟩ := h k hkl (by omega) hkr
  have hi : i < raw.size := by have := hg.1; omega
  have hkeepi : keep raw[i]! = true := by
    have hn : raw[i]!.val ≠ .placeholder := by
      intro he; rw [he] at hop; cases hop
    simp [keep,hn]
  have hcount := count_gap (by omega : k ≤ raw.size) hg hkeepi
  have hjpos : 0 < j := by omega
  have hjprev : j-1 < (raw.filter keep).size := by omega
  obtain ⟨l,hlmap⟩ := filter_site raw (j-1) hjprev
  obtain ⟨hll,hvl,hkl',hcl,_⟩ := hlmap
  have heq : l = i := by
    have hc : countBefore raw.toList keep l = countBefore raw.toList keep i := by omega
    by_cases he : l < i
    · have hl' : l < raw.toList.length := by simpa using hll
      have hlkeep : keep raw.toList[l] = true := by rw [getElem!_pos raw l hll] at hkl'; exact hkl'
      have hs := count_succ_true raw.toList keep l hl' hlkeep
      have hm := count_mono raw.toList keep (show l+1 ≤ i by omega)
      omega
    · by_cases he : i < l
      · have hi' : i < raw.toList.length := by simpa using hi
        have hikeep : keep raw.toList[i] = true := by rw [getElem!_pos raw i hi] at hkeepi; exact hkeepi
        have hs := count_succ_true raw.toList keep i hi' hikeep
        have hm := count_mono raw.toList keep (show i+1 ≤ l by omega)
        omega
      · omega
  rw [hvl,heq]
  exact ⟨hjpos,hop⟩

/-- Every key token at a positive flow depth immediately follows an actual
collection opener or comma in the scanner's filtered output. -/
lemma key_previous {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (j : Nat) (hj : j < ts.size)
    (hf : 0 < flowNesting ts j) (hk : ts[j]!.val = .key) :
    0 < j ∧ ts[j-1]!.val.opensFlowEntry = true := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hr
    cases hs
    exact filter_keyPrevious (keyPrevious_raw hr) j hj hf hk
  · cases hs

end L4YAML.Tests.Guards.FlowKeyPrevious
