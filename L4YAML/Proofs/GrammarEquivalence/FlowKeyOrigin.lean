module
public import L4YAML.Proofs.GrammarEquivalence.FlowEntryReduction

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowFollowGate
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.FlowKeyOrigin

def ReservationHead (t : YamlToken) : Prop :=
  t.opensFlowEntry = true ∨ t = .value

lemma flow_content_not_ready {p q : ScannerState} {c : Char} (hf : p.inFlow = true)
    (hp : p.peek? = some c) (h : scanNextToken_dispatchContent p c = .ok q) :
    q.simpleKeyAllowed = false := by
  by_cases ha : c = '&'
  · exact (dispatchContent_prop_flags hp h (.inl ha)).2
  by_cases hb : c = '!'
  · exact (dispatchContent_prop_flags hp h (.inr hb)).2
  have hnot : c ≠ '|' ∧ c ≠ '>' := by
    constructor <;> intro he <;> subst c <;> simp [scanNextToken_dispatchContent,hf,bind,Except.bind] at h
  exact (dispatchContent_value_key_facts h ha hb hnot.1 hnot.2).2

lemma flow_indicator_ready {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q))
    (ha : q.simpleKeyAllowed = true) :
    ∃ t, (vals q).getLast? = some t ∧ ReservationHead t := by
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have he := Option.some.inj (Except.ok.inj h)
    subst he
    exact ⟨.flowSequenceStart,by simp [scanFlowSequenceStart_vals p],.inl rfl⟩
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have he := Option.some.inj (Except.ok.inj h)
            subst he
            cases ha
    · split at h
      · have he := Option.some.inj (Except.ok.inj h)
        subst he
        exact ⟨.flowMappingStart,by simp [scanFlowMappingStart_vals p],.inl rfl⟩
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have he := Option.some.inj (Except.ok.inj h)
                subst he
                cases ha
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i sfe hfe
                have he := Option.some.inj (Except.ok.inj h)
                subst he
                exact ⟨.flowEntry,by simp [L4YAML.Proofs.BlockBalance.scanFlowEntry_vals p _ hfe],.inl rfl⟩
          · simp at h

/-- A fresh flow key reservation may originate only behind an opener, comma,
or value marker. A pending explicit key suppresses reservation, so its key
marker cannot be a fresh reservation predecessor. -/
lemma ready_tail_of_prefix {input : String} {q : ScannerState} (path : ScanPrefix input q)
    (hq : q.inFlow = true) (ha : q.simpleKeyAllowed = true) (hek : q.explicitKeyLine = none) :
    ∃ t, (vals q).getLast? = some t ∧ ReservationHead t := by
  cases path with
  | seed =>
    unfold scanSeed at hq
    split at hq
    · unfold ScannerState.inFlow at hq
      rw [consumeBOM_preserves_flowLevel] at hq
      simp [ScannerState.mk',ScannerState.emit] at hq
    · simp [ScannerState.inFlow,ScannerState.mk',ScannerState.emit] at hq
  | step prev hscan =>
    rename_i s
    obtain ⟨p,c,hpre,harm⟩ := step_arms hscan
    have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
    have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
    have hadlevel : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    have hadpeek : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
    rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
    · have hqlev := dispatchStructural_preserves_flowLevel p c q hstruct
      have hp : p.inFlow = true := by simpa [ScannerState.inFlow,hqlev] using hq
      have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hp
      have had := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix prev hsf)
      exact (dispatchStructural_inFlow_no_success p q c hp had hstruct).elim
    · exact flow_indicator_ready hflow ha
    · have hqlev := dispatchBlockIndicators_preserves_flowLevel _ _ _ hblock
      have hp : (adOf p).inFlow = true := by simpa [ScannerState.inFlow,hqlev] using hq
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
      · unfold scanNextToken_dispatchBlockIndicators at hblock
        simp [hp,pure,Except.pure] at hblock
      · rw [scanKey_inFlow_eq hp e] at hek
        simp at hek
      · exact ⟨.value,by simp [scanValue_vals _ _ e],.inr rfl⟩
    · have hqlev := dispatchContent_preserves_flowLevel _ _ _ hcontent
      have hp : (adOf p).inFlow = true := by simpa [ScannerState.inFlow,hqlev] using hq
      have hb := flow_content_not_ready hp (hadpeek.trans (preprocess_peek_eq s p c hpre)) hcontent
      rw [ha] at hb; cases hb


open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopKeyTransport
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Proofs.FlowSync

def Origin (a : Array PT) (key : SimpleKeyState) : Prop :=
  key.possible = true → 0 < key.tokenIndex ∧ key.tokenIndex+1 < a.size ∧
    ReservationHead a[key.tokenIndex-1]!.val

structure Origins (s : ScannerState) : Prop where
  active : s.inFlow = true → Origin s.tokens s.simpleKey
  parked : ∀ j, 0 < j → j < s.simpleKeyStack.size → Origin s.tokens s.simpleKeyStack[j]!

lemma Origin.keep {a b : Array PT} {k : SimpleKeyState} (h : Origin a k)
    (ht : SlotTransport a b) : Origin b k := by
  intro hp
  obtain ⟨hi,hsize,hh⟩ := h hp
  obtain ⟨hsz,he⟩ := ht
  have hj : k.tokenIndex-1 < a.size := by omega
  have hj' : k.tokenIndex-1 < b.size := by omega
  refine ⟨hi,by omega,?_⟩
  rw [getElem!_pos a (k.tokenIndex-1) hj] at hh
  rw [getElem!_pos b (k.tokenIndex-1) hj']
  rcases he (k.tokenIndex-1) hj with heq | ⟨hph,_⟩
  · rwa [heq]
  · rw [hph] at hh
    simp [ReservationHead,YamlToken.opensFlowEntry] at hh

lemma Origin.trans {a b : Array PT} {k l : SimpleKeyState} (h : Origin a k)
    (ht : SlotTransport a b) (hk : l.possible = true → k.possible = true ∧ l.tokenIndex = k.tokenIndex) :
    Origin b l := by
  intro hp
  obtain ⟨hp',he⟩ := hk hp
  have hh := h.keep ht hp'
  rwa [he]

lemma origins_transfer {p q : ScannerState} (hp : Origins p) (ht : SlotTransport p.tokens q.tokens)
    (hs : FlowSync p) (hq : FlowSync q) (hm : KeyMove p q) : Origins q := by
  have hsp := stack_size_eq_level hs
  have hsq := stack_size_eq_level hq
  rcases hm with ⟨hst,hk⟩ | ⟨hst,hk⟩ | ⟨hst,hk⟩
  · have hl : q.flowLevel = p.flowLevel := by rw [←hsq, ←hsp, hst]
    refine ⟨fun hflow => ?_, fun j hj hjl => ?_⟩
    · have hpflow : p.inFlow = true := by simpa [ScannerState.inFlow,hl] using hflow
      exact (hp.active hpflow).trans ht hk
    · rw [hst] at hjl ⊢
      exact (hp.parked j hj hjl).keep ht
  · refine ⟨?_,fun j hj hjl => ?_⟩
    · intro _ h; rw [hk] at h; cases h
    · by_cases hlt : j < p.simpleKeyStack.size
      · have hh : q.simpleKeyStack[j]! = p.simpleKeyStack[j]! := by
          rw [hst,getElem!_pos (p.simpleKeyStack.push p.simpleKey) j (by simp; omega),
            getElem!_pos p.simpleKeyStack j hlt]
          simp [Array.getElem_push,hlt]
        rw [hh]
        exact (hp.parked j hj hlt).keep ht
      · have hjEq : j = p.simpleKeyStack.size := by rw [hst,Array.size_push] at hjl; omega
        have hpflow : p.inFlow = true := by
          unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
        have hh : q.simpleKeyStack[j]! = p.simpleKey := by
          rw [hst,hjEq,getElem!_pos (p.simpleKeyStack.push p.simpleKey) _ (by simp)]
          simp [Array.getElem_push]
        rw [hh]
        exact (hp.active hpflow).keep ht
  · refine ⟨fun hflow => ?_,fun j hj hjl => ?_⟩
    · have hpos : 0 < q.flowLevel := by simpa [ScannerState.inFlow] using hflow
      have hsz : 1 < p.simpleKeyStack.size := by
        rw [hst,Array.size_pop] at hsq
        omega
      have hi : p.simpleKeyStack.size-1 < p.simpleKeyStack.size := by omega
      have he : p.simpleKeyStack.back?.getD {} = p.simpleKeyStack[p.simpleKeyStack.size-1]! := by
        unfold Array.back?
        rw [Array.getElem?_eq_getElem hi,getElem!_pos p.simpleKeyStack (p.simpleKeyStack.size-1) hi]
        rfl
      rw [hk,he]
      exact (hp.parked _ (by omega) hi).keep ht
    · have hlt : j < p.simpleKeyStack.size := by rw [hst,Array.size_pop] at hjl; omega
      have he : q.simpleKeyStack[j]! = p.simpleKeyStack[j]! := by
        rw [getElem!_pos q.simpleKeyStack j hjl, getElem!_pos p.simpleKeyStack j hlt]
        simp [hst]
      rw [he]
      exact (hp.parked j hj hlt).keep ht


lemma fresh_ready {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hsize : s.tokens.size < p.tokens.size) :
    s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none ∧ p.simpleKey.tokenIndex = s.tokens.size := by
  have hfl : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨u,hu,hp⟩ := preprocess_inFlow_elim hfl hpre
  have hut := skipToContent_preserves_tokens s u hu
  have huf : u.inFlow = true := by
    have he := skipToContent_preserves_flowLevel s u hu
    simpa [ScannerState.inFlow,he] using hf
  have hua := skipToContent_preserves_simpleKeyAllowed_inFlow s u hfl hu
  have hue := skipToContent_preserves_explicitKeyLine s u hu
  unfold saveSimpleKey at hp
  split at hp
  · rw [hp,hut] at hsize; omega
  · rename_i hno
    have hek : u.explicitKeyLine = none := by
      rw [huf] at hno
      cases hke : u.explicitKeyLine <;> simp_all
    split at hp
    · rename_i hallow
      refine ⟨?_,?_,?_⟩
      · rwa [hua] at hallow
      · rwa [hue] at hek
      · rw [hp]; exact congrArg Array.size hut
    · rw [hp,hut] at hsize; omega

lemma origin_pre {input : String} {s p : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (ho : Origins s)
    (h : Pre s p n) (hpre : scanNextToken_preprocess s = .ok (some (p,c))) :
    Origins p := by
  have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hslot := pre_slots h
  refine ⟨?_,?_⟩
  · intro hpf
    have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hpf
    rcases h.key with ⟨_,he⟩ | fresh
    · rw [he]
      exact (ho.active hsf).keep hslot
    · intro _
      have hsize : s.tokens.size < p.tokens.size := by have := fresh.size; omega
      obtain ⟨hallow,hek,hidx⟩ := fresh_ready hsf hpre hsize
      obtain ⟨t,ht,htail⟩ := ready_tail_of_prefix path hsf hallow hek
      have hsz : 0 < s.tokens.size := by
        by_cases he : 0 < s.tokens.size
        · exact he
        · have hempty : s.tokens = #[] := Array.eq_empty_of_size_eq_zero (by omega)
          simp [vals,toks,hempty] at ht
      have hi : s.tokens.size-1 < s.tokens.size := by omega
      have hip : s.tokens.size-1 < p.tokens.size := by omega
      have hlast : (vals s).getLast? = some s.tokens[s.tokens.size-1].val := by
        unfold vals toks
        rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
          Array.getElem?_toList,Array.getElem?_eq_getElem hi]
        rfl
      rw [hlast] at ht
      have he := Option.some.inj ht
      have hsame := h.old (s.tokens.size-1) hi
      rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hip] at hsame
      refine ⟨by omega,by have := fresh.size; omega,?_⟩
      rw [hidx,getElem!_pos p.tokens (s.tokens.size-1) hip,Option.some.inj hsame,he]
      exact htail
  · intro j hj hjl
    rw [h.stack] at hjl ⊢
    exact (ho.parked j hj hjl).keep hslot

lemma origins_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (ho : Origins s) (h : scanNextToken s = .ok (some q)) : Origins q := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,_,hak⟩ := fn_inv_of_prefix path
  have horigin := origin_pre path ho hP hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hsyncQ := FlowSync_scanNextToken s q hsync h
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have fin : Disp p q → KeyMove p q → Origins q := fun hD hm =>
    origins_transfer horigin (disp_slots hD hkaP) hsyncP hsyncQ hm
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · have hm := keyMove_structural hstruct
    rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow,hfl] using hnf) hpre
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

lemma origins_seed (input : String) : Origins (scanSeed input) := by
  have hs : Origins ((ScannerState.mk' input).emit .streamStart) := by
    constructor
    · simp [ScannerState.inFlow,ScannerState.mk',ScannerState.emit]
    · intro j hj hlt
      simp [ScannerState.mk',ScannerState.emit] at hlt
  unfold scanSeed
  split
  · refine ⟨?_,?_⟩
    · intro hf
      unfold ScannerState.inFlow at hf
      rw [consumeBOM_preserves_flowLevel] at hf
      simp [ScannerState.mk',ScannerState.emit] at hf
    · rw [consumeBOM_preserves_tokens,consumeBOM_preserves_simpleKeyStack]
      exact hs.parked
  · exact hs

lemma origins_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Origins s := by
  induction path with
  | seed => exact origins_seed input
  | step prev h ih => exact origins_step prev ih h


lemma resolution_at_entry {p q : ScannerState} (hf : p.inFlow = true) (ho : Origin p.tokens p.simpleKey)
    (hv : scanValue p = .ok q)
    (hp : (scanValueClearKey p).simpleKey.possible = true) :
    p.tokens[p.simpleKey.tokenIndex-1]!.val.opensFlowEntry = true := by
  have hkey := scanValueClearKey_keeps p hp
  have hposs : p.simpleKey.possible = true := by rwa [hkey] at hp
  obtain ⟨hidx,hsize,hh⟩ := ho hposs
  rcases hh with he | he
  · exact he
  · have hi : p.simpleKey.tokenIndex-1 < p.tokens.size := by omega
    have htok := scanValueClearKey_preserves_tokens p
    have hfl : (scanValueClearKey p).inFlow = true := by
      unfold ScannerState.inFlow
      rwa [L4YAML.Proofs.EmitterScannability.scanValueClearKey_preserves_flowLevel]
    have hslot : ∃ tok, (scanValueClearKey p).tokens[(scanValueClearKey p).simpleKey.tokenIndex-1]? = some tok ∧ tok.val = .value := by
      rw [htok,hkey,Array.getElem?_eq_getElem hi]
      exact ⟨p.tokens[p.simpleKey.tokenIndex-1],rfl,by rwa [getElem!_pos p.tokens _ hi] at he⟩
    exact (scanValueValidate_not_ok_of_layout hfl hp (by rwa [hkey]) hslot () (scanValue_ok_validate_ok hv)).elim

/-- Any retroactive key created by a flow colon was reserved at an entry
boundary, never after a completed value or after a value marker. -/
lemma retro_key_origin {p q : ScannerState} (hf : p.inFlow = true) (ho : Origin p.tokens p.simpleKey)
    (hk : AllKeysPlaceholderInv p) (hv : scanValue p = .ok q)
    (j : Nat) (hj : j < p.tokens.size)
    (hph : p.tokens[j]!.val = .placeholder)
    (hkey : q.tokens[j]!.val = .key) :
    j = p.simpleKey.tokenIndex+1 ∧ 0 < p.simpleKey.tokenIndex ∧
    p.tokens[p.simpleKey.tokenIndex-1]!.val.opensFlowEntry = true ∧
    q.tokens[p.simpleKey.tokenIndex-1]!.val = p.tokens[p.simpleKey.tokenIndex-1]!.val ∧
    q.tokens[p.simpleKey.tokenIndex]!.val = .placeholder := by
  have htok := (scanValue_inFlow_facts hf hv).1
  have hkc : (scanValueClearKey p).inFlow = true := by
    unfold ScannerState.inFlow
    rwa [L4YAML.Proofs.EmitterScannability.scanValueClearKey_preserves_flowLevel]
  rcases scanValuePrepare_inFlow_tokens hkc with ⟨hfalse,hprep⟩ | ⟨htrue,hprep⟩
  · rw [htok,hprep,scanValueClearKey_preserves_tokens] at hkey
    rw [push_getElem!_below _ hj,hph] at hkey
    cases hkey
  · have he := scanValueClearKey_keeps p htrue
    have hposs : p.simpleKey.possible = true := by rwa [he] at htrue
    obtain ⟨hidx,hsize,_⟩ := ho hposs
    have hhead := resolution_at_entry hf ho hv htrue
    rw [hprep,scanValueClearKey_preserves_tokens,he] at htok
    have hjEq : j = p.simpleKey.tokenIndex+1 := by
      by_cases heq : j = p.simpleKey.tokenIndex+1
      · exact heq
      · rw [htok,push_getElem!_below _ (by simpa only [Array.size_setIfInBounds] using hj),
          setIfInBounds_getElem!_ne (by omega),hph] at hkey
        cases hkey
    refine ⟨hjEq,hidx,hhead,?_,?_⟩
    · rw [htok,push_getElem!_below _ (by simp [Array.size_setIfInBounds]; omega),
        setIfInBounds_getElem!_ne (by omega)]
    · rw [htok,push_getElem!_below _ (by simp [Array.size_setIfInBounds]; omega),
        setIfInBounds_getElem!_ne (by omega),getElem!_pos p.tokens _ (by omega)]
      exact (hk.1 hposs).2.2.1 (by omega)

end L4YAML.Tests.Guards.FlowKeyOrigin
