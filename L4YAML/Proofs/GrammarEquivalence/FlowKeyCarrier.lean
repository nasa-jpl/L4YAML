module
public import L4YAML.Proofs.GrammarEquivalence.FlowKeyOrigin
public import L4YAML.Proofs.Scanner.KeySlot

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopKeyTransport
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowKeyOrigin
namespace L4YAML.Tests.Guards.FlowKeyCarrier

def Carrier (a : Array PT) (k : SimpleKeyState) : Prop :=
  k.possible = true → k.tokenIndex+2 < a.size ∧ a[k.tokenIndex+2]!.val ≠ .placeholder

def ReadyCarrier (a : Array PT) (k : SimpleKeyState) : Prop :=
  k.possible = true → k.tokenIndex+2 = a.size ∨
    (k.tokenIndex+2 < a.size ∧ a[k.tokenIndex+2]!.val ≠ .placeholder)

structure Carriers (s : ScannerState) : Prop where
  active : s.inFlow = true → Carrier s.tokens s.simpleKey
  parked : ∀ j, 0 < j → j < s.simpleKeyStack.size → Carrier s.tokens s.simpleKeyStack[j]!

structure ReadyCarriers (s : ScannerState) : Prop where
  active : s.inFlow = true → ReadyCarrier s.tokens s.simpleKey
  parked : ∀ j, 0 < j → j < s.simpleKeyStack.size → Carrier s.tokens s.simpleKeyStack[j]!

lemma Carrier.keep {a b : Array PT} {k : SimpleKeyState} (h : Carrier a k)
    (ht : SlotTransport a b) : Carrier b k := by
  intro hp
  obtain ⟨hi,hn⟩ := h hp
  obtain ⟨hs,he⟩ := ht
  refine ⟨by omega,?_⟩
  rw [getElem!_pos a _ hi] at hn
  rw [getElem!_pos b _ (by omega)]
  rcases he _ hi with heq | ⟨hph,_⟩
  · rwa [heq]
  · exact (hn hph).elim

lemma Carrier.trans {a b : Array PT} {k l : SimpleKeyState} (h : Carrier a k)
    (ht : SlotTransport a b) (hk : l.possible = true → k.possible = true ∧ l.tokenIndex = k.tokenIndex) :
    Carrier b l := by
  intro hp
  obtain ⟨hp',he⟩ := hk hp
  have hh := h.keep ht hp'
  rwa [he]

lemma Carrier.ready {a : Array PT} {k : SimpleKeyState} (h : Carrier a k) :
    ReadyCarrier a k := fun hp => .inr (h hp)

lemma ReadyCarrier.fill {a b : Array PT} {k : SimpleKeyState} (h : ReadyCarrier a k)
    (ht : SlotTransport a b) (hs : b.size = a.size+1)
    (hl : b[b.size-1]!.val ≠ .placeholder) :
    Carrier b k := by
  intro hp
  rcases h hp with he | hh
  · refine ⟨by omega,?_⟩
    rwa [show k.tokenIndex+2 = b.size-1 by omega]
  · exact (Carrier.keep (k:=k) (fun _ => hh) ht) hp

lemma ready_pre {input : String} {s p : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (ho : Carriers s)
    (h : Pre s p n) (hpre : scanNextToken_preprocess s = .ok (some (p,c))) :
    ReadyCarriers p := by
  have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hslot := pre_slots h
  refine ⟨?_,?_⟩
  · intro hpf
    have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hpf
    rcases h.key with ⟨_,he⟩ | fresh
    · rw [he]
      exact ((ho.active hsf).keep hslot).ready
    · intro _
      exact .inl (by rw [fresh.idx,fresh.size])
  · intro j hj hjl
    rw [h.stack] at hjl ⊢
    exact (ho.parked j hj hjl).keep hslot

lemma step_appends_inFlow {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q)) (hpf : p.inFlow = true) :
    q.tokens.size = p.tokens.size+1 := by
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
  · obtain ⟨tok,ht,_,_,_⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchFlow_pushes hflow
    rw [ht,hadtok,Array.size_push]
  · have hsize := block_inFlow_one (by rwa [hadflow]) hblock
    rwa [hadtok] at hsize
  · obtain ⟨t,ht,_⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    have hlen := congrArg List.length ht
    simpa [vals,toks,hadtok] using hlen

/-- Transfer once an actual flow step upgrades a fresh active reservation to
a real carrier. Parked positive-depth keys already carry a real token. -/
lemma carriers_transfer {p q : ScannerState} (hp : ReadyCarriers p) (ht : SlotTransport p.tokens q.tokens)
    (hs : FlowSync p) (hq : FlowSync q) (hm : KeyMove p q)
    (fill : p.inFlow = true → q.inFlow = true → Carrier q.tokens p.simpleKey) :
    Carriers q := by
  have hsp := stack_size_eq_level hs
  have hsq := stack_size_eq_level hq
  rcases hm with ⟨hst,hk⟩ | ⟨hst,hk⟩ | ⟨hst,hk⟩
  · have hl : q.flowLevel = p.flowLevel := by rw [←hsq, ←hsp, hst]
    refine ⟨fun hflow => ?_,fun j hj hjl => ?_⟩
    · have hpflow : p.inFlow = true := by simpa [ScannerState.inFlow,hl] using hflow
      exact (fill hpflow hflow).trans ⟨Nat.le_refl _,fun _ _ => .inl rfl⟩ hk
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
        have hqflow : q.inFlow = true := by
          unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
        have hh : q.simpleKeyStack[j]! = p.simpleKey := by
          rw [hst,hjEq,getElem!_pos (p.simpleKeyStack.push p.simpleKey) _ (by simp)]
          simp [Array.getElem_push]
        rw [hh]
        exact fill hpflow hqflow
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

lemma carriers_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (ho : Carriers s) (h : scanNextToken s = .ok (some q)) : Carriers q := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,_,hak⟩ := fn_inv_of_prefix path
  have hready := ready_pre path ho hP hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hsyncQ := FlowSync_scanNextToken s q hsync h
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have fin : Disp p q → KeyMove p q → Carriers q := fun hD hm =>
    carriers_transfer hready (disp_slots hD hkaP) hsyncP hsyncQ hm (fun hpf hqf => by
      have hsz := step_appends_inFlow path hpre h hpf
      have hdp := no_pending_in_flow_of_prefix (path.step h) hqf
      have hreal := lastReal_of_prefix (path.step h) hdp
      exact (hready.active hpf).fill (disp_slots hD hkaP) hsz hreal.2)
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

lemma carriers_seed (input : String) : Carriers (scanSeed input) := by
  have hs : Carriers ((ScannerState.mk' input).emit .streamStart) := by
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

lemma carriers_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Carriers s := by
  induction path with
  | seed => exact carriers_seed input
  | step prev h ih => exact carriers_step prev ih h




lemma filled_nonkey {s : ScannerState} {k : SimpleKeyState}
    (h : L4YAML.Proofs.KeySlot.Filled s k) : s.tokens[k.tokenIndex+2]!.val ≠ .key := by
  obtain ⟨t,ts,hd,hi⟩ := L4YAML.Proofs.KeySlot.slotOf_cons h.2
  have hnk := (hi.mp h.1).2.1
  have he : s.tokens[k.tokenIndex+2]? = some t := by
    have he : (s.tokens.toList.drop (k.tokenIndex+2))[0]? = some t := by rw [hd]; rfl
    rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList] at he
    exact he
  rw [Array.getElem?_eq_getElem h.2] at he
  rw [getElem!_pos s.tokens _ h.2,Option.some.inj he]
  exact hnk

/-- The first body behind any filled positive-flow reservation is real and
not another key marker, even after preprocessing. -/
lemma ready_body {input : String} {s p : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (h : Pre s p n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = true) (hp : p.simpleKey.possible = true)
    (hi : p.simpleKey.tokenIndex+2 < p.tokens.size) :
    p.tokens[p.simpleKey.tokenIndex+2]!.val ≠ .placeholder ∧
    p.tokens[p.simpleKey.tokenIndex+2]!.val ≠ .key := by
  have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hf
  have hc := ready_pre path (carriers_of_prefix path) h hpre
  have hnonph := (hc.active hf hp).resolve_left (by omega)
  refine ⟨hnonph.2,?_⟩
  rcases h.key with ⟨_,he⟩ | fresh
  · have hposs : s.simpleKey.possible = true := by rwa [he] at hp
    have hkept := L4YAML.Proofs.KeySlot.kept_along path
    have hfilled := (hkept.1 hposs).resolve_right (by simp [hsf])
    have hnot := filled_nonkey hfilled
    have hsame := h.old (s.simpleKey.tokenIndex+2) hfilled.2
    rw [he] at hi ⊢
    rw [Array.getElem?_eq_getElem hfilled.2,Array.getElem?_eq_getElem hi] at hsame
    rw [getElem!_pos p.tokens _ hi,Option.some.inj hsame]
    rwa [getElem!_pos s.tokens _ hfilled.2] at hnot
  · rw [fresh.idx,fresh.size] at hi
    omega

end L4YAML.Tests.Guards.FlowKeyCarrier
