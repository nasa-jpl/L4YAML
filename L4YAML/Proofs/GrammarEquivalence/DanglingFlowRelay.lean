module
public import L4YAML.Proofs.GrammarEquivalence.CompletedDanglingColon

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.DanglingContentRelay
namespace L4YAML.Tests.Guards.DanglingFlowRelay

lemma AnchorHeld.dangling_at_close {sc0 s_bc s_cl : ScannerState} {p : PT}
    (h : AnchorHeld sc0 s_bc 0) (htok : s_cl.tokens = s_bc.tokens.push p)
    (hcl : p.val.isFlowClose = true) (hind : s_cl.indents = s_bc.indents)
    (hflow : s_cl.inFlow = false) : danglingNodePos? s_cl ≠ none := by
  intro hnd
  have hph : p.val ≠ .placeholder := by cases hv : p.val <;> simp_all [YamlToken.isFlowClose]
  have hpre : ∀ j, j < s_bc.tokens.size → s_cl.tokens[j]! = s_bc.tokens[j]! :=
    fun j hj => by rw [htok,push_getElem!_below j hj]
  have hlast : prevRealIdx? s_cl.tokens s_cl.tokens.size = some s_bc.tokens.size := by
    rw [htok,Array.size_push]; exact prevRealIdx?_push_top hph
  have hclose : s_cl.tokens[s_bc.tokens.size]!.val.isFlowClose = true := by
    rw [htok,push_getElem!_top]; exact hcl
  exact h.1.2 ((h.1.1.dangling_eq hpre hind hflow hlast hclose).symm.trans hnd)

/-- For a flow run rooted at a dangling property, the original block
reservation stays in stack slot zero until the base close, then is
restored exactly. The guard reappears at that close. -/
lemma anchor_step_restore {input : String} {sc0 s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (h1 : 1 ≤ s.flowLevel) (had : s.allowDirectives = false)
    (hh : AnchorHeld sc0 s (s.flowLevel - 1))
    (hkey : s.simpleKeyStack[0]? = some sc0.simpleKey) :
    (1 ≤ q.flowLevel → AnchorHeld sc0 q (q.flowLevel-1) ∧
        q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
  have hkeep := anchorHeld_of_flow_step hstep h1 had hh
  have hin : s.inFlow = true := by unfold ScannerState.inFlow; simp; omega
  obtain ⟨sp,c,hpre,hs,hdis⟩ := L4YAML.Proofs.FlowKeyRight.step_elim hstep
  have hfl := preprocess_preserves_flowLevel s sp c hpre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rwa [hfl]
  have hp := hh.preprocess hin hpre
  have hstack := preprocess_preserves_simpleKeyStack s sp c hpre
  rcases hdis with hstr | ⟨ad,had',hdisp⟩
  · exact absurd hstr (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp q c hinp (by rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s sp c hpre]; exact had))
  have hfa : ad.flowLevel = s.flowLevel := by rcases had' with rfl | rfl <;> exact hfl
  have hina : ad.inFlow = true := by rcases had' with rfl | rfl <;> exact hinp
  have hsk : ad.simpleKeyStack = s.simpleKeyStack := by rcases had' with rfl | rfl <;> exact hstack
  have ha : AnchorHeld sc0 ad (ad.flowLevel-1) := by
    rw [hfa]; rcases had' with rfl | rfl
    · exact hp
    · exact hp.congr rfl rfl rfl rfl
  have hkeyad : ad.simpleKeyStack[0]? = some sc0.simpleKey := by rw [hsk]; exact hkey
  have hsync := (repInv_of_prefix path).2
  have hslen := hsync.2.trans hsync.1.symm
  have hadlen : ad.simpleKeyStack.size = ad.flowLevel := by rw [hsk,hfa,hslen]
  have keep (hfl' : q.flowLevel = ad.flowLevel) (hsks : q.simpleKeyStack = ad.simpleKeyStack) :
      (1 ≤ q.flowLevel → AnchorHeld sc0 q (q.flowLevel-1) ∧ q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
    refine ⟨fun h => ⟨hkeep.1 h,by rw [hsks]; exact hkeyad⟩,?_⟩
    intro hz; omega
  have opn (hfl' : q.flowLevel = ad.flowLevel+1)
      (hsks : q.simpleKeyStack = ad.simpleKeyStack.push ad.simpleKey) :
      (1 ≤ q.flowLevel → AnchorHeld sc0 q (q.flowLevel-1) ∧ q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
    refine ⟨fun h => ⟨hkeep.1 h,?_⟩,?_⟩
    · rw [hsks,Array.getElem?_push_lt (by omega)]; simpa [Array.getElem?_eq_getElem (by omega : 0 < ad.simpleKeyStack.size)] using hkeyad
    · intro hz; omega
  have cls {t : PT} (hfl' : q.flowLevel = ad.flowLevel-1)
      (htok : q.tokens = ad.tokens.push t) (ht : t.val.isFlowClose = true)
      (hind : q.indents = ad.indents)
      (hsks : q.simpleKeyStack = ad.simpleKeyStack.pop)
      (hrest : q.simpleKey = ad.simpleKeyStack.back?.getD {}) :
      (1 ≤ q.flowLevel → AnchorHeld sc0 q (q.flowLevel-1) ∧ q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
    refine ⟨fun h => ⟨hkeep.1 h,?_⟩,?_⟩
    · have hsz : 0 < ad.simpleKeyStack.pop.size := by simp; omega
      rw [hsks,Array.getElem?_pop,if_pos (by omega)]; exact hkeyad
    · intro hz
      have hbase : ad.flowLevel = 1 := by omega
      have ha' : AnchorHeld sc0 ad 0 := by rwa [show ad.flowLevel-1=0 by omega] at ha
      have hqf : q.inFlow = false := by unfold ScannerState.inFlow; rw [hz]; rfl
      refine ⟨AnchorHeld.dangling_at_close ha' htok ht hind hqf,?_⟩
      rw [hrest,Array.back?_eq_getElem?,show ad.simpleKeyStack.size-1=0 by omega,hkeyad]
      rfl
  rcases hdisp with hflow | hblock | hcontent
  · unfold scanNextToken_dispatchFlowIndicators at hflow
    simp only [bind,Except.bind,pure,Except.pure] at hflow
    split at hflow
    · cases hflow
    · repeat' split at hflow
      all_goals first | cases hflow | (simp only [Except.ok.injEq,Option.some.injEq] at hflow; subst hflow) | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel ad)
          (scanFlowSequenceStart_stack_pushed ad)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos ad (by omega))
          (scanFlowSequenceEnd_tokens ad) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceEnd_preserves_indents ad)
          (scanFlowSequenceEnd_stack_popped ad) (scanFlowSequenceEnd_simpleKey_restored ad)
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel ad)
          (scanFlowMappingStart_stack_pushed ad)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos ad (by omega))
          (scanFlowMappingEnd_tokens ad) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingEnd_preserves_indents ad)
          (scanFlowMappingEnd_stack_popped ad) (scanFlowMappingEnd_simpleKey_restored ad)
      · rename_i hfe
        exact keep (scanFlowEntry_preserves_flowLevel _ _ hfe) (scanFlowEntry_preserves_simpleKeyStack _ _ hfe)
  · exact keep (dispatchBlockIndicators_preserves_flowLevel _ _ _ hblock)
      (dispatchBlockIndicators_preserves_simpleKeyStack _ _ _ hblock)
  · exact keep (dispatchContent_preserves_flowLevel _ _ _ hcontent) (dispatchContent_preserves_simpleKeyStack _ _ _ hcontent)


end L4YAML.Tests.Guards.DanglingFlowRelay
