module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleCut

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerFlowCollection
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarRoleFlowPlan

/-- A native dispatch is constructed from grammar evidence, with its real
landing, typed stack and lexical role. The entire scan step is not assumed. -/
def FlowReceipt (s : ScannerState) (c : Char) (r : SurfPos)
    (k : List Bool) (role : Role) : Prop :=
  ∃ t, scanNextToken_dispatchFlowIndicators s c = .ok (some t) ∧
    ScannerSurfCorr t r ∧ agrees t k ∧ nativeRole t = role ∧ LastTokenReal t.tokens

lemma open_seq {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit '[' q r) (hs : agrees s stack)
    (hr : Can s.inFlow .starter (nativeRole s)) : FlowReceipt s '[' r (true::stack) .fresh := by
  obtain ⟨hd,hcorr,hrole⟩ := open_seq_native hc hl hr
  refine ⟨scanFlowSequenceStart s,hd,hcorr,?_,hrole,?_⟩
  · unfold agrees at *
    rw [scanFlowSequenceStart_pushes_true]
    simp [hs]
  · rw [(scanFlowSequenceStart_accepts s hc hl).2]
    exact lastTokenReal_push (by simp)

lemma open_map {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit '{' q r) (hs : agrees s stack)
    (hr : Can s.inFlow .starter (nativeRole s)) : FlowReceipt s '{' r (false::stack) .fresh := by
  obtain ⟨hd,hcorr,hrole⟩ := open_map_native hc hl hr
  refine ⟨scanFlowMappingStart s,hd,hcorr,?_,hrole,?_⟩
  · unfold agrees at *
    rw [scanFlowMappingStart_pushes_false]
    simp [hs]
  · rw [(scanFlowMappingStart_accepts s hc hl).2]
    exact lastTokenReal_push (by simp)

lemma close_seq {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit ']' q r) (hs : agrees s (true::stack))
    (hf : FlowSync s) (hv : validateFlowClose (scanFlowSequenceEnd s) = .ok ()) :
    FlowReceipt s ']' r stack .json := by
  obtain ⟨hd,hcorr,hrole⟩ := close_seq_native hc hl hs hf hv
  refine ⟨scanFlowSequenceEnd s,hd,hcorr,?_,hrole,?_⟩
  · unfold agrees
    rw [scanFlowSequenceEnd_pops]
    exact agrees_pop hs
  · rw [(scanFlowSequenceEnd_accepts s hc hl).2]
    exact lastTokenReal_push (by simp)

lemma close_map {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit '}' q r) (hs : agrees s (false::stack))
    (hf : FlowSync s) (hv : validateFlowClose (scanFlowMappingEnd s) = .ok ()) :
    FlowReceipt s '}' r stack .json := by
  obtain ⟨hd,hcorr,hrole⟩ := close_map_native hc hl hs hf hv
  refine ⟨scanFlowMappingEnd s,hd,hcorr,?_,hrole,?_⟩
  · unfold agrees
    rw [scanFlowMappingEnd_pops]
    exact agrees_pop hs
  · rw [(scanFlowMappingEnd_accepts s hc hl).2]
    exact lastTokenReal_push (by simp)

lemma comma {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit ',' q r) (hs : agrees s stack)
    (hf : s.inFlow = true) (hr : nativeRole s ≠ .fresh) :
    FlowReceipt s ',' r stack .fresh := by
  obtain ⟨t,hscan,hcorr,ht⟩ := scanFlowEntry_accepts s hc hl (role_comma_ok hr)
  have hlev : s.flowLevel ≠ 0 := by unfold ScannerState.inFlow at hf; simp at hf; omega
  refine ⟨t,?_,hcorr,?_,role_after_push ht (by decide),?_⟩
  · simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,hscan,hlev,
      checkFlowAdjacency_ok_of_sepChar (s:=s) (c:=',') (by simp)]
  · unfold agrees at *
    rw [scanFlowEntry_preserves_flowStack s t hscan]
    exact hs
  · rw [ht]
    exact lastTokenReal_push (by simp)


end L4YAML.Tests.Guards.GrammarRoleFlowPlan
