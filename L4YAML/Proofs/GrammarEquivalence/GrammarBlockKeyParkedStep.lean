module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedDispatch

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockKeyParkedStep

lemma native_flow_cases {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c=.ok (some t)) :
    t=scanFlowSequenceStart s ∨ t=scanFlowSequenceEnd s ∨
    t=scanFlowMappingStart s ∨ t=scanFlowMappingEnd s ∨ scanFlowEntry s=.ok t := by
  have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals try contradiction
  all_goals try simp only [Except.ok.injEq,Option.some.injEq] at h
  all_goals first
    | exact .inl h.symm
    | exact .inr (.inl h.symm)
    | exact .inr (.inr (.inl h.symm))
    | exact .inr (.inr (.inr (.inl h.symm)))
    | exact .inr (.inr (.inr (.inr (by subst_vars; assumption))))
    | cases h

lemma ad_stack (s : ScannerState) : (adOf s).simpleKeyStack=s.simpleKeyStack := by unfold adOf; split <;> rfl
lemma ad_input (s : ScannerState) : (adOf s).input=s.input := by unfold adOf; split <;> rfl
lemma ad_key (s : ScannerState) : (adOf s).simpleKey=s.simpleKey := by unfold adOf; split <;> rfl

/-- The native scanner cannot overwrite any suspended slot which is still
    present after a successful transition, regardless of its content branch
    or the depth of nested flow work. -/
lemma stack_slot_preserved {s t : ScannerState} (hs : scanNextToken s=.ok (some t))
    {j : Nat} (hj : j<s.simpleKeyStack.size) (ht : j<t.simpleKeyStack.size) :
    t.simpleKeyStack[j]?=s.simpleKeyStack[j]? := by
  cases recipe_of_success hs with
  | structural hp _ hd =>
    rw [dispatchStructural_preserves_simpleKeyStack _ _ _ hd,preprocess_preserves_simpleKeyStack _ _ _ hp]
  | indicator hp _ _ _ _ hd =>
    rw [dispatchBlockIndicators_preserves_simpleKeyStack _ _ _ hd,ad_stack,
      preprocess_preserves_simpleKeyStack _ _ _ hp]
  | content hp _ _ _ _ _ _ hd =>
    rw [dispatchContent_preserves_simpleKeyStack _ _ _ hd,ad_stack,
      preprocess_preserves_simpleKeyStack _ _ _ hp]
  | flow hp hg hstr hcg hd =>
    rename_i p c
    have he : (adOf p).simpleKeyStack=s.simpleKeyStack := by rw [ad_stack,preprocess_preserves_simpleKeyStack _ _ _ hp]
    have hja : j<(adOf p).simpleKeyStack.size := by rwa [he]
    rcases native_flow_cases hd with rfl|rfl|rfl|rfl|hentry
    · rw [scanFlowSequenceStart_stack_pushed,Array.getElem?_push_lt hja,←Array.getElem?_eq_getElem hja,he]
    · rw [scanFlowSequenceEnd_stack_popped,Array.getElem?_pop,he]
      rw [scanFlowSequenceEnd_stack_popped,Array.size_pop,he] at ht
      simp [ht]
    · rw [scanFlowMappingStart_stack_pushed,Array.getElem?_push_lt hja,←Array.getElem?_eq_getElem hja,he]
    · rw [scanFlowMappingEnd_stack_popped,Array.getElem?_pop,he]
      rw [scanFlowMappingEnd_stack_popped,Array.size_pop,he] at ht
      simp [ht]
    · rw [scanFlowEntry_preserves_simpleKeyStack _ _ hentry,he]

lemma park_step {i : String} {s t : ScannerState} {key : SurfPos} {j : Nat}
    (path : ScanPrefix i s) (h : Parked s j key) (hs : scanNextToken s=.ok (some t))
    (hj : j<t.simpleKeyStack.size) : Parked t j key :=
  park_transport h ((prefix_input (.step path hs)).trans (prefix_input path).symm)
    (stack_slot_preserved hs (parked_index h) hj)

/-- If a positive-depth scanner returns to depth zero, the actual native
    transition is a closing bracket at depth one, not an unrelated state. -/
lemma actual_outer_close {s t : ScannerState}
    (hs : scanNextToken s=.ok (some t)) (hpos : 0<s.flowLevel) (hz : t.flowLevel=0) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧ p.flowLevel=1 ∧
      (t=scanFlowSequenceEnd (adOf p) ∨ t=scanFlowMappingEnd (adOf p)) := by
  cases recipe_of_success hs with
  | structural hp _ hd =>
    rw [dispatchStructural_preserves_flowLevel _ _ _ hd,preprocess_preserves_flowLevel _ _ _ hp] at hz
    omega
  | indicator hp _ _ _ _ hd =>
    rw [dispatchBlockIndicators_preserves_flowLevel _ _ _ hd,adOf_flowLevel,
      preprocess_preserves_flowLevel _ _ _ hp] at hz
    omega
  | content hp _ _ _ _ _ _ hd =>
    rw [dispatchContent_preserves_flowLevel _ _ _ hd,adOf_flowLevel,
      preprocess_preserves_flowLevel _ _ _ hp] at hz
    omega
  | flow hp hg hstr hcg hd =>
    rename_i p c
    have ha : (adOf p).flowLevel=p.flowLevel := adOf_flowLevel p
    have hb : p.flowLevel=s.flowLevel := preprocess_preserves_flowLevel _ _ _ hp
    rcases native_flow_cases hd with rfl|rfl|rfl|rfl|hentry
    · rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,ha,hb] at hz; omega
    · rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos _ (by rw [ha,hb]; exact hpos),ha] at hz
      exact ⟨p,c,hp,by omega,.inl rfl⟩
    · rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,ha,hb] at hz; omega
    · rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos _ (by rw [ha,hb]; exact hpos),ha] at hz
      exact ⟨p,c,hp,by omega,.inr rfl⟩
    · rw [scanFlowEntry_preserves_flowLevel _ _ hentry,ha,hb] at hz; omega

/-- The whole saved block origin at slot zero reappears on an actual
    outermost native close. All preparation/dispatch and depth facts are
    recovered from the scanner's actual execution. -/
lemma park_restore_outer {i : String} {s t : ScannerState} {key : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (h : Parked s 0 key) (hpos : 0<s.flowLevel) (hz : t.flowLevel=0) : Held t key := by
  obtain ⟨p,c,hp,hpf,hclose⟩ := actual_outer_close hs hpos hz
  have hp' := parked_prepare h hp
  have ha : Parked (adOf p) 0 key := park_transport hp' (ad_input p) (by rw [ad_stack])
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hps : (adOf p).simpleKeyStack.size=1 := by
    rw [ad_stack,preprocess_preserves_simpleKeyStack _ _ _ hp,hsync.2,←hsync.1,
      ←preprocess_preserves_flowLevel _ _ _ hp,hpf]
  have ha' : Parked (adOf p) ((adOf p).simpleKeyStack.size-1) key := by rw [hps]; exact ha
  rcases hclose with rfl|rfl
  · exact park_restore_seq ha'
  · exact park_restore_map ha'

end L4YAML.Tests.Guards.GrammarBlockKeyParkedStep
