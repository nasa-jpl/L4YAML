module
public import L4YAML.Proofs.GrammarEquivalence.FinishedParkGate

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace L4YAML.Tests.Guards.FlowMarkerGate

lemma dispatchFlow_docStart {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    t.docStartLine = s.docStartLine := by
  rcases L4YAML.Proofs.StepFacts.flow_elim h with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,he⟩
  · unfold scanFlowSequenceStart; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowSequenceEnd; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowMappingStart; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowMappingEnd; simp [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · unfold scanFlowEntry at he
    simp only [bind,Except.bind,pure,Except.pure] at he
    repeat' split at he
    all_goals first | cases he | (simp at he; subst he)
    all_goals change (s.emit .flowEntry).advance.docStartLine = s.docStartLine
    all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine]

lemma scanValue_docStart {s t : ScannerState} (h : scanValue s = .ok t) :
    t.docStartLine = s.docStartLine := by
  have hClear := (scanValueClearKey_sameLine_reads s).2.2.2.2
  have hPrep : (scanValuePrepare (scanValueClearKey s)).docStartLine = (scanValueClearKey s).docStartLine := by
    unfold scanValuePrepare
    repeat' split
    all_goals first | rfl | (unfold pushMappingIndent; repeat' split; all_goals rfl)
  unfold scanValue at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | cases h | (simp at h; subst h)
  all_goals change ((scanValuePrepare (scanValueClearKey s)).emit .value).advance.docStartLine = s.docStartLine
  all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine,hPrep,hClear]

lemma dispatchBlock_docStart_inFlow {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some t)) (hf : s.inFlow = true) :
    t.docStartLine = s.docStartLine := by
  rcases dispatchBlockIndicators_indicator_of_some h with rfl | rfl | rfl
  · have hh := dispatchBlock_dash_scanBlockEntry h
    unfold scanBlockEntry at hh
    simp only [hf,Bool.not_true,ite_false,bind,Except.bind,pure,Except.pure] at hh
    repeat' split at hh
    all_goals first | cases hh | (simp at hh; subst hh)
    all_goals try contradiction
    all_goals change (s.emit .blockEntry).advance.docStartLine = s.docStartLine
    all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · have hh := dispatchBlock_question_scanKey h
    unfold scanKey at hh
    simp only [hf,Bool.not_true,ite_false,bind,Except.bind,pure,Except.pure] at hh
    repeat' split at hh
    all_goals first | cases hh | (simp at hh; subst hh)
    all_goals try contradiction
    all_goals change (s.emit .key).advance.docStartLine = s.docStartLine
    all_goals rw [advance_preserves_docStartLine,emit_preserves_docStartLine]
  · exact scanValue_docStart (dispatchBlock_colon_scanValue h)

lemma flow_step_docStart {s t : ScannerState} (h : scanNextToken s = .ok (some t))
    (h1 : 1 ≤ s.flowLevel) (ha : s.allowDirectives = false) :
    t.docStartLine = s.docStartLine := by
  obtain ⟨p,c,hp,_,hd⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h
  have hfl := preprocess_preserves_flowLevel _ _ _ hp
  have hf : p.inFlow = true := by unfold ScannerState.inFlow; simp [hfl]; omega
  have had : p.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp]; exact ha
  have hdoc := preprocess_preserves_docStartLine _ _ _ hp
  rcases hd with hd | ⟨a,ha,hd⟩
  · exact (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success p t c hf had hd).elim
  have hF : a.inFlow = true ∧ a.docStartLine = s.docStartLine := by
    rcases ha with rfl | rfl <;> exact ⟨hf,hdoc⟩
  rcases hd with hd | hd | hd
  · exact (dispatchFlow_docStart hd).trans hF.2
  · exact (dispatchBlock_docStart_inFlow hd hF.1).trans hF.2
  · exact (dispatchContent_docStartLine hd).trans hF.2

lemma open_step_docStart {s p t : ScannerState} {c : Char}
    (h : scanNextToken s = .ok (some t)) (h0 : s.flowLevel = 0) (h1 : 1 ≤ t.flowLevel)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    t.docStartLine = p.docStartLine := by
  obtain ⟨q,d,hq,_,hd⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = c := by simpa using hq.symm.trans hp
  have hfl := preprocess_preserves_flowLevel _ _ _ hp
  rcases hd with hd | ⟨a,ha,hd⟩
  · have := dispatchStructural_preserves_flowLevel _ _ _ hd; omega
  have hfa : a.flowLevel = 0 ∧ a.docStartLine = q.docStartLine := by
    rcases ha with rfl | rfl <;> exact ⟨hfl.trans h0,rfl⟩
  rcases hd with hd | hd | hd
  · exact (dispatchFlow_docStart hd).trans hfa.2
  · have := dispatchBlockIndicators_preserves_flowLevel _ _ _ hd; omega
  · have := dispatchContent_preserves_flowLevel _ _ _ hd; omega

lemma path_docStart {input : String} {s : ScannerState} {P : ScannerState → Prop}
    (h : KeyOpenPathOn P input s) {d : Option Nat}
    (hp : ∀ p, P p → p.docStartLine = d) :
    s.docStartLine = d := by
  induction h with
  | opened path h h0 h1 hpre _ hP =>
    exact (open_step_docStart h h0 h1 hpre).trans (hp _ hP)
  | step h hs h1 _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,had,_,_⟩ := h.base
    exact (flow_step_docStart hs h1 had).trans ih

end L4YAML.Tests.Guards.FlowMarkerGate
