module
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitSpanCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ExplicitKeyCoupling
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarExplicitSpanTape (QuestionHead)
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarSpanColonAccept (LineGuard)
namespace L4YAML.Tests.Guards.GrammarExplicitOriginAlignment

/-- The source's live explicit entry is reflected by the actual native
explicit-key stamp, either active or at its exact parked frame. Its line
need not equal the colon's line. -/
structure ExplicitAligned (s : ScannerState) (live : List Origin) : Prop where
  size : s.explicitKeyStack.size=s.flowLevel
  active : ∀ n ∈ live, n.depth=s.flowLevel → s.explicitKeyLine.isSome=true
  parked : ∀ n ∈ live, n.depth<s.flowLevel →
    ∃ line col, s.explicitKeyStack[n.depth]?=some (some line,col)

lemma ExplicitAligned.seed {s : ScannerState} (hsize : s.explicitKeyStack.size=s.flowLevel) : ExplicitAligned s [] :=
  ⟨hsize,by simp,by simp⟩

lemma prep_explicit_line {s p : ScannerState} {c : Char} (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : p.explicitKeyLine=s.explicitKeyLine := by
  obtain ⟨w,hw,he⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim (by simpa [ScannerState.inFlow] using hf) hp
  rw [he,saveSimpleKey_preserves_explicitKeyLine,skipToContent_preserves_explicitKeyLine _ _ hw]

/-- An actual native question installs exactly the required explicit stamp. -/
lemma native_question_stamp {p t : ScannerState} (h : scanKey p=.ok t) : t.explicitKeyLine=some p.line := by
  unfold scanKey at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (simp at h; subst t; rfl)

lemma no_new_nonquestion {d q role old new} (hd : ExplicitDelta d q role old new)
    (hc : ¬ QuestionHead q) : ∀ n ∈ new, n ∈ old := by
  intro n hn
  rcases hd.1 n hn with he|⟨_,_,_,h⟩
  · exact he
  · exact False.elim (hc h)

lemma old_parked {s : ScannerState} {q : SurfPos} {role : Role} {old new : List Origin}
    (h : ExplicitAligned s old) (hd : ExplicitDelta s.flowLevel q role old new) :
    ∀ n ∈ new, n.depth<s.flowLevel → ∃ line col, s.explicitKeyStack[n.depth]?=some (some line,col) := by
  intro n hn hlt
  rcases hd.1 n hn with he|⟨he,_,_,_⟩
  · exact h.parked n he hlt
  · omega

lemma aligned_question {s p t : ScannerState} {q : SurfPos} {role : Role} {old new : List Origin}
    (h : ExplicitAligned s old) (hd : ExplicitDelta s.flowLevel q role old new)
    (hp : scanNextToken_preprocess s=.ok (some (p,'?'))) (ht : scanKey p=.ok t) : ExplicitAligned t new := by
  have hl := (scanKey_preserves_flowLevel _ _ ht).trans (L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp)
  have hs := (scanKey_preserves_explicitKeyStack _ _ ht).trans (preprocess_preserves_explicitKeyStack _ _ _ hp)
  refine ⟨by rw [hs,hl]; exact h.size,?_,?_⟩
  · intro _ _ _; simp [native_question_stamp ht]
  · intro n hn hlt
    rw [hs,hl] at *
    exact old_parked h hd n hn hlt

lemma aligned_content {s p t : ScannerState} {q : SurfPos} {role : Role} {c : Char} {old new : List Origin}
    (h : ExplicitAligned s old) (hd : ExplicitDelta s.flowLevel q role old new)
    (hc : ¬ QuestionHead q) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : scanNextToken_dispatchContent p c=.ok t) : ExplicitAligned t new := by
  have hl := (dispatchContent_preserves_flowLevel _ _ _ ht).trans (L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp)
  have hs := (dispatchContent_preserves_explicitKeyStack _ _ _ ht).trans (preprocess_preserves_explicitKeyStack _ _ _ hp)
  have he := (dispatchContent_preserves_explicitKeyLine _ _ _ ht).trans (prep_explicit_line hf hp)
  refine ⟨by rw [hs,hl]; exact h.size,?_,?_⟩
  · intro n hn hdepth
    rw [hl] at hdepth; rw [he]
    exact h.active n (no_new_nonquestion hd hc n hn) hdepth
  · intro n hn hlt
    rw [hl] at hlt; rw [hs]
    exact old_parked h hd n hn hlt

lemma reset {s t : ScannerState} {q : SurfPos} {role : Role} {old new : List Origin}
    (h : ExplicitAligned s old) (hd : ExplicitDelta s.flowLevel q role old new)
    (hbound : ∀ n ∈ new, n.depth<s.flowLevel) (hl : t.flowLevel=s.flowLevel)
    (hs : t.explicitKeyStack=s.explicitKeyStack) : ExplicitAligned t new := by
  refine ⟨by rw [hs,hl]; exact h.size,?_,?_⟩
  · intro n hn he; have := hbound n hn; omega
  · intro n hn _; rw [hs]; exact old_parked h hd n hn (hbound n hn)

lemma push {s p t : ScannerState} {q : SurfPos} {role : Role} {c : Char} {old new : List Origin}
    (h : ExplicitAligned s old) (hd : ExplicitDelta s.flowLevel q role old new)
    (hc : ¬ QuestionHead q) (hbound : ∀ n ∈ old, n.depth≤s.flowLevel)
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hl : t.flowLevel=p.flowLevel+1) (hs : t.explicitKeyStack=p.explicitKeyStack.push (p.explicitKeyLine,p.explicitKeyCol)) :
    ExplicitAligned t new := by
  have hpl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have hps := preprocess_preserves_explicitKeyStack _ _ _ hp
  have hsize : p.explicitKeyStack.size=s.flowLevel := hps ▸ h.size
  have hb : ∀ n ∈ new, n.depth≤s.flowLevel := fun n hn => hbound n (no_new_nonquestion hd hc n hn)
  refine ⟨by rw [hs,Array.size_push,hsize,hl,hpl],?_,?_⟩
  · intro n hn he; have := hb n hn; omega
  · intro n hn _
    by_cases he : n.depth=s.flowLevel
    · have hsome := h.active n (no_new_nonquestion hd hc n hn) he
      rw [←prep_explicit_line hf hp] at hsome
      cases hx : p.explicitKeyLine with
      | none => simp [hx] at hsome
      | some l =>
        refine ⟨l,p.explicitKeyCol,?_⟩
        rw [hs,he,←hsize,Array.getElem?_push,ite_eq_left rfl,hx]
    · have hh : n.depth<s.flowLevel := by have := hb n hn; omega
      obtain ⟨l,col,hk⟩ := old_parked h hd n hn hh
      refine ⟨l,col,?_⟩
      rw [hs,hps,Array.getElem?_push_lt (by rw [h.size]; exact hh)]
      simpa [Array.getElem?_eq_getElem (by rw [h.size]; exact hh)] using hk

lemma pop {s p t : ScannerState} {q : SurfPos} {role : Role} {c : Char} {old new : List Origin}
    (h : ExplicitAligned s old) (hd : ExplicitDelta s.flowLevel q role old new)
    (hb : ∀ n ∈ new, n.depth≤s.flowLevel-1) (hf : 0<s.flowLevel)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hl : t.flowLevel=p.flowLevel-1) (hs : t.explicitKeyStack=p.explicitKeyStack.pop)
    (he : t.explicitKeyLine=(p.explicitKeyStack.back?.getD (none,-1)).1) : ExplicitAligned t new := by
  have hpl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have hps := preprocess_preserves_explicitKeyStack _ _ _ hp
  have hsize : p.explicitKeyStack.size=s.flowLevel := hps ▸ h.size
  refine ⟨by rw [hs,Array.size_pop,hsize,hl,hpl],?_,?_⟩
  · intro n hn heq
    have hlt : n.depth<s.flowLevel := by have := hb n hn; omega
    obtain ⟨l,col,hk⟩ := old_parked h hd n hn hlt
    rw [hl,hpl] at heq
    rw [he,Array.back?_eq_getElem?,hsize,←heq,hps,hk]
    rfl
  · intro n hn hlt
    have hd' : n.depth<s.flowLevel := by omega
    obtain ⟨l,col,hk⟩ := old_parked h hd n hn hd'
    refine ⟨l,col,?_⟩
    rw [hs,hps,Array.getElem?_pop]
    have hlt' : n.depth<s.explicitKeyStack.size-1 := by rw [h.size]; omega
    simp [hlt',hk]

/-- The exact source note at the current explicit owner makes the native
sequence implicit-key line guard vacuous. No equality of lines is needed. -/
lemma explicit_line_guard {s p : ScannerState} {old : List Origin} {n : Origin}
    (h : ExplicitAligned s old) (hn : n∈old) (hdepth : n.depth=s.flowLevel)
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,':'))) : LineGuard p := by
  have hs := h.active n hn hdepth
  rw [←prep_explicit_line hf hp] at hs
  intro _ _ he
  rw [he] at hs; contradiction

end L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
