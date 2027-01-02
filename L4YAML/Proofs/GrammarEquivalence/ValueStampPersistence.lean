module
public import L4YAML.Proofs.GrammarEquivalence.ValueProducerOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.LineBoundClosure
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.ValueStampPersistence
set_option maxHeartbeats 5000000

lemma advanceN_ivl (s : ScannerState) (n : Nat) : (s.advanceN n).implicitValueLine = s.implicitValueLine := by
  unfold ScannerState.advanceN
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold ScannerState.advanceNLoop
    rw [ih,advance_preserves_implicitValueLine]

lemma skipEnd_ivl (s : ScannerState) (n : Nat) :
    (skipToEndOfLineLoop s n).implicitValueLine = s.implicitValueLine := by
  induction n generalizing s with
  | zero => simp [skipToEndOfLineLoop]
  | succ n ih =>
    unfold skipToEndOfLineLoop
    split
    · split
      · rfl
      · rw [ih,advance_preserves_implicitValueLine]
    · rfl

lemma skipToEnd_ivl (s : ScannerState) : (skipToEndOfLine s).implicitValueLine = s.implicitValueLine :=
  skipEnd_ivl _ _

lemma collectDirectiveNameLoop_ivl (s : ScannerState) (name : String) (fuel : Nat) :
    (collectDirectiveNameLoop s name fuel).2.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s name with
  | zero => rfl
  | succ n ih =>
    unfold collectDirectiveNameLoop
    repeat' split
    all_goals first | rfl | exact advance_preserves_implicitValueLine _ | rw [ih,advance_preserves_implicitValueLine]

lemma collectVersionMajorLoop_ivl (s : ScannerState) (name : String) (fuel : Nat) :
    (collectVersionMajorLoop s name fuel).2.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s name with
  | zero => rfl
  | succ n ih =>
    unfold collectVersionMajorLoop
    repeat' split
    all_goals first | rfl | exact advance_preserves_implicitValueLine _ | rw [ih,advance_preserves_implicitValueLine]

lemma collectVersionMinorLoop_ivl (s : ScannerState) (name : String) (fuel : Nat) :
    (collectVersionMinorLoop s name fuel).2.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s name with
  | zero => rfl
  | succ n ih =>
    unfold collectVersionMinorLoop
    repeat' split
    all_goals first | rfl | exact advance_preserves_implicitValueLine _ | rw [ih,advance_preserves_implicitValueLine]

lemma collectTagHandleDirectiveLoop_ivl (s : ScannerState) (name : String) (fuel : Nat) :
    (collectTagHandleDirectiveLoop s name fuel).2.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s name with
  | zero => rfl
  | succ n ih =>
    unfold collectTagHandleDirectiveLoop
    repeat' split
    all_goals first | rfl | exact advance_preserves_implicitValueLine _ | rw [ih,advance_preserves_implicitValueLine]

lemma collectTagPrefixLoop_ivl (s : ScannerState) (name : String) (fuel : Nat) :
    (collectTagPrefixLoop s name fuel).2.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s name with
  | zero => rfl
  | succ n ih =>
    unfold collectTagPrefixLoop
    repeat' split
    all_goals first | rfl | exact advance_preserves_implicitValueLine _ | rw [ih,advance_preserves_implicitValueLine]


lemma documentStart_ivl (p : ScannerState) :
    (scanDocumentStart p).implicitValueLine = p.implicitValueLine := by
  unfold scanDocumentStart
  simp [advanceN_ivl,emit_preserves_implicitValueLine,unwindIndents_preserves_implicitValueLine]

lemma documentEnd_ivl {p q : ScannerState} (h : scanDocumentEnd p = .ok q) :
    q.implicitValueLine = p.implicitValueLine := by
  unfold scanDocumentEnd at h
  simp only [bind,Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst h; simp [advanceN_ivl,emit_preserves_implicitValueLine,unwindIndents_preserves_implicitValueLine])

lemma directive_ivl {p q : ScannerState} (h : scanDirective p = .ok q) :
    q.implicitValueLine = p.implicitValueLine := by
  unfold scanDirective at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · split at h
      · rename_i r hr
        have he := Except.ok.inj h; subst he
        simp only [skipToEnd_ivl]
        unfold scanYamlDirective at hr
        simp only [bind,Except.bind] at hr
        repeat' split at hr
        all_goals try contradiction
        all_goals (simp only [Except.ok.injEq] at hr; subst hr)
        all_goals simp [emitAt_preserves_implicitValueLine,skipWhitespace_preserves_implicitValueLine,
          collectVersionMinorLoop_ivl,collectVersionMajorLoop_ivl,collectDirectiveNameLoop_ivl,advance_preserves_implicitValueLine]
      · contradiction
    · split at h
      · split at h
        · rename_i r hr
          have he := Except.ok.inj h; subst he
          simp only [skipToEnd_ivl]
          unfold scanTagDirective at hr
          dsimp only [] at hr
          simp only [bind,Except.bind] at hr
          repeat' split at hr
          all_goals try contradiction
          all_goals (simp only [Except.ok.injEq] at hr; subst hr)
          all_goals simp [emitAt_preserves_implicitValueLine,collectTagPrefixLoop_ivl,
            skipWhitespace_preserves_implicitValueLine,collectTagHandleDirectiveLoop_ivl,
            collectDirectiveNameLoop_ivl,advance_preserves_implicitValueLine]
        · contradiction
      · simp only [Except.ok.injEq] at h; subst h
        simp [skipToEnd_ivl,skipWhitespace_preserves_implicitValueLine,collectDirectiveNameLoop_ivl,advance_preserves_implicitValueLine]

lemma structural_ivl {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q)) :
    q.implicitValueLine = p.implicitValueLine := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · exact documentStart_ivl p
  · exact documentEnd_ivl he
  · exact directive_ivl hd


lemma block_grows {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators p c = .ok (some q)) :
    p.tokens.size < q.tokens.size := by
  rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
  · have := scanBlockEntry_adds_tokens _ _ he; omega
  · rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ he]
    change p.tokens.size < ((if !p.inFlow then pushMappingIndent p p.col else p).tokens.push _).size
    split
    · rcases (pushMap_toks p p.col).2 with he | he <;> rw [he] <;> simp <;> omega
    · simp
  · have := scanValue_adds_tokens _ _ he; omega

/-- A same-line scan path cannot lose an implicit-value stamp.  No
restriction to non-structural paths is now needed. -/
lemma same_line_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (h : scanNextToken s = .ok (some q)) (hline : q.line = s.line)
    (hstamp : s.implicitValueLine = some s.line) :
    q.implicitValueLine = some q.line := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path h
  obtain ⟨p',c',he,harms⟩ := step_arms h
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hp := preprocess_preserves_implicitValueLine _ _ _ hpre
  have had : (adOf p).implicitValueLine = s.implicitValueLine := by rw [adOf_ivl,hp]
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  rw [hline,←hstamp]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact (structural_ivl hstr).trans hp
  · exact (dispatchFlow_ivl hflow).trans had
  · by_cases hf : (adOf p).inFlow = true
    · exact (dispatchBlock_ivl_flow hblock hf).trans had
    · have hnf : (adOf p).inFlow = false := by simpa using hf
      have hsz := block_grows hblock
      rw [hadt] at hsz
      have hh := new_line hP hD (keysOK_of_prefix path) hsz hP.size_le
      have hple := lineBound_of_prefix (.step path h) p.tokens.size hsz p.line hh
      have hpl : p.line = s.line := by have := hP.line; omega
      have hc := (dispatchBlock_ok_sameLine_false hblock hnf).1
      rw [had,hstamp,hadline,hpl] at hc
      simp at hc
  · exact (dispatchContent_implicitValueLine hcontent).trans had

/-- Monotone scanner source lines and the same-line stamp theorem compose
over the complete successful tail, including nested flow and directives. -/
lemma stamp_tail_same_line {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (tail : Tail s q) (hline : q.line = s.line) (hstamp : s.implicitValueLine = some s.line) :
    q.implicitValueLine = some q.line := by
  have monotone (t : ScannerState) (ht : Tail s t) : s.line ≤ t.line ∧ ScanPrefix input t := by
    induction ht with
    | refl => exact ⟨Nat.le_refl _,path⟩
    | step _ h ih => exact ⟨Nat.le_trans ih.1 (step_line_le ih.2 h),.step ih.2 h⟩
  induction tail with
  | refl => exact hstamp
  | @step a b ht h ih =>
    have hm := monotone a ht
    have hle := step_line_le hm.2 h
    have ha : a.line = s.line := by omega
    exact same_line_step hm.2 h (by omega) (ih ha)

end L4YAML.Tests.Guards.ValueStampPersistence
