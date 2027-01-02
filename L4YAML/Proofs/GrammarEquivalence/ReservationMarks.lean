module
public import L4YAML.Proofs.GrammarEquivalence.DanglingFlowRelay

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.LineBoundClosure
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.PropertyReservation
namespace L4YAML.Tests.Guards.ReservationMarks

def NoMarkAt (s : ScannerState) (l : Nat) : Prop := ∀ i e, ¬ MarkLine s i e l

lemma NoMarkAt.transport {s q : ScannerState} {l : Nat}
    (h : NoMarkAt s l) (hm : MarkLineLe q s) : NoMarkAt q l :=
  fun i e hq => h i e (hm i e l hq)

lemma mark_le_line {input : String} {s : ScannerState} (path : ScanPrefix input s)
    {i : Nat} {e : IndentEntry} {l : Nat} (hm : MarkLine s i e l) : l ≤ s.line := by
  induction path with
  | seed =>
    unfold MarkLine at hm
    have he : (scanSeed input).pendingKeys = #[none] := by
      unfold scanSeed
      split
      · change ((ScannerState.mk' input).emit .streamStart).advance.pendingKeys = #[none]
        rw [advance_preserves_pendingKeys]; rfl
      · rfl
    rw [he] at hm
    have hn := hm.2.2
    by_cases hi : i = 0
    · subst i; simp at hn
    · rw [Array.getElem?_eq_none (by simp; omega)] at hn; cases hn
  | step path step ih =>
    rcases mark_step_origin path step hm with h | h
    · exact Nat.le_trans (ih h) (step_line_le path step)
    · exact h.2

lemma no_future_mark {input : String} {s : ScannerState} (path : ScanPrefix input s)
    {l : Nat} (hl : s.line < l) : NoMarkAt s l := by
  intro i e hm
  have := mark_le_line path hm
  omega

/-- No block-key dispatch means no new pending explicit mark. Flow keys
only affect the flow context; they cannot invent a block mark. -/
lemma step_no_block_key_marks {input : String} {s q : ScannerState} {c : Char} {p : ScannerState}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hn : p.inFlow = false → c ≠ '?') : MarkLineLe q s := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hprep := preprocess_marks hpre
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hfEq : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have prev (h : MarkLineLe q (adOf p)) := h.trans (had.trans hprep)
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact (structural_marks hstr).trans hprep
  · exact prev (flow_marks hflow)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨hc,he⟩ | ⟨hc,he⟩ | ⟨hc,he⟩
    · by_cases hf : (adOf p).inFlow = false
      · exact prev (blockEntry_marks hf he)
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        rw [hc] at hblock
        unfold scanNextToken_dispatchBlockIndicators at hblock
        simp [hf',pure,Except.pure] at hblock
    · by_cases hf : (adOf p).inFlow = false
      · exact (hn (hfEq.symm.trans hf) hc).elim
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        exact prev (.of_eq (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow hf' he)
          (scanKey_pendingKeys_of_inFlow hf' he))
    · exact prev (value_marks he)
  · exact prev (content_marks hcontent)

lemma step_marks_without_block_key {input : String} {s q : ScannerState} {c : Char} {p : ScannerState}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hn : p.inFlow = false → ∀ r, scanKey (adOf p) = .ok r → False) : MarkLineLe q s := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hprep := preprocess_marks hpre
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hfEq : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have prev (h : MarkLineLe q (adOf p)) := h.trans (had.trans hprep)
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact (structural_marks hstr).trans hprep
  · exact prev (flow_marks hflow)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨hc,he⟩ | ⟨hc,he⟩ | ⟨hc,he⟩
    · by_cases hf : (adOf p).inFlow = false
      · exact prev (blockEntry_marks hf he)
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        rw [hc] at hblock
        unfold scanNextToken_dispatchBlockIndicators at hblock
        simp [hf',pure,Except.pure] at hblock
    · by_cases hf : (adOf p).inFlow = false
      · exact (hn (hfEq.symm.trans hf) q he).elim
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        exact prev (.of_eq (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow hf' he)
          (scanKey_pendingKeys_of_inFlow hf' he))
    · exact prev (value_marks he)
  · exact prev (content_marks hcontent)


/-- With a filled reservation and no explicit mark at its source line,
the colon cannot discard it, even after a multiline flow/scalar body. -/
lemma no_mark_clear_keeps {s : ScannerState} (hp : s.simpleKey.possible = true)
    (ho : s.simpleKey.pos.offset < s.offset)
    (hn : s.explicitKeyLine ≠ some s.simpleKey.pos.line) :
    (scanValueClearKey s).simpleKey.possible = true := by
  unfold scanValueClearKey
  split
  · rename_i l he
    have hne : (s.simpleKey.pos.offset == s.offset) = false := by simp; omega
    have hn' : (s.simpleKey.pos.line == l) = false := by
      simp; intro he'; exact hn (by rw [he,he'])
    simp [hp,hne,hn']
  · exact hp

end L4YAML.Tests.Guards.ReservationMarks
