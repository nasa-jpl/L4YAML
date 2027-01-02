module
public import L4YAML.Proofs.GrammarEquivalence.ActualRearmedBodyMarker

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScalarWalkColFloor
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.CursorReplay
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ActualRearmedBodyMarker
namespace L4YAML.Tests.Guards.ActualBlockLineStart

lemma actual_scanKey_col_succ {s s' : ScannerState} (hpk : s.peek? = some '?')
    (hok : scanKey s = .ok s') : s'.col = s.col + 1 := by
  have step : ∀ (t : ScannerState), t.col = s.col → t.peek? = s.peek? →
      ((t.emit .key).advance).col = s.col + 1 := by
    intro t hc hp
    rw [advance_col_succ_of_peek (c := '?')
      (show (t.emit YamlToken.key).peek? = some '?' by
        rw [show (t.emit YamlToken.key).peek? = t.peek? from rfl, hp]; exact hpk)
      (by decide)]
    rw [show (t.emit YamlToken.key).col = t.col from rfl, hc]
  have hpush : ∀ (col : Int), (pushMappingIndent s col).col = s.col ∧
      (pushMappingIndent s col).peek? = s.peek? := by
    intro col; unfold pushMappingIndent; repeat (first | exact ⟨rfl, rfl⟩ | split)
  unfold scanKey at hok
  simp only [bind, Except.bind] at hok
  repeat' split at hok
  all_goals first
    | (simp only [Except.ok.injEq] at hok
       subst hok
       show (ScannerState.advance (ScannerState.emit _ _)).col = _
       first | exact step _ (hpush _).1 (hpush _).2 | exact step s rfl rfl)
    | simp_all

lemma step_to_col0_later {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hcol : q.col = 0) : s.line < q.line := by
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨b,hb⟩ := corr_of_prefix hqpath
  have hsa := at_of_corr (cursorInv_of_prefix path).1 ha (cursorInv_of_prefix path).2
  have hqa := at_of_corr (cursorInv_of_prefix hqpath).1 hb (cursorInv_of_prefix hqpath).2
  have hp := At.past hsa hqa (scanNextToken_progress s q hstep)
  change s.line < q.line ∨ s.line = q.line ∧ s.col < q.col at hp
  omega

lemma col0_step_marks {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hcol : q.col = 0) : MarkLineLe q s := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms hstep
  have hprep := preprocess_marks hpre
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have prev (h : MarkLineLe q (adOf p)) := h.trans (had.trans hprep)
  rcases harm with hs | hflow | hb | ⟨_,hc⟩
  · exact (structural_marks hs).trans hprep
  · exact prev (flow_marks hflow)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨he,h⟩ | ⟨rfl,h⟩ | ⟨he,h⟩
    · by_cases hf : (adOf p).inFlow = false
      · exact prev (blockEntry_marks hf h)
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        rw [he] at hb
        unfold scanNextToken_dispatchBlockIndicators at hb
        simp [hf',pure,Except.pure] at hb
    · have hpk := preprocess_peek_eq s p '?' hpre
      have hpk' : (adOf p).peek? = some '?' := by unfold adOf; split <;> exact hpk
      have hh := actual_scanKey_col_succ hpk' h
      omega
    · exact prev (value_marks h)
  · exact prev (content_marks hc)

lemma no_mark_current_line_at_zero {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (hcol : s.col = 0) : NoMarkAt s s.line := by
  cases path with
  | seed =>
    intro i e he
    unfold MarkLine at he
    have h : (scanSeed input).pendingKeys = #[none] := by
      unfold scanSeed
      split
      · change ((ScannerState.mk' input).emit .streamStart).advance.pendingKeys = #[none]
        rw [advance_preserves_pendingKeys]; rfl
      · rfl
    rw [h] at he
    have hn := he.2.2
    by_cases hi : i = 0
    · subst i; simp at hn
    · rw [Array.getElem?_eq_none (by simp; omega)] at hn; cases hn
  | @step p q path hstep =>
    exact (no_future_mark path (step_to_col0_later path hstep hcol)).transport
      (col0_step_marks path hstep hcol)


end L4YAML.Tests.Guards.ActualBlockLineStart
