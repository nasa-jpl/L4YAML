module
public import L4YAML.Proofs.GrammarEquivalence.ActualBlockTopLanding

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedGapRefutation
open L4YAML.Tests.Guards.CompletedDanglingColon
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.ActualBlockTopLanding
namespace L4YAML.Tests.Guards.ActualRearmedBodyMarker

lemma body_completed_park_all_columns {input : String} {s p q : ScannerState} {c : Char} {raw : Array PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q)
    (hf : p.inFlow = false) (hnotdoc : (adOf p).col = 0 → atDocumentBoundary (adOf p) = false) (hnic : p.needIndentCheck = false)
    (hna : c ≠ '&') (hnt : c ≠ '!')
    (hs : scan input = .ok raw) (hd : danglingNodePos? q ≠ none) :
    CompletedPark q ∧ q.simpleKey.pos = p.simpleKey.pos ∧
      q.simpleKey.tokenIndex = p.simpleKey.tokenIndex ∧ q.simpleKey.possible = p.simpleKey.possible := by
  have hqpath : ScanPrefix input q := .step path hstep
  have hpk := preprocess_peek_eq s p c hpre
  have hadpk : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpk
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hadcol : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadnic : (adOf p).needIndentCheck = false := by unfold adOf; split <;> exact hnic
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hqf : q.inFlow = false := by
    unfold ScannerState.inFlow at hadf ⊢
    rwa [dispatchContent_preserves_flowLevel _ _ _ h]
  have hnbs : ¬ (c = '|' ∨ c = '>') := by
    intro hb
    exact armed_dangling_impossible hqpath hs hd (dispatchContent_blockScalar_ska hb h)
  obtain ⟨hpos,hidx,hposs,hska⟩ := content_keeps_pos_index_ska h
    (fun e => hnbs (.inl e)) (fun e => hnbs (.inr e))
  rw [hadsk] at hpos hidx hposs
  have hqn := dispatchContent_needIndentCheck_false h hna hnt (fun e => hnbs (.inl e)) (fun e => hnbs (.inr e)) hadnic
  have hqcol : 0 < q.col := by
    rcases dispatchContent_arm_or_col_any hadf hadpk hnotdoc h with hh | hh
    · rw [hska] at hh; cases hh.1
    · exact hh
  have hcur := L4YAML.Proofs.CursorReplay.cursorInv_of_prefix hqpath
  have hrest := dispatchContent_restNodeStop hadf hna hnt hcur.1.1 h
  have rest := hrest.resolve_left (by omega)
  obtain ⟨t,ht,htok⟩ := dispatchContent_tokens_push h hna hnt
  have hreal : t ≠ .placeholder := by
    intro he; rw [he] at ht; cases ht
  have hcomplete : t.completesFlowValue = true := by
    cases t <;> simp_all [YamlToken.isNodeBody,YamlToken.completesFlowValue]
  have hlast : lastRealTokenVal? q.tokens = some t := by
    apply lastRealTokenVal_of_last_nonph q.tokens (adOf p).tokens.size ⟨(adOf p).currentPos,t,(adOf p).currentPos⟩
    · simp [htok]
    · simp [htok]
    · exact hreal
  have hrr : LastTokenReal q.tokens := by rw [htok]; exact lastTokenReal_push hreal
  exact ⟨⟨hqf,hqcol,hqn,hska,hrr,⟨t,hlast,hcomplete⟩,rest⟩,hpos,hidx,hposs⟩





end L4YAML.Tests.Guards.ActualRearmedBodyMarker
