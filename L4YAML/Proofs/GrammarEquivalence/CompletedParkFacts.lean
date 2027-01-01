module
public import L4YAML.Proofs.GrammarEquivalence.ReservationMarks

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.CompletedDanglingColon
namespace L4YAML.Tests.Guards.CompletedParkFacts

/-- A completed block node is a real last token at a positive column,
with both flags down, and has only the scanner's admitted line suffix. -/
def CompletedPark (s : ScannerState) : Prop :=
  s.inFlow = false ∧ 0 < s.col ∧ s.needIndentCheck = false ∧
  s.simpleKeyAllowed = false ∧ LastTokenReal s.tokens ∧
  (∃ t, lastRealTokenVal? s.tokens = some t ∧ t.completesFlowValue = true) ∧ RestNodeStop s

lemma content_keeps_pos_index_ska {s q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok q)
    (hn1 : c ≠ '|') (hn2 : c ≠ '>') :
    q.simpleKey.pos = s.simpleKey.pos ∧ q.simpleKey.tokenIndex = s.simpleKey.tokenIndex ∧
      q.simpleKey.possible = s.simpleKey.possible ∧ q.simpleKeyAllowed = false := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i a ha
        have he := Except.ok.inj h; subst he
        have hsk := scanAnchorOrAlias_preserves_simpleKey s true a ha
        exact ⟨by simp [hsk],by simp [hsk],by simp [hsk],by simpa using scanAnchorOrAlias_simpleKeyAllowed_false ha⟩
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · replace h := aliasArm_scan_ok h
          have hsk := scanAnchorOrAlias_preserves_simpleKey s false q h
          rw [hsk]
          exact ⟨rfl,rfl,rfl,scanAnchorOrAlias_simpleKeyAllowed_false h⟩
    · split at h
      · split at h
        · simp at h
        · have he := scanTag_preserves_simpleKey s q h
          rw [he]
          exact ⟨rfl,rfl,rfl,scanTag_simpleKeyAllowed_false h⟩
      · split at h
        · rename_i he
          have hb : c = '|' ∨ c = '>' := by simpa using he
          exact (hb.elim hn1 hn2).elim
        · split at h
          · split at h
            · cases h
            · rename_i a ha
              obtain rfl := Except.ok.inj h
              have hsk := scanDoubleQuoted_preserves_simpleKey s a ha
              have hska := scanDoubleQuoted_simpleKeyAllowed_false ha
              split <;> simp_all
          · split at h
            · split at h
              · cases h
              · rename_i a ha
                obtain rfl := Except.ok.inj h
                have hsk := scanSingleQuoted_preserves_simpleKey s a ha
                have hska := scanSingleQuoted_simpleKeyAllowed_false ha
                split <;> simp_all
            · split at h
              · have hsk := scanPlainScalar_preserves_simpleKey s q h
                rw [hsk]
                exact ⟨rfl,rfl,rfl,scanPlainScalar_simpleKeyAllowed_false h⟩
              · cases h

lemma armed_dangling_impossible {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hs : scan input = .ok raw)
    (hd : danglingNodePos? s ≠ none) (hflag : s.simpleKeyAllowed = true) : False := by
  obtain ⟨p,q,c,hpre,hstep,hdown⟩ := dangling_must_continue path hs hd
  have h := preprocess_simpleKeyAllowed_mono hflag hpre
  rw [h] at hdown; cases hdown

lemma body_completed_park {input : String} {s p q : ScannerState} {c : Char} {raw : Array PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q)
    (hf : p.inFlow = false) (hcol : 0 < p.col) (hnic : p.needIndentCheck = false)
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
    rcases dispatchContent_arm_or_col_any hadf hadpk (by rw [hadcol]; omega) h with hh | hh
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

/-- Closing the actual base flow collection produces the same completed
park shape and admitted line suffix as a scalar body. -/
lemma close_completed_park {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (h1 : 1 ≤ s.flowLevel) (hz : q.flowLevel = 0) :
    CompletedPark q := by
  have hqpath : ScanPrefix input q := .step path hstep
  have hc := close_step_col hstep h1 hz
  have hqf : q.inFlow = false := by unfold ScannerState.inFlow; rw [hz]; rfl
  have hcur := L4YAML.Proofs.CursorReplay.cursorInv_of_prefix hqpath
  obtain ⟨p,c,hpre,hk⟩ := step_kind hstep
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hfa : (adOf p).flowLevel = s.flowLevel := by rw [adOf_flowLevel,hfl]
  have hfields : q.needIndentCheck = false ∧ q.simpleKeyAllowed = false ∧
      validateFlowClose q = .ok () := by
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
    · have := scanDirective_preserves_flowLevel _ _ hd; omega
    · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
      · have := scanDocumentStart_preserves_flowLevel p; omega
      · have := scanDocumentEnd_preserves_flowLevel _ _ hm; omega
    · unfold scanNextToken_dispatchFlowIndicators at hf
      simp only [bind,Except.bind,pure,Except.pure] at hf
      split at hf
      · cases hf
      · repeat' split at hf
        all_goals first | cases hf | (simp only [Except.ok.injEq,Option.some.injEq] at hf; subst hf) | skip
        · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf p); omega
        · exact ⟨rfl,rfl,by assumption⟩
        · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf p); omega
        · exact ⟨rfl,rfl,by assumption⟩
        · rename_i hfe
          have := scanFlowEntry_preserves_flowLevel _ _ hfe; omega
    · have := dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
      unfold adOf at hfa; omega
    · have := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
      unfold adOf at hfa; omega
  have hrest := (restNodeTail_of_validateFlowClose hcur.1.1 hz hfields.2.2).mono (fun _ => NodeTail.toNodeStop)
  obtain ⟨t,ht,hclose⟩ := close_step_last hstep h1 hz
  have hs : 0 < q.tokens.size := by
    by_cases he : q.tokens.size = 0
    · rw [Array.eq_empty_of_size_eq_zero he] at ht; cases ht
    · omega
  have hget : q.tokens[q.tokens.size-1]? = some t := by rw [←Array.back?_eq_getElem?]; exact ht
  have hreal : t.val ≠ .placeholder := by intro he; rw [he] at hclose; cases hclose
  have hr : LastTokenReal q.tokens := by
    refine ⟨hs,?_⟩
    rw [getElem!_pos q.tokens (q.tokens.size-1) (by omega)]
    rw [Array.getElem?_eq_getElem (by omega : q.tokens.size-1 < q.tokens.size)] at hget
    rw [Option.some.inj hget]; exact hreal
  have hlast := lastRealTokenVal_of_last_nonph q.tokens (q.tokens.size-1) t (by omega) hget hreal
  have hcomplete : t.val.completesFlowValue = true := by
    cases h : t.val <;> simp_all [YamlToken.isFlowClose,YamlToken.completesFlowValue]
  exact ⟨hqf,by omega,hfields.1,hfields.2.1,hr,⟨t.val,hlast,hcomplete⟩,hrest⟩

end L4YAML.Tests.Guards.CompletedParkFacts
