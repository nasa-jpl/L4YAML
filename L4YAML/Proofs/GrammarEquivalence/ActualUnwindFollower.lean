module
public import L4YAML.Proofs.GrammarEquivalence.ActualUnwindLanding

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.ActualFlowSibling
open L4YAML.Tests.Guards.ActualBlockLineStart
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.ActualUnwindLanding
open L4YAML.Tests.Guards.ActualSiblingPair
open L4YAML.Tests.Guards.ActualRearmedBodyMarker
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.ActualPropertySibling
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.FlowGapRefutation
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ActualAtomFollower
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.ActualIndicatorSibling
open L4YAML.Tests.Guards.ResolvedSiblingPair
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.DispatchRootEnd
open L4YAML.Tests.Guards.TokenLines
namespace L4YAML.Tests.Guards.ActualUnwindFollower

lemma open_at_landing {p : ScannerState} (hs : 1 < p.indents.size) (hc : (p.col : Int) = p.currentIndent) :
    (p.indents.any fun e => e.column == (p.col : Int)) = true := by
  rw [Array.any_eq_true]
  refine ⟨p.indents.size-1,by omega,?_⟩
  unfold ScannerState.currentIndent at hc
  rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega)] at hc
  simpa using hc.symm

lemma pair_at_cut {raw : Array PT} {i : Nat} {t : PT}
    (h : raw[i]?.any (·.val = .placeholder) = true ∧ raw[i+1]? = some t)
    (ht : t.val = .key) : atCut raw i = some .key := by
  have hk : raw[i+1]?.any (·.val = .key) = true := by simp [h.2,ht]
  have he := filter_kept_at hk (by decide)
  rw [filter_skip_placeholder h.1] at he
  exact he

lemma unwind_body_pair {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) {n : Nat} (hP : Pre s p n) (hn : 0 < n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c)
    (hAmp : c ≠ '&') (hTag : c ≠ '!')
    :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  obtain ⟨hnf,ha,hcol,hsize,hposs,hidx⟩ := unwind_landing path hpre hP hn hstep hG.1
  obtain ⟨E,hT,hE,_,_,hpos⟩ := fresh_block_slots hpre hnf ha
  have hN := unwind_nonOffer path hpre hP hn hstep hG.1
  obtain ⟨i,hi,hnp,hno⟩ := hN
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadi : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadc : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadf : (adOf p).flowLevel = p.flowLevel := adOf_flowLevel p
  have hqnf : q.inFlow = false := by
    unfold ScannerState.inFlow at hnf ⊢
    rwa [dispatchContent_preserves_flowLevel _ _ _ hC.2.2,hadf]
  have hon := open_at_landing hsize hcol
  have hd := danglingPark_of_dispatch_body hC.2.2 hAmp hTag hqnf
    (by rw [hadt]; exact ⟨i,hi,hnp⟩) (by rwa [hadi,hadc])
  have hdn : danglingNodePos? q ≠ none := by rw [hd]; simp
  have hmark0 := unwind_landing_no_mark path hpre hP hn hstep hG.1 (content_not_offline hC.2.2)
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hmark := hmark0.transport ((content_marks hC.2.2).trans had)
  have hnic := preprocess_nic_false_of_noflow _ _ _ hpre hnf
  obtain ⟨hpark,hkp,hki,hkposs⟩ :=
    body_completed_park_all_columns path hstep hpre hC.2.2 hnf hC.2.1 hnic hAmp hTag hraw hdn
  have hqpath := ScanPrefix.step path hstep
  have hadp : (adOf p).peek? = some c := by
    have he := preprocess_peek_eq s p c hpre
    unfold adOf; split <;> exact he
  have hnotdoc : ((adOf p).col == 0 && atDocumentBoundary (adOf p)) = false := by
    by_cases h : (adOf p).col = 0
    · simp [h,hC.2.1 h]
    · simp [h]
  have hOff := dispatchContent_offset_gt (adOf p) q c
    (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt hadp) hadp hnotdoc hC.2.2
  have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  rw [hado] at hOff
  have hqo : q.simpleKey.pos.offset < q.offset := by rw [hkp,hpos]; exact hOff
  have hqmark : NoMarkAt q q.simpleKey.pos.line := by rw [hkp,hpos]; exact hmark
  have hbound : q.simpleKey.tokenIndex+1 < q.tokens.size := by
    obtain ⟨t,ht,htok⟩ := dispatchContent_tokens_push hC.2.2 hAmp hTag
    have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
    have hsz := congrArg List.length hT
    simp at hsz
    rw [hki,htok,hadt,Array.size_push]; omega
  have hlevel : (q.simpleKey.pos.col : Int) ≤ q.currentIndent := by
    have hI := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hC.2.2
    have hA : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
    have hcur : q.currentIndent = p.currentIndent := by
      unfold ScannerState.currentIndent; rw [hI,hA]
    rw [hkp,hpos,hcur]
    change (p.col : Int) ≤ p.currentIndent
    rw [hcol]
    omega
  have hh := completed_gap_is_pair hqpath hraw hpark hdn (hkposs.trans hposs) hqo hqmark hbound hlevel
  rwa [hki,hkp] at hh


lemma unwind_property_pair {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) {n : Nat} (hP : Pre s p n) (hn : 0 < n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c)
    (hc : c = '&' ∨ c = '!') :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  obtain ⟨hnf,ha,hcol,hsize,hposs,hidx⟩ := unwind_landing path hpre hP hn hstep hG.1
  obtain ⟨E,hT,hE,hk,hidx',hpos⟩ := fresh_block_slots hpre hnf ha
  have hkcol : p.simpleKey.pos.col = p.col := by rw [hpos]; rfl
  have hon := open_at_landing hsize hcol
  obtain ⟨i,hi,hv,_⟩ := unwind_nonOffer path hpre hP hn hstep hG.1
  have hnp : ∀ j, prevRealIdx? p.tokens p.tokens.size = some j →
      p.tokens[j]!.val.isNodeProperty = false := by
    intro j hj
    have he : i = j := Option.some.inj (hi.symm.trans hj)
    subst j; exact hv
  have hd := dispatch_first_property_guard hC.2.2 hc hnf hnp hon
  have hpark := property_park_actual path hstep hpre hnf hc hC.2.2
  have hsk : q.simpleKey = p.simpleKey := by
    have had : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    rcases hc with rfl | rfl
    · exact (dispatchContent_anchor_simpleKey hC.2.2).1.trans had
    · exact (dispatchContent_tag_simpleKey hC.2.2).1.trans had
  have hci : q.currentIndent = p.currentIndent := by
    have had : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
    unfold ScannerState.currentIndent
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hC.2.2,had]
  have hlev : (q.simpleKey.pos.col : Int) ≤ q.currentIndent := by
    rw [hsk,hkcol,hci,hcol]; omega
  have hqposs : q.simpleKey.possible = true := by rwa [hsk]
  have hqbound := ((fn_inv_of_prefix (.step path hstep)).2.2.1 hqposs).2.1
  have hoff : q.simpleKey.pos.offset < q.offset := by
    rw [hsk,hpos]
    change p.offset < q.offset
    exact property_offset hpre hc hC.2.2
  have hmark : NoMarkAt q q.simpleKey.pos.line := by
    rw [hsk,hpos]
    change NoMarkAt q p.line
    have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
    exact (unwind_landing_no_mark path hpre hP hn hstep hG.1 (content_not_offline hC.2.2)).transport
      ((content_marks hC.2.2).trans had)
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  have hh := property_park_resolves_pair hqpath hpark hd hqposs hoff hmark hqbound hlev hraw fuel hscan
  rwa [hsk] at hh

lemma unwind_flow_pair {input : String} {raw : Array PT} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw) {n : Nat} (hP : Pre s p n) (hn : 0 < n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hS : scanNextToken_dispatchStructural p c = .ok none)
    (h : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q))
    (hc : c = '[' ∨ c = '{') :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  obtain ⟨hnf,ha,hcol,hsize,hposs,hidx⟩ := unwind_landing path hpre hP hn hstep hS
  have hf : s.flowLevel = 0 := by
    unfold ScannerState.inFlow at hnf
    rw [preprocess_preserves_flowLevel _ _ _ hpre] at hnf
    simpa using hnf
  obtain ⟨h1,hkeyq⟩ := flow_open_key path hstep hpre hnf hc h
  obtain ⟨E,hT,hE,hk,hidx',hpos⟩ := fresh_block_slots hpre hnf ha
  have hkcol : p.simpleKey.pos.col = p.col := by rw [hpos]; rfl
  obtain ⟨i,hi,hnp,hno⟩ := unwind_nonOffer path hpre hP hn hstep hS
  have hst : propsRunStart p.tokens p.tokens.size = p.tokens.size := by simp [propsRunStart,hi,hnp]
  have hon : (p.indents.any fun e => e.column == (p.col : Int)) = true := by
    rw [Array.any_eq_true]
    refine ⟨p.indents.size-1,by omega,?_⟩
    unfold ScannerState.currentIndent at hcol
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega)] at hcol
    simpa using hcol.symm
  have hopen := (open_step_parts hstep hf h1 hpre).2
  have hh := slotHeld_of_open hstep hf h1 hpre ⟨by rwa [hopen],.inl hst⟩
  have hmark : NoMarkAt q p.simpleKey.pos.line := by
    rw [hpos]
    change NoMarkAt q p.line
    have ht := flow_marks h
    have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
    have hoff : ¬ OffLine c := by rcases hc with rfl | rfl <;> unfold OffLine <;> decide
    exact (unwind_landing_no_mark path hpre hP hn hstep hS hoff).transport (ht.trans had)
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  obtain ⟨r,htail,hrpath,hrpark,hrdang,hrkey,hrind,hrmark,_,_,_⟩ :=
    slot_completed_park_indents hqpath h1 hh ⟨i,hi,hnp,hno⟩ hkeyq hmark fuel hscan
  have hrposs : r.simpleKey.possible = true := by rwa [hrkey]
  have hbound := ((fn_inv_of_prefix hrpath).2.2.1 hrposs).2.1
  have hlev : (r.simpleKey.pos.col : Int) ≤ r.currentIndent := by
    have he : r.currentIndent = p.currentIndent := by unfold ScannerState.currentIndent; rw [hrind]
    rw [hrkey,hkcol,he,hcol]; omega
  have hoff : r.simpleKey.pos.offset < r.offset := by
    rw [hrkey,hpos]
    change p.offset < r.offset
    have hadO : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
    have hadE : (adOf p).inputEnd = p.inputEnd := by unfold adOf; split <;> rfl
    have hOp := dispatchFlowIndicators_offset_gt _ _ _ (by rw [hadO,hadE]; exact preprocess_hasMore _ _ _ hpre) h
    rw [hadO] at hOp
    have := tail_offset_le htail
    omega
  have he := completed_gap_is_pair hrpath hraw hrpark hrdang hrposs hoff (by rwa [hrkey]) hbound hlev
  rwa [hrkey] at he


lemma fresh_marker_at_cut {s p q : ScannerState} {raw : Array PT} {c : Char} {t : PT}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (ha : p.simpleKeyAllowed = true)
    (ht : q.tokens = p.tokens.push t)
    (hkeep : ∀ j, j < q.tokens.size → raw[j]? = q.tokens[j]?)
    (hreal : t.val ≠ .placeholder) : atCut raw p.simpleKey.tokenIndex = some t.val := by
  obtain ⟨E,hT,_,_,hi,_⟩ := fresh_block_slots hpre hf ha
  have hs := congrArg List.length hT
  simp at hs
  have hsize : p.tokens.size = p.simpleKey.tokenIndex+2 := by omega
  let u : PT := ⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩
  have hshape : q.tokens.toList = (s.tokens.toList ++ E) ++ [u,u,t] := by
    rw [ht,Array.toList_push,hT]; simp [u,List.append_assoc]
  have h0' := prefix_head (pre := s.tokens.toList ++ E) (t := u) (by simpa using hshape) hkeep
  have h1' := prefix_head (pre := s.tokens.toList ++ E ++ [u]) (t := u) (by simpa [List.append_assoc] using hshape) hkeep
  have h2' := prefix_head (pre := s.tokens.toList ++ E ++ [u,u]) (t := t) (by simpa [List.append_assoc] using hshape) hkeep
  have h0 : raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true := by
    rw [hi]
    have he : raw[s.tokens.size+E.length]? = some u := by simpa using h0'
    simp [he,u]
  have h1 : raw[p.simpleKey.tokenIndex+1]?.any (·.val = .placeholder) = true := by
    rw [hi]
    have he : raw[s.tokens.size+E.length+1]? = some u := by simpa [Nat.add_assoc] using h1'
    simp [he,u]
  have h2 : raw[p.simpleKey.tokenIndex+2]?.any (·.val = t.val) = true := by
    rw [hi]
    have he : raw[s.tokens.size+E.length+2]? = some t := by simpa [Nat.add_assoc] using h2'
    simp [he]
  have he := filter_kept_at h2 hreal
  rw [show p.simpleKey.tokenIndex+2=p.simpleKey.tokenIndex+1+1 by omega,
      filter_skip_placeholder h1,filter_skip_placeholder h0] at he
  exact he

/-- Indicators after an actual block unwind produce a real entry
marker, even if a previous empty node had no atom token. -/
lemma unwind_dash_question {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} {n : Nat} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n)
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hI : IndicatorStep p q c) (hc : c = '-' ∨ c = '?') :
    atCut raw (s.tokens.size+n) = some (if c = '-' then .blockEntry else .key) := by
  obtain ⟨hnf,ha,hcol,_,_,hidx⟩ := unwind_landing path hpre hP hn hstep hG.1
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  have hh : q.tokens = p.tokens.push ⟨p.currentPos,(if c = '-' then .blockEntry else .key),p.currentPos⟩ ∧
      q.inFlow = false ∧ q.simpleKeyAllowed = true := by
    rcases hc with rfl | rfl
    · have hd := dispatchBlock_dash_scanBlockEntry hI.2
      refine ⟨same_level_dash hd hnf hcol,?_,L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd⟩
      unfold ScannerState.inFlow at hadf ⊢
      rwa [scanBlockEntry_preserves_flowLevel _ _ hd]
    · have hq := dispatchBlock_question_scanKey hI.2
      refine ⟨same_level_question hq hnf hcol,?_,L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hq⟩
      unfold ScannerState.inFlow at hadf ⊢
      rwa [scanKey_preserves_flowLevel _ _ hq]
  have hkeep := (rearmed_final_prefix hqpath hh.2.1 hh.2.2 hscan).2
  have he := fresh_marker_at_cut hpre hnf ha hh.1 hkeep (by split <;> simp)
  rwa [hidx] at he

lemma unwind_colon {input : String} {raw : Array PT}
    {s p q : ScannerState} {n : Nat} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,':')))
    (hP : Pre s p n) (hn : 0 < n)
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p ':')
    (hI : IndicatorStep p q ':') :
    atCut raw (s.tokens.size+n) = some .key ∨ atCut raw (s.tokens.size+n) = some .value := by
  obtain ⟨hnf,ha,hcol,_,hposs,hidx⟩ := unwind_landing path hpre hP hn hstep hG.1
  obtain ⟨E,hT,hE,_,_,hpos⟩ := fresh_block_slots hpre hnf ha
  have hkcol : p.simpleKey.pos.col = p.col := by rw [hpos]; rfl
  have hval := dispatchBlock_colon_scanValue hI.2
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  have hfreeze := value_receipt_frozen path hpre hnf hval
  obtain ⟨hsize,hkeep⟩ := frozen_scanLoop fuel q raw hqpath hfreeze hscan
  by_cases hk : (scanValueClearKey (adOf p)).simpleKey.possible = true
  · have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    have hadci : (adOf p).currentIndent = p.currentIndent := by unfold adOf; split <;> rfl
    have hlevel : ((adOf p).simpleKey.pos.col : Int) ≤ (adOf p).currentIndent := by
      rw [hadsk,hadci,hkcol,hcol]; omega
    have hpp : SimpleKeyPlaceholderInv (adOf p) := by
      have hp := (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre (fn_inv_of_prefix path).2.2).1
      unfold adOf; split <;> exact hp
    have hposs' : (adOf p).simpleKey.possible = true := by rwa [hadsk]
    obtain ⟨hi,hb,hph,_⟩ := hpp hposs'
    have hph' : (adOf p).tokens[(adOf p).simpleKey.tokenIndex]?.any (·.val = .placeholder) = true := by
      rw [Array.getElem?_eq_getElem hi]; simp [hph hi]
    have hF := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre (repInv_of_prefix path).2
    have hstack : (adOf p).simpleKeyStack = #[] := by
      have hs := L4YAML.Proofs.BlockBalance.stack_empty hF hnf
      unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero hs
    have hh := final_same_level_pair hqpath hscan hval hadf hstack hk hlevel hb hph'
    rw [hadsk] at hh
    exact .inl (hidx ▸ pair_at_cut hh rfl)
  · have hk' : (scanValueClearKey (adOf p)).simpleKey.possible = false := by simpa using hk
    have ht := same_level_cleared_value hval hnf hcol hk'
    have he := fresh_marker_at_cut hpre hnf ha ht hkeep (by simp)
    exact .inr (hidx ▸ he)

lemma fresh_unwind_index {input : String} {s p : ScannerState} {c : Char} {n : Nat}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hf : p.inFlow = false) (ha : p.simpleKeyAllowed = true) :
    p.simpleKey.tokenIndex = s.tokens.size+n := by
  obtain ⟨E,hT,hE,hposs,hidx,_⟩ := fresh_block_slots hpre hf ha
  have hs := congrArg List.length hT; simp at hs
  rcases hP.key with ⟨hsize,hsk⟩ | hfr
  · have hOld : s.simpleKey.possible = true := by rwa [hsk] at hposs
    have hi := ((fn_inv_of_prefix path).2.2.1 hOld).2.1
    rw [hsk] at hidx
    omega
  · exact hfr.idx

lemma unwind_marker {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} {n : Nat} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n)
    (hstep : scanNextToken s = .ok (some q))
    (hm : L4YAML.Proofs.Serialization.TraceOf.StreamBridge.MarkerStep p q) :
    AtomDelimiter (atCut raw (s.tokens.size+n)) := by
  obtain ⟨hf,ha⟩ := unwind_prepare_armed path hpre (actual_prep_pop path hpre hP hn)
  obtain ⟨E,hT,hE,_,hidx,_⟩ := fresh_block_slots hpre hf ha
  have hN := fresh_unwind_index path hpre hP hf ha
  have hlen : E.length = n := by omega
  let a := (s.tokens.toList ++ E).toArray
  have hsize : a.size = s.tokens.size+n := by simp [a,hlen]
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  obtain ⟨F,t,hQt,hF,hval,hdisp⟩ :
      ∃ F t, q.tokens.toList = p.tokens.toList ++ F ++ [t] ∧
        (∀ e ∈ F, e.val = .blockEnd) ∧ (t.val = .documentStart ∨ t.val = .documentEnd) ∧
        (q = scanDocumentStart p ∨ scanDocumentEnd p = .ok q) := by
    rcases hm with ⟨_,rfl⟩ | ⟨_,h⟩
    · obtain ⟨F,t,ht,hE,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
      exact ⟨F,t,ht,hE,.inl hv,.inl rfl⟩
    · obtain ⟨F,t,ht,hE,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p q h
      exact ⟨F,t,ht,hE,.inr hv,.inr h⟩
  have hlast : q.tokens.back? = some t := by
    rw [show q.tokens.back? = q.tokens.toList.getLast? by simp [Array.back?,List.getLast?_eq_getElem?],hQt]; simp
  have hfr := L4YAML.Tests.Guards.DispatchRootEnd.frozen_document_marker hqpath hlast hval hdisp
  obtain ⟨_,hkeep⟩ := frozen_scanLoop fuel q raw hqpath hfr hscan
  rw [hT] at hQt
  have ht : AtomDelimiter (some t.val) := by
    rcases hval with he | he
    · exact .inr (.inr (.inr (.inr (.inl (by rw [he])))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (by rw [he]))))))
  have hQt' : q.tokens.toList = a.toList ++ [] ++
      [⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩,⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩] ++ F ++ [t] := by
    simpa [a,List.append_assoc] using hQt
  have hh := marker_follower hQt' hkeep (by simp) hF rfl rfl ht
  rwa [hsize] at hh

/-- The last blockEnd of an actual scanner unwind, at any nesting,
is followed by one of the same parser-facing delimiter tokens as an atom.
All dispatch arms are exhausted without a grammar premise. -/
lemma last_unwind_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} {n : Nat} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n)
    (hstep : scanNextToken s = .ok (some q)) :
    AtomDelimiter (atCut raw (s.tokens.size+n)) := by
  obtain ⟨p',c',hpre',hkind⟩ := step_kind hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hpop := actual_prep_pop path hpre hP hn
  obtain ⟨hf,ha⟩ := unwind_prepare_armed path hpre hpop
  have hidx := fresh_unwind_index path hpre hP hf ha
  rcases hkind with ⟨rfl,_,_,hd⟩ | hm | ⟨_,hflow⟩ | ⟨hG,hI⟩ | ⟨hG,_,hC⟩
  · have hAd := L4YAML.Proofs.ScannerAllowDirectives.skipToContent_preserves_allowDirectives
    have had : s.allowDirectives = true := by
      have hp := scanDirective_allowDirectives hd
      rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hpre] at hp
      exact hp
    have hq := (dirInv_of_prefix path).2.quiet had
    rcases hq with h | h
    · have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hpre (base_of_prefix path)
      have := hbase.size_pos; omega
    · have hs : 1 < s.indents.size := by
        have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hpre (base_of_prefix path)
        have := hbase.size_pos; omega
      have hc := (L4YAML.Tests.Guards.RootBlockExit.balance_of_prefix path).cols
          (s.indents.size-1) (by omega) (by omega)
      simp only [ScannerState.currentIndent,Array.back?,Array.getElem?_eq_getElem (by omega : s.indents.size-1 < s.indents.size)] at h
      omega
  · exact unwind_marker path hraw hpre hP hn hstep hm
  · have hp0 : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
    have hadf : (adOf p).flowLevel = 0 := by unfold adOf; split <;> exact hp0
    have hc := flow_dispatch_bracket hflow hadf
    have hs := structural_none_at_bracket hf (preprocess_peek_eq s p c hpre) hc
    have hh := unwind_flow_pair path hraw hP hn hpre hstep hs hflow hc
    exact .inr (.inl (hidx ▸ pair_at_cut hh rfl))
  · rcases dispatchBlockIndicators_indicator_of_some hI.2 with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inl (unwind_dash_question path hraw hpre hP hn hstep hG hI (.inl rfl)))))
    · exact .inr (.inl (unwind_dash_question path hraw hpre hP hn hstep hG hI (.inr rfl)))
    · rcases unwind_colon path hraw hpre hP hn hstep hG hI with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  · by_cases hc : c = '&' ∨ c = '!'
    · have hh := unwind_property_pair path hraw hP hn hpre hstep hG hC hc
      exact .inr (.inl (hidx ▸ pair_at_cut hh rfl))
    · have hh := unwind_body_pair path hraw hP hn hpre hstep hG hC (fun h => hc (.inl h)) (fun h => hc (.inr h))
      exact .inr (.inl (hidx ▸ pair_at_cut hh rfl))

lemma kept_delimiter {a raw : Array PT} (h : ExactSlots a raw) {j : Nat}
    (hj : j < a.size) (hv : AtomDelimiter (some a[j].val)) : AtomDelimiter (atCut raw j) := by
  have hn : a[j].val ≠ .placeholder := by
    intro he; rw [he] at hv
    rcases hv with h | h | h | h | h | h | h <;> cases h
  have hsize := h.1
  have hjr : j < raw.size := by omega
  have he : raw[j] = a[j] := by
    rcases h.2 j hj with he | ⟨hp,_⟩
    · exact he
    · exact (hn hp).elim
  have hk : raw[j]?.any (·.val = a[j].val) = true := by
    rw [Array.getElem?_eq_getElem hjr,he]; simp
  unfold atCut
  rw [filter_kept_at hk hn]
  exact hv

lemma prepared_blockEnd_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} {n j : Nat}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hP : Pre s p n)
    (hlo : s.tokens.size ≤ j) (hj : j < p.tokens.size) (hv : p.tokens[j].val = .blockEnd) :
    AtomDelimiter (atCut raw (j+1)) := by
  have hh : j < s.tokens.size+n := by
    by_cases hlt : j < s.tokens.size+n
    · exact hlt
    · rcases hP.key with ⟨hs,_⟩ | hfr
      · omega
      · have he := hfr.slots j (by have := hfr.size; omega)
        rw [Array.getElem?_eq_getElem hj] at he
        rw [Option.some.inj he] at hv
        cases hv
  by_cases hlt : j+1 < s.tokens.size+n
  · have hi : j+1 < p.tokens.size := by
      rcases hP.key with ⟨hs,_⟩ | hfr
      · omega
      · have := hfr.size; omega
    obtain ⟨t,ht,htv,_⟩ := hP.ends (j+1) (by omega) hlt
    rw [Array.getElem?_eq_getElem hi] at ht
    have h := prepared_final_slots path hraw hpre hstep
    exact kept_delimiter h hi (.inl (by rw [Option.some.inj ht,htv]))
  · have he : j+1 = s.tokens.size+n := by omega
    rw [he]
    exact last_unwind_follower path hraw hpre hP (by omega) hstep

lemma dispatch_blockEnd_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} {j : Nat}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) (hv : q.tokens[j].val = .blockEnd)
    (hex : ExactSlots q.tokens raw) : AtomDelimiter (atCut raw (j+1)) := by
  obtain ⟨E,t,hT,hE,hM,hdisp⟩ := dispatch_blockEnd_marker hpre hstep hlo hj hv
  have hs := congrArg List.length hT
  simp at hs
  have hget : q.tokens[q.tokens.size-1]? = some t := by
    rw [←Array.getElem?_toList,hT,List.getElem?_append_right (by simp;omega)]
    simp [show q.tokens.size-1-(p.tokens.size+E.length) = 0 by omega]
  have hjlt : j < p.tokens.size+E.length := by
    by_cases hh : j < p.tokens.size+E.length
    · exact hh
    · have hjlast : j = q.tokens.size-1 := by omega
      have he : q.tokens[j]? = some t := by rw [hjlast]; exact hget
      rw [Array.getElem?_eq_getElem hj] at he
      rw [Option.some.inj he] at hv
      rcases hM with h | h <;> rw [h] at hv <;> cases hv
  have hi : j+1 < q.tokens.size := by omega
  by_cases hlt : j+1 < p.tokens.size+E.length
  · have hk : j+1-p.tokens.size < E.length := by omega
    have he : q.tokens[j+1]? = E[j+1-p.tokens.size]? := by
      rw [←Array.getElem?_toList,hT,List.getElem?_append_left (by simp;omega),
        List.getElem?_append_right (by simp;omega)]
      rfl
    rw [Array.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk] at he
    exact kept_delimiter hex hi (.inl (by rw [Option.some.inj he,hE _ (List.getElem_mem hk)]))
  · have he : j+1 = q.tokens.size-1 := by omega
    have hh : q.tokens[j+1]? = some t := by rw [he]; exact hget
    rw [Array.getElem?_eq_getElem hi] at hh
    apply kept_delimiter hex hi
    rw [Option.some.inj hh]
    rcases hM with h | h
    · exact .inr (.inr (.inr (.inr (.inl (by rw [h])))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (by rw [h]))))))

/-- Every real blockEnd in an actual scan prefix has its final follower,
by tracing it back to its unique emitting preparation or marker dispatch. -/
lemma prefix_blockEnd_follower {input : String} {raw : Array PT} (hraw : scan input = .ok raw)
    {s : ScannerState} (path : ScanPrefix input s) (hex : ExactSlots s.tokens raw)
    {j : Nat} (hj : j < s.tokens.size) (hv : s.tokens[j].val = .blockEnd) :
    AtomDelimiter (atCut raw (j+1)) := by
  induction path with
  | seed =>
    have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
      unfold scanSeed; split
      · exact consumeBOM_preserves_tokens _
      · rfl
    have hj0 : j = 0 := by rw [he] at hj; simp [ScannerState.emit,ScannerState.mk'] at hj; omega
    subst j
    simp [he,ScannerState.emit,ScannerState.mk'] at hv
  | @step old q path hstep ih =>
    by_cases hOld : j < old.tokens.size
    · have hv' : old.tokens[j].val = .blockEnd := by
        rcases (step_slots path hstep).2 j hOld with he | ⟨_,he | he⟩
        · rwa [he] at hv
        · rw [he] at hv; cases hv
        · rw [he] at hv; cases hv
      exact ih (exact_trans (step_exact path hstep) hex) hOld hv'
    · obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path hstep
      by_cases hp : j < p.tokens.size
      · have hv' : p.tokens[j].val = .blockEnd := by
          have hslots := disp_slots hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre (fn_inv_of_prefix path).2.2)
          rcases hslots.2 j hp with he | ⟨_,he | he⟩
          · rwa [he] at hv
          · rw [he] at hv; cases hv
          · rw [he] at hv; cases hv
        exact prepared_blockEnd_follower path hraw hpre hstep hP (by omega) hp hv'
      · exact dispatch_blockEnd_follower path hraw hpre hstep (by omega) hj hv hex

/-- Every block close of the successful raw scanner output has a real
delimiter at its next cut, whether emitted by unwinding or final EOF. -/
lemma raw_blockEnd_follower_all {input : String} {raw : Array PT} (hs : scan input = .ok raw)
    {j : Nat} (hj : j < raw.size) (hv : raw[j].val = .blockEnd) :
    AtomDelimiter (atCut raw (j+1)) := by
  have hscan := hs
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok raw at hscan
  obtain ⟨s,E,path,hend,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) hscan
  have hp : s.tokens.toList <+: raw.toList := ⟨E,he.symm⟩
  have hsize := congrArg List.length he
  simp at hsize
  by_cases hjold : j < s.tokens.size
  · have hv' : s.tokens[j].val = .blockEnd := by
      have hget : s.tokens[j]? = raw[j]? := by
        rw [←Array.getElem?_toList,←Array.getElem?_toList,he,
          List.getElem?_append_left (by simpa using hjold)]
      rw [Array.getElem?_eq_getElem hjold,Array.getElem?_eq_getElem hj] at hget
      rwa [Option.some.inj hget]
    exact prefix_blockEnd_follower hs path (prefix_exact hp) hjold hv'
  · have hnext : j+1 < raw.size := by
      by_cases hh : j+1 < raw.size
      · exact hh
      have hjlast : j = raw.size-1 := by omega
      have hlast := scan_last_is_streamEnd input raw hs (by omega)
      rw [←getElem!_pos raw _ (by omega),←hjlast,getElem!_pos raw _ hj,hv] at hlast
      cases hlast
    have hk : j+1-s.tokens.size < E.length := by omega
    have hget : raw[j+1]? = E[j+1-s.tokens.size]? := by
      rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simp;omega)]
      rfl
    rw [Array.getElem?_eq_getElem hnext,List.getElem?_eq_getElem hk] at hget
    have hv' := hE _ (List.getElem_mem hk)
    have hv'' : raw[j+1].val = .blockEnd ∨ raw[j+1].val = .streamEnd := by rwa [Option.some.inj hget]
    rcases hv'' with h | h
    · have hk : raw[j+1]?.any (·.val = .blockEnd) = true := by rw [Array.getElem?_eq_getElem hnext]; simp [h]
      exact .inl (filter_kept_at hk (by decide))
    · have hk : raw[j+1]?.any (·.val = .streamEnd) = true := by rw [Array.getElem?_eq_getElem hnext]; simp [h]
      exact .inr (.inr (.inr (.inr (.inr (.inr (filter_kept_at hk (by decide)))))))

/-- Universal parser-facing following token after any blockEnd. -/
lemma filtered_blockEnd_follower_all {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val = .blockEnd) :
    AtomDelimiter (L4YAML.Proofs.TokenGrammar.tok ts (i+1)) := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change (raw.filter keep)[i].val = .blockEnd at hv
    change AtomDelimiter (L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (i+1))
    obtain ⟨j,hj,he,hkeep,hcount,hdepth⟩ := filter_site raw i hi
    rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hj] at he
    rw [he] at hv
    have hkeepJ : keep raw.toList[j] = true := by rw [getElem!_pos raw j hj] at hkeep; exact hkeep
    have hc := count_succ_true raw.toList keep j (by simpa using hj) hkeepJ
    have ha := raw_blockEnd_follower_all hraw hj hv
    unfold atCut at ha
    rwa [hc,←hcount] at ha
  · cases hs

end L4YAML.Tests.Guards.ActualUnwindFollower
