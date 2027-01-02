module
public import L4YAML.Proofs.GrammarEquivalence.KeyAheadComplete

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.InheritedPropertyGate L4YAML.Tests.Guards.InheritedRunComplete
open L4YAML.Tests.Guards.FutureKeyOrigin L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.ContentFrontierClosure L4YAML.Tests.Guards.IndicatorKindClosure
open L4YAML.Tests.Guards.FinishedParkGate L4YAML.Tests.Guards.KeyAheadComplete
namespace L4YAML.Tests.Guards.KeyContentComplete

lemma content_char_valid {a b : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent a c = .ok b) :
    isWhiteSpaceBool c = false ∧ isLineBreakBool c = false ∧
      c ≠ '#' ∧ isPrintableBool c = true ∧ c ≠ '\uFEFF' := by
  by_cases hc : c = '&' ∨ c = '*' ∨ c = '!' ∨ c = '|' ∨ c = '>' ∨ c = '"' ∨ c = '\''
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hstart : canStartPlainScalarBool c (a.peekAt? 1) a.inFlow = true := by
    have ha : c ≠ '&' := fun h => hc (.inl h)
    have hb : c ≠ '*' := fun h => hc (.inr (.inl h))
    have ht : c ≠ '!' := fun h => hc (.inr (.inr (.inl h)))
    have hp : c ≠ '|' := fun h => hc (.inr (.inr (.inr (.inl h))))
    have hg : c ≠ '>' := fun h => hc (.inr (.inr (.inr (.inr (.inl h)))))
    have hd : c ≠ '"' := fun h => hc (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    have hs : c ≠ '\'' := fun h => hc (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    unfold scanNextToken_dispatchContent at h
    simp only [beq_eq_false_iff_ne.mpr ha,beq_eq_false_iff_ne.mpr hb,beq_eq_false_iff_ne.mpr ht,
      beq_eq_false_iff_ne.mpr hp,beq_eq_false_iff_ne.mpr hg,beq_eq_false_iff_ne.mpr hd,
      beq_eq_false_iff_ne.mpr hs,Bool.false_eq_true,Bool.or_self,ite_false] at h
    split at h
    · assumption
    · cases h
  by_cases hc : c = '-' ∨ c = '?' ∨ c = ':'
  · rcases hc with rfl | rfl | rfl <;> decide
  unfold canStartPlainScalarBool at hstart
  rw [if_neg hc] at hstart
  simp only [Bool.and_eq_true,Bool.not_eq_true', bne_iff_ne] at hstart
  have hHash : c ≠ '#' := by
    intro he; subst c; exact Bool.noConfusion hstart.1.1.1.1
  exact ⟨hstart.1.1.1.2,hstart.1.1.2,hHash,hstart.1.2,hstart.2⟩

/-- A live same-line key with its fresh-save flag down has an actual body or
property. Structural and block-indicator producers cannot build this park. -/
lemma live_base_tail {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hdp : s.directivesPresent = false)
    (hPoss : s.simpleKey.possible = true) (hFlag : s.simpleKeyAllowed = false) :
    NodeLast s ∨ PropLast s := by
  cases path with
  | seed =>
    have h_key : (scanSeed input).simpleKey.possible = false := by
      unfold scanSeed
      split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals rfl
      · rfl
    rw [h_key] at hPoss; cases hPoss
  | @step prev s path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hDir⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hDir] at hdp
      cases hdp
    · rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
      · rw [scanDocumentStart_clears_simpleKey] at hPoss; cases hPoss
      · rw [scanDocumentEnd_clears_simpleKey _ _ he] at hPoss; cases hPoss
    · rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact .inl (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0)
    · rcases dispatchBlockIndicators_indicator_of_some hi.2 with rfl | rfl | rfl
      · rw [L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed
            (dispatchBlock_dash_scanBlockEntry hi.2)] at hFlag
        cases hFlag
      · rw [scanKey_clears_simpleKey _ _ (dispatchBlock_question_scanKey hi.2)] at hPoss
        cases hPoss
      · rw [scanValue_clears_simpleKey _ _ (dispatchBlock_colon_scanValue hi.2)] at hPoss
        cases hPoss
    · by_cases hpr : c = '&' ∨ c = '!'
      · exact .inr (propLast_of_prop hc.2.2 hpr)
      · exact .inl (nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h)))

lemma content_colon_adjacency {s p t : ScannerState}
    (hs : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : ContentStep p t ':') (h0 : t.flowLevel = 0) (hs0 : s.flowLevel = 0) :
    scanNextToken_checkAdjacentValue (adOf p) ':' = .ok () := by
  obtain ⟨q,d,hq,hk⟩ := step_kind hs
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = ':' := by simpa using hq.symm.trans hp
  rcases hk with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨hg,hb,_⟩
  · cases h
  · have hn := nodeLast_of_content hc.2.2 (by decide) (by decide)
    rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
    · exact (not_nodeLast_docStart q hn).elim
    · exfalso
      obtain ⟨ends,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q t he
      obtain ⟨z,hz,hv⟩ := hn
      have htoks : t.tokens = (q.tokens.toList ++ ends).toArray.push de := by
        apply Array.ext'
        simpa using htk
      rw [htoks,Array.back?_push] at hz
      obtain rfl := Option.some.inj hz
      rw [hde] at hv
      rcases hv with h | h | h <;> cases h
  · have hh := flow_dispatch_open hf (by rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hq]; exact hs0)
    omega
  · have hn := nodeLast_of_content hc.2.2 (by decide) (by decide)
    exact (TPendingNode.not_nodeLast_dispatchBlock hi.2 hn).elim
  · exact (content_step_parts hs hq hg hb).2

lemma inherited_content_property_on_line {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (ht0 : t.flowLevel = 0)
    (hPoss : p.simpleKey.possible = true) (hLine : p.simpleKey.pos.line = p.line)
    (hFresh : p.simpleKey.pos.offset ≠ p.offset) :
    lastTokenIsNodePropertyOnLine p.tokens p.line = true := by
  have hnb := notBoundary_of_col0 hc.not_boundary
  obtain ⟨hws,hbr,hhash,hprint,hbom⟩ := content_char_valid hc.2.2
  rcases inherited_prep_property_or_colon B.2.2.1 B.2.1 hp hPoss hLine hFresh hnb hws hbr hhash hprint hbom with h | rfl
  · exact h
  obtain ⟨_,hline,hstk,hflag,hflagS,_,hPossS,_⟩ := inherited_prep_origin B.2.2.1 B.2.1 hp hPoss hLine hFresh hnb
  have hsDir : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  have hr := lastReal_of_prefix B.2.2.1 hsDir
  have he : lastRealToken? p.tokens = lastRealToken? s.tokens := by
    rcases preprocess_tokens_of_indents_eq hp hstk with he | ⟨a,ha,he⟩
    · rw [he]
    · rw [he,lastRealToken_push_two_ph_of_real ha ha hr]
  rcases live_base_tail B.2.2.1 B.2.1 hsDir hPossS hflagS with ⟨a,ha,hbody⟩ | hProp
  · have hReal : lastRealToken? s.tokens = some a := by
      rw [lastRealToken_of_real hr]
      have hsize : 0 < s.tokens.size := hr.1
      have hback : s.tokens.back? = some s.tokens[s.tokens.size-1]! := by
        rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega),getElem!_pos _ _ (by omega)]
      rw [ha] at hback; exact hback.symm
    have hfull : a.val.completesFlowValue = true := by
      rcases hbody with h | h | h
      · cases hv : a.val <;> simp [hv,YamlToken.isNodeBody,YamlToken.completesFlowValue] at h ⊢
      · rw [h]; rfl
      · rw [h]; rfl
    have hAd := content_colon_adjacency B.1 hp hc ht0 B.2.1
    have hv : lastRealTokenVal? p.tokens = some a.val := by
      rw [lastRealTokenVal?_eq_map,he,hReal]; rfl
    have hnf : p.inFlow = false := by
      unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,B.2.1]; rfl
    unfold scanNextToken_checkAdjacentValue at hAd
    unfold adOf at hAd
    split at hAd <;> simp [hnf,hflag,hv,hfull,ScannerState.inFlow,preprocess_preserves_flowLevel _ _ _ hp,B.2.1] at hAd
  · have hP := property_last_on_line B.2.2.1 B.2.1 hsDir hProp
    unfold lastTokenIsNodePropertyOnLine at hP ⊢
    rw [he,hline]; exact hP

/-- Every direct content key demand claimed owed by the original fold is
impossible on the corrected key-property representation. -/
lemma owed_content_refuted {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (ht0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c)
    (hpo : PropLast s → PropOwed s p t c)
    (hr : c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) : False := by
  obtain ⟨hpipe,hgt,hLine,hKeyLine,hPoss,_,_⟩ :=
    content_demand_same_line B.2.2.1 B.1 hp hc ht0 hd
  by_cases hf : p.simpleKey.pos.offset = p.offset
  · exact fresh_content_demand_not_owed B hp hc ht0 hd hf ho
  have hnb := notBoundary_of_col0 hc.not_boundary
  have hProp := inherited_content_property_on_line B hp hc ht0 hPoss hKeyLine hf
  obtain ⟨hK,hL,hSt,_,_,_,hP0,_⟩ := inherited_prep_origin B.2.2.1 B.2.1 hp hPoss hKeyLine hf hnb
  have hpl := propLast_of_kept_property B.2.2.1 hc.1 hp hSt hProp
  obtain ⟨hTok,_,hC,hNext⟩ := inherited_property_landing B.2.2.1 B.2.1 hp hc.1 hPoss hKeyLine hf hnb hProp
  by_cases hChar : c = '&' ∨ c = '!'
  · have hKey : t.simpleKey = p.simpleKey := by
      have h : t.simpleKey = (adOf p).simpleKey := by
        rcases hChar with rfl | rfl
        · exact (dispatchContent_anchor_simpleKey hc.2.2).1
        · exact (dispatchContent_tag_simpleKey hc.2.2).1
      rw [h]; unfold adOf; split <;> rfl
    have hi : t.indents = p.indents := by
      rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc.2.2]
      split <;> rfl
    have hDoc : t.docStartLine = p.docStartLine := by
      rw [dispatchContent_docStartLine hc.2.2]; split <;> rfl
    have hIv : t.implicitValueLine = p.implicitValueLine := by
      rw [dispatchContent_implicitValueLine hc.2.2]; split <;> rfl
    have hDirS : s.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact hc.1
    have hClear := future_property_clear B.2.2.1 B.2.1 hDirS hpl (B.2.2.1.step B.1) ht0 hd
      (by rw [hKey,hK]) (hi.trans hSt) hP0 (hL.symm.trans hLine)
      (hDoc.trans (preprocess_preserves_docStartLine _ _ _ hp))
      (hIv.trans (preprocess_preserves_implicitValueLine _ _ _ hp))
    exact inherited_property_more_not_owed B.2.2.1 B.2.1 hp hc hChar hPoss hKeyLine hf (hr hChar hClear)
  · have hAlias : c ≠ '*' := by
      intro h; subst c
      have hg := lastTokenIsNodeProperty_false_of_dispatch hc.2.2
      unfold lastTokenIsNodeProperty at hg
      have hpOn : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
        unfold adOf; split <;> exact hProp
      rw [hpOn,Bool.or_true] at hg; cases hg
    have hOff : p.offset ≠ s.offset := by
      intro h
      obtain ⟨sp,hcorr⟩ := corr_of_prefix B.2.2.1
      obtain ⟨spP,hcorrP⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcorr _ _ hp
      have hCon := L4YAML.Proofs.StreamAccum.peek_congr h.symm
        (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).symm (by
          rw [hcorr.end_eq,hcorrP.end_eq,L4YAML.Proofs.TabIndentBridge.preprocess_input hp])
      have hpAt : (adOf p).peekAt? 1 = p.peekAt? 1 := by unfold adOf; split <;> rfl
      exact hNext.not_dispatch (hCon.1.trans (preprocess_some_peek hp))
        (hpAt.trans (hCon.2 1).symm) (by rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]) hc.2.2
    rcases hpo hpl with h | h | h | h | h | h | h | h | h
    · exact hChar (.inl h)
    · exact hAlias h
    · exact hChar (.inr h)
    · exact hpipe h
    · exact hgt h
    · exact h hLine.symm
    · omega
    · exact hC h
    · exact hOff h

/-- Universal closure of the last key-demand predicate, using the actual
three origins and the genuine confirmed colon. -/
lemma remaining_key_demand_all (input : String) : RemainingKeyDemand input := by
  intro t h hd
  have ht0 := h.reached.2
  cases h with
  | key B hz hp hc ha hko hpo hr =>
      exact (owed_content_refuted B hp hc hz hd hko hpo hr).elim
  | ahead B hz hv hs hr hp hc ht ha hl ho =>
      exact (owed_ahead_refuted B hz hr hp hc ht ht0 hd hl ho).elim
  | close C path => exact (L4YAML.Tests.Guards.KeyCloseComplete.owed_close_refuted C path hd).elim

lemma traceAll_universal : L4YAML.Tests.Guards.IffGapCensus.TraceAll :=
  L4YAML.Tests.Guards.ContentComplete806.traceAll_of_key_only_806 (fun input _ _ _ => remaining_key_demand_all input)
end L4YAML.Tests.Guards.KeyContentComplete
