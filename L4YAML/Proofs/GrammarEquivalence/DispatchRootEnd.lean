module
public import L4YAML.Proofs.GrammarEquivalence.PreRootBlockEnd

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.DispatchRootEnd
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.IndentReplay
set_option maxHeartbeats 5000000
lemma append_no_blockEnd {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, t ≠ .blockEnd)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) :
    b[j].val ≠ .blockEnd := by
  have eq := congrArg (fun l : List YamlToken => l[j]?) he
  rw [List.getElem?_append_right (by simpa [toks] using hlo)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
    Option.map_some,List.length_map,Array.length_toList] at eq
  exact hn _ (List.mem_of_getElem? eq.symm)

lemma append_tokens_no_blockEnd {a b : Array PT} {L : List PT}
    (he : b.toList = a.toList ++ L) (hn : ∀ t ∈ L, t.val ≠ .blockEnd)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) : b[j].val ≠ .blockEnd := by
  apply append_no_blockEnd (L := L.map Positioned.val) (by simp [toks,he]) ?_ hlo hj
  intro t hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hn u hu

lemma directive_no_blockEnd {p q : ScannerState} (hd : scanDirective p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) :
    q.tokens[j].val ≠ .blockEnd := by
  rcases scanDirective_toks hd with ht | ⟨t,ht,_,hv⟩
  · rw [ht] at hj; omega
  · -- Directives emit only version/tag directives, or no token.
    -- The exact scanner's quiet-output fact will be used below.
    unfold scanDirective at hd
    split at hd
    · contradiction
    · simp only [] at hd
      split at hd
      · split at hd
        · rename_i r hr
          have he := Except.ok.inj hd; subst he
          simp only [skipToEndOfLine_preserves_tokens] at hj ⊢
          unfold scanYamlDirective at hr
          simp only [bind,Except.bind] at hr
          repeat' split at hr
          all_goals try contradiction
          all_goals (simp only [Except.ok.injEq] at hr; subst hr)
          all_goals
            simp only [ScannerState.emitAt, skipWhitespace_preserves_tokens,
              collectVersionMinorLoop_preserves_tokens, collectVersionMajorLoop_preserves_tokens,
              collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj ⊢
          all_goals
            have hj' : j = p.tokens.size := by simp at hj; omega
            subst j
            simp
        · contradiction
      · split at hd
        · split at hd
          · rename_i r hr
            have he := Except.ok.inj hd; subst he
            simp only [skipToEndOfLine_preserves_tokens] at hj ⊢
            unfold scanTagDirective at hr
            dsimp only [] at hr
            simp only [bind,Except.bind] at hr
            repeat' split at hr
            all_goals try contradiction
            all_goals (simp only [Except.ok.injEq] at hr; subst hr)
            all_goals
              simp only [ScannerState.emitAt, collectTagPrefixLoop_preserves_tokens,
                skipWhitespace_preserves_tokens, collectTagHandleDirectiveLoop_preserves_tokens,
                collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj ⊢
            all_goals
              have hj' : j = p.tokens.size := by simp at hj; omega
              subst j
              simp
          · contradiction
        · simp only [Except.ok.injEq] at hd; subst hd
          simp [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
            collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj
          omega


lemma blockEntry_no_blockEnd {p q : ScannerState} (h : scanBlockEntry p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .blockEnd := by
  have ht := scanBlockEntry_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushSeq_toks p p.col).2 with he | he
    · apply append_tokens_no_blockEnd (L := [⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp
    · apply append_tokens_no_blockEnd (L := [⟨p.currentPos,.blockSequenceStart,p.currentPos⟩,⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp
  · rw [if_neg hf] at ht
    apply append_tokens_no_blockEnd (L := [⟨p.currentPos,.blockEntry,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp

lemma key_no_blockEnd {p q : ScannerState} (h : scanKey p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .blockEnd := by
  have ht := scanKey_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushMap_toks p p.col).2 with he | he
    · apply append_tokens_no_blockEnd (L := [⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp
    · apply append_tokens_no_blockEnd (L := [⟨p.currentPos,.blockMappingStart,p.currentPos⟩,⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp
  · rw [if_neg hf] at ht
    apply append_tokens_no_blockEnd (L := [⟨p.currentPos,.key,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp

lemma prepare_no_new_blockEnd {p : ScannerState} {j : Nat}
    (hlo : p.tokens.size ≤ j) (hj : j < (scanValuePrepare p).tokens.size) :
    (scanValuePrepare p).tokens[j]!.val ≠ .blockEnd := by
  by_cases hk : p.simpleKey.possible = true
  · by_cases hf : p.inFlow = false
    · by_cases hc : (p.simpleKey.pos.col : Int) > p.currentIndent
      · simp [scanValuePrepare,hk,hf,hc] at hj; omega
      · simp [scanValuePrepare,hk,hf,hc] at hj; omega
    · have ht : p.inFlow = true := by simpa using hf
      simp [scanValuePrepare,hk,ht] at hj; omega
  · cases he : p.explicitKeyLine with
    | some _ => simp [scanValuePrepare,hk,he] at hj; omega
    | none =>
      by_cases hf : p.inFlow = false
      · simp [scanValuePrepare,hk,he,hf] at hj ⊢
        rcases (pushMap_toks p p.col).2 with he | he
        · rw [he] at hj; omega
        · rw [he] at hj ⊢
          have e : j = p.tokens.size := by simp at hj; omega
          subst j
          rw [push_getElem!_top]
          simp
      · have ht : p.inFlow = true := by simpa using hf
        simp [scanValuePrepare,hk,he,ht] at hj; omega

lemma value_no_blockEnd {p q : ScannerState} (h : scanValue p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) :
    q.tokens[j].val ≠ .blockEnd := by
  let k := scanValueClearKey p
  have htok : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  rw [←getElem!_pos q.tokens j hj]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h] at hj ⊢
  change j < ((scanValuePrepare k).tokens.push _).size at hj
  change ((scanValuePrepare k).tokens.push _)[j]!.val ≠ .blockEnd
  by_cases he : j < (scanValuePrepare k).tokens.size
  · rw [push_getElem!_below _ he]
    exact prepare_no_new_blockEnd (p:=k) (by rwa [htok]) he
  · have ej : j = (scanValuePrepare k).tokens.size := by simp at hj; omega
    rw [ej,push_getElem!_top]; simp


/-- No ordinary dispatch appends a blockEnd: its only dispatch producers
are the two actual structural document markers. -/
lemma dispatch_blockEnd_marker {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : q.tokens[j].val = .blockEnd) :
    ∃ E : List PT, ∃ t : PT, q.tokens.toList = p.tokens.toList ++ E ++ [t] ∧
      (∀ e ∈ E, e.val = .blockEnd) ∧ (t.val = .documentStart ∨ t.val = .documentEnd) ∧
      (q = scanDocumentStart p ∨ scanDocumentEnd p = .ok q) := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · rcases structural_elim hstr with ⟨_,_,rfl⟩ | he | hd
    · obtain ⟨E,t,ht,hE,hM⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
      exact ⟨E,t,ht,hE,.inl hM,.inl rfl⟩
    · obtain ⟨E,t,ht,hE,hM⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p q he
      exact ⟨E,t,ht,hE,.inr hM,.inr he⟩
    · exact (directive_no_blockEnd hd hlo hj hv).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    have hn : ∀ u ∈ [t], u ≠ .blockEnd := by
      intro u hu
      obtain rfl : u = t := by simpa using hu
      intro he; rw [he] at hm; simp [isBracket] at hm
    exact (append_no_blockEnd ht hn hlo' hj hv).elim
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
    · exact (blockEntry_no_blockEnd he hlo' hj hv).elim
    · exact (key_no_blockEnd he hlo' hj hv).elim
    · exact (value_no_blockEnd he hlo' hj hv).elim
  · obtain ⟨t,ht,hplain⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    have hn : ∀ u ∈ [t], u ≠ .blockEnd := by
      intro u hu
      obtain rfl : u = t := by simpa using hu
      intro he; rw [he] at hplain; cases hplain
    exact (append_no_blockEnd ht hn hlo' hj hv).elim

lemma frozen_document_marker {input : String} {p q : ScannerState} {t : PT}
    (path : ScanPrefix input q) (ht : q.tokens.back? = some t)
    (hm : t.val = .documentStart ∨ t.val = .documentEnd)
    (hdisp : q = scanDocumentStart p ∨ scanDocumentEnd p = .ok q) :
    Frozen q q.tokens.size := by
  have hsize : 0 < q.tokens.size := by
    by_cases h : 0 < q.tokens.size
    · exact h
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_none (by omega)] at ht
    cases ht
  let i := q.tokens.size-1
  have hi : i < q.tokens.size := by dsimp [i]; omega
  have hh : q.tokens[i].val = t.val := by
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem hi] at ht
    exact congrArg Positioned.val (Option.some.inj ht)
  have hz : flowNesting q.tokens i = 0 := by
    by_cases he : flowNesting q.tokens i = 0
    · exact he
    have ha := alphabet_of_prefix path i hi (by omega)
    rw [hh] at ha
    rcases hm with he | he <;> rw [he] at ha <;> simp [Allowed,plainTok,isBracket] at ha
  have hnext := flowNesting_non_flow_step q.tokens i hi
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
  have hflow : q.inFlow = false := by
    have hn := (fn_inv_of_prefix path).2.1
    rw [show i+1 = q.tokens.size by dsimp [i]; omega,hn,hz] at hnext
    unfold ScannerState.inFlow
    rw [hnext]; rfl
  have hstack := stack_empty (repInv_of_prefix path).2 hflow
  have hkey : q.simpleKey.possible = false := by
    rcases hdisp with rfl | he
    · exact scanDocumentStart_clears_simpleKey p
    · exact scanDocumentEnd_clears_simpleKey p q he
  refine ⟨Nat.le_refl _,?_⟩
  intro k hk
  obtain ⟨he,hposs⟩ := mem_live.mp hk
  rcases he with rfl | he
  · rw [hkey] at hposs; cases hposs
  · rw [Array.eq_empty_of_size_eq_zero hstack] at he
    simp at he

lemma dispatch_root_block_end {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : q.tokens[j].val = .blockEnd) (hz : df q.tokens 0 (j+1) = 0) :
    ∃ hk : j+1 < q.tokens.size, (q.tokens[j+1].val = .documentStart ∨ q.tokens[j+1].val = .documentEnd) ∧
      Frozen q q.tokens.size := by
  obtain ⟨E,t,he,hE,hM,hdis⟩ := dispatch_blockEnd_marker hpre step hlo hj hv
  have hsz := congrArg List.length he
  simp at hsz
  have hqpath : ScanPrefix input q := .step path step
  have hget : q.tokens[q.tokens.size-1]? = some t := by
    rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simp;omega)]
    simp [show q.tokens.size-1-(p.tokens.size+E.length) = 0 by omega]
  have hlast : q.tokens.back? = some t := by rw [Array.back?_eq_getElem?]; exact hget
  have hfrozen := frozen_document_marker hqpath hlast hM hdis
  have hjlt : j < p.tokens.size+E.length := by
    by_cases hh : j < p.tokens.size+E.length
    · exact hh
    have hjlast : j = q.tokens.size-1 := by omega
    have heq : q.tokens[j]? = some t := by rw [hjlast]; exact hget
    rw [Array.getElem?_eq_getElem hj] at heq
    rw [Option.some.inj heq] at hv
    rcases hM with e | e <;> rw [e] at hv <;> cases hv
  have hjeq : j+1 = p.tokens.size+E.length := by
    by_cases hlt : j+1 < p.tokens.size+E.length
    · have hnext : j+1 < q.tokens.size := by omega
      have hi : j+1-p.tokens.size < E.length := by omega
      have heget : q.tokens[j+1]? = E[j+1-p.tokens.size]? := by
        rw [←Array.getElem?_toList,he,List.getElem?_append_left (by simp;omega),
          List.getElem?_append_right (by simp;omega)]
        rfl
      rw [Array.getElem?_eq_getElem hnext,List.getElem?_eq_getElem hi] at heget
      have hvnext := hE _ (List.getElem_mem hi)
      have hn := balanced_prefix_nonneg (balance_of_prefix hqpath) (j+2)
      rw [show j+2 = j+1+1 by omega,df_step_token _ _ hnext,hz,Option.some.inj heget,hvnext] at hn
      simp [L4YAML.Proofs.StreamShape.wt] at hn
    · omega
  have hnext : j+1 < q.tokens.size := by omega
  have ht : q.tokens[j+1]? = some t := by rw [show j+1=q.tokens.size-1 by omega]; exact hget
  rw [Array.getElem?_eq_getElem hnext] at ht
  exact ⟨hnext,by rw [Option.some.inj ht]; exact hM,hfrozen⟩

end L4YAML.Tests.Guards.DispatchRootEnd
