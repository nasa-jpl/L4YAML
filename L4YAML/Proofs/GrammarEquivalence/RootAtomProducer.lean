module
public import L4YAML.Proofs.GrammarEquivalence.RootAtomColon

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
namespace L4YAML.Tests.Guards.RootAtomProducer
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowReplay
set_option maxHeartbeats 5000000
lemma append_no_atom {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, t.completesFlowValue = false)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) :
    b[j].val.completesFlowValue = false := by
  have eq := congrArg (fun l : List YamlToken => l[j]?) he
  rw [List.getElem?_append_right (by simpa [toks] using hlo)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
    Option.map_some,List.length_map,Array.length_toList] at eq
  exact hn _ (List.mem_of_getElem? eq.symm)

lemma append_tokens_no_atom {a b : Array PT} {L : List PT}
    (he : b.toList = a.toList ++ L) (hn : ∀ t ∈ L, t.val.completesFlowValue = false)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) : b[j].val.completesFlowValue = false := by
  apply append_no_atom (L := L.map Positioned.val) (by simp [toks,he]) ?_ hlo hj
  intro t hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hn u hu

lemma structural_no_atom {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val.completesFlowValue = false := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : (scanDocumentStart p).tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentStart,(unwindIndents p (-1)).currentPos⟩]) := by
      unfold scanDocumentStart
      simp [advanceN_preserves_tokens,ScannerState.emit,hE]; rfl
    apply append_tokens_no_atom ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp [YamlToken.completesFlowValue]
    · obtain rfl : t = _ := by simpa using hm
      simp [YamlToken.completesFlowValue]
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : q.tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentEnd,(unwindIndents p (-1)).currentPos⟩]) := by
      rw [scanDocumentEnd_tokens_eq _ _ he]
      simp [ScannerState.emit,hE]; rfl
    apply append_tokens_no_atom ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp [YamlToken.completesFlowValue]
    · obtain rfl : t = _ := by simpa using hm
      simp [YamlToken.completesFlowValue]
  · rcases scanDirective_toks hd with ht | ⟨t,ht,_,hv⟩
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
              simp [YamlToken.completesFlowValue]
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
                simp [YamlToken.completesFlowValue]
            · contradiction
          · simp only [Except.ok.injEq] at hd; subst hd
            simp [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
              collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj
            omega


lemma blockEntry_no_atom {p q : ScannerState} (h : scanBlockEntry p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val.completesFlowValue = false := by
  have ht := scanBlockEntry_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushSeq_toks p p.col).2 with he | he
    · apply append_tokens_no_atom (L := [⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp [YamlToken.completesFlowValue]
    · apply append_tokens_no_atom (L := [⟨p.currentPos,.blockSequenceStart,p.currentPos⟩,⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp [YamlToken.completesFlowValue]
  · rw [if_neg hf] at ht
    apply append_tokens_no_atom (L := [⟨p.currentPos,.blockEntry,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp [YamlToken.completesFlowValue]

lemma key_no_atom {p q : ScannerState} (h : scanKey p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val.completesFlowValue = false := by
  have ht := scanKey_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushMap_toks p p.col).2 with he | he
    · apply append_tokens_no_atom (L := [⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp [YamlToken.completesFlowValue]
    · apply append_tokens_no_atom (L := [⟨p.currentPos,.blockMappingStart,p.currentPos⟩,⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp [YamlToken.completesFlowValue]
  · rw [if_neg hf] at ht
    apply append_tokens_no_atom (L := [⟨p.currentPos,.key,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp [YamlToken.completesFlowValue]

lemma prepare_no_new_atom {p : ScannerState} {j : Nat}
    (hlo : p.tokens.size ≤ j) (hj : j < (scanValuePrepare p).tokens.size) :
    (scanValuePrepare p).tokens[j]!.val.completesFlowValue = false := by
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
          simp [YamlToken.completesFlowValue]
      · have ht : p.inFlow = true := by simpa using hf
        simp [scanValuePrepare,hk,he,ht] at hj; omega

lemma value_no_atom {p q : ScannerState} (h : scanValue p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) :
    q.tokens[j].val.completesFlowValue = false := by
  let k := scanValueClearKey p
  have htok : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  rw [←getElem!_pos q.tokens j hj]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h] at hj ⊢
  change j < ((scanValuePrepare k).tokens.push _).size at hj
  change ((scanValuePrepare k).tokens.push _)[j]!.val.completesFlowValue = false
  by_cases he : j < (scanValuePrepare k).tokens.size
  · rw [push_getElem!_below _ he]
    exact prepare_no_new_atom (p:=k) (by rwa [htok]) he
  · have ej : j = (scanValuePrepare k).tokens.size := by simp at hj; omega
    rw [ej,push_getElem!_top]; rfl


/-- Every newly emitted atom (scalar, alias, flow close) is the final
token of that scanner step. -/
lemma new_atom_last {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : q.tokens[j].val.completesFlowValue = true) :
    j+1 = q.tokens.size := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · rw [structural_no_atom hstr hlo hj] at hv; cases hv
  · obtain ⟨t,ht,_⟩ := flow_push_mark hflow
    have hsz := congrArg List.length ht
    simp [vals,toks,hadt] at hsz
    omega
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
    · rw [blockEntry_no_atom he hlo' hj] at hv; cases hv
    · rw [key_no_atom he hlo' hj] at hv; cases hv
    · rw [value_no_atom he hlo' hj] at hv; cases hv
  · obtain ⟨t,ht,_⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    have hsz := congrArg List.length ht
    simp [vals,toks,hadt] at hsz
    omega

end L4YAML.Tests.Guards.RootAtomProducer
