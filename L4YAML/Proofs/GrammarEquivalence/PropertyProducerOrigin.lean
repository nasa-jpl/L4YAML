module
public import L4YAML.Proofs.GrammarEquivalence.ValueOwnerReceipt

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
namespace L4YAML.Tests.Guards.PropertyProducerOrigin
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Proofs.StreamAccum
set_option maxHeartbeats 5000000

lemma append_no_prop {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, t.isNodeProperty = false)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) :
    b[j].val.isNodeProperty = false := by
  have eq := congrArg (fun l : List YamlToken => l[j]?) he
  rw [List.getElem?_append_right (by simpa [toks] using hlo)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
    Option.map_some,List.length_map,Array.length_toList] at eq
  exact hn _ (List.mem_of_getElem? eq.symm)

lemma append_tokens_no_prop {a b : Array PT} {L : List PT}
    (he : b.toList = a.toList ++ L) (hn : ∀ t ∈ L, t.val.isNodeProperty = false)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) : b[j].val.isNodeProperty = false := by
  apply append_no_prop (L := L.map Positioned.val) (by simp [toks,he]) ?_ hlo hj
  intro t hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hn u hu

lemma structural_no_prop {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val.isNodeProperty = false := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : (scanDocumentStart p).tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentStart,(unwindIndents p (-1)).currentPos⟩]) := by
      unfold scanDocumentStart
      simp [advanceN_preserves_tokens,ScannerState.emit,hE]; rfl
    apply append_tokens_no_prop ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp [YamlToken.isNodeProperty]
    · obtain rfl : t = _ := by simpa using hm
      simp [YamlToken.isNodeProperty]
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : q.tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentEnd,(unwindIndents p (-1)).currentPos⟩]) := by
      rw [scanDocumentEnd_tokens_eq _ _ he]
      simp [ScannerState.emit,hE]; rfl
    apply append_tokens_no_prop ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp [YamlToken.isNodeProperty]
    · obtain rfl : t = _ := by simpa using hm
      simp [YamlToken.isNodeProperty]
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
              simp [YamlToken.isNodeProperty]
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
                simp [YamlToken.isNodeProperty]
            · contradiction
          · simp only [Except.ok.injEq] at hd; subst hd
            simp [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
              collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] at hj
            omega


lemma blockEntry_no_prop {p q : ScannerState} (h : scanBlockEntry p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val.isNodeProperty = false := by
  have ht := scanBlockEntry_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushSeq_toks p p.col).2 with he | he
    · apply append_tokens_no_prop (L := [⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp [YamlToken.isNodeProperty]
    · apply append_tokens_no_prop (L := [⟨p.currentPos,.blockSequenceStart,p.currentPos⟩,⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp [YamlToken.isNodeProperty]
  · rw [if_neg hf] at ht
    apply append_tokens_no_prop (L := [⟨p.currentPos,.blockEntry,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp [YamlToken.isNodeProperty]

lemma key_no_prop {p q : ScannerState} (h : scanKey p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val.isNodeProperty = false := by
  have ht := scanKey_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushMap_toks p p.col).2 with he | he
    · apply append_tokens_no_prop (L := [⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp [YamlToken.isNodeProperty]
    · apply append_tokens_no_prop (L := [⟨p.currentPos,.blockMappingStart,p.currentPos⟩,⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp [YamlToken.isNodeProperty]
  · rw [if_neg hf] at ht
    apply append_tokens_no_prop (L := [⟨p.currentPos,.key,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp [YamlToken.isNodeProperty]

lemma prepare_no_new_prop {p : ScannerState} {j : Nat}
    (hlo : p.tokens.size ≤ j) (hj : j < (scanValuePrepare p).tokens.size) :
    (scanValuePrepare p).tokens[j]!.val.isNodeProperty = false := by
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
          simp [YamlToken.isNodeProperty]
      · have ht : p.inFlow = true := by simpa using hf
        simp [scanValuePrepare,hk,he,ht] at hj; omega

lemma value_no_prop {p q : ScannerState} (h : scanValue p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) :
    q.tokens[j].val.isNodeProperty = false := by
  let k := scanValueClearKey p
  have htok : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  rw [←getElem!_pos q.tokens j hj]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h] at hj ⊢
  change j < ((scanValuePrepare k).tokens.push _).size at hj
  change ((scanValuePrepare k).tokens.push _)[j]!.val.isNodeProperty = false
  by_cases he : j < (scanValuePrepare k).tokens.size
  · rw [push_getElem!_below _ he]
    exact prepare_no_new_prop (p:=k) (by rwa [htok]) he
  · have ej : j = (scanValuePrepare k).tokens.size := by simp at hj; omega
    rw [ej,push_getElem!_top]; rfl

lemma new_property_producer {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : q.tokens[j].val.isNodeProperty = true) :
    scanNextToken_dispatchContent (adOf p) c = .ok q ∧ (c = '&' ∨ c = '!') ∧
      j+1 = q.tokens.size ∧ q.tokens[j].pos = p.currentPos := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  have hadpos : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · rw [structural_no_prop hstr hlo hj] at hv; cases hv
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    have hn : ∀ u ∈ [t], u.isNodeProperty = false := by
      intro u hu
      obtain rfl : u = t := by simpa using hu
      cases u <;> simp_all [L4YAML.Proofs.FlowReplay.isBracket,YamlToken.isNodeProperty]
    rw [append_no_prop ht hn hlo' hj] at hv; cases hv
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
    · rw [blockEntry_no_prop he hlo' hj] at hv; cases hv
    · rw [key_no_prop he hlo' hj] at hv; cases hv
    · rw [value_no_prop he hlo' hj] at hv; cases hv
  · obtain ⟨t,ht,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hcontent
    have hsz := congrArg List.length ht
    simp [vals,toks] at hsz
    have hj' : j = (adOf p).tokens.size := by omega
    have htv : q.tokens[j].val = t := by
      have he := congrArg (fun l : List YamlToken => l[j]?) ht
      rw [List.getElem?_append_right (by simpa [vals,toks] using hlo')] at he
      simp only [vals,toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,Option.map_some,List.length_map,Array.length_toList] at he
      rw [show j - (adOf p).tokens.size = 0 by omega] at he
      exact Option.some.inj he
    have hkt : L4YAML.Proofs.PropsAdjacent.kind t ≠ 0 := by
      rw [htv] at hv
      cases t <;> simp_all [YamlToken.isNodeProperty,L4YAML.Proofs.PropsAdjacent.kind]
    have hpk := preprocess_peek_eq _ _ _ hpre
    have hpeek : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpk
    obtain ⟨_,_,_,_,_,hc,_⟩ := L4YAML.Proofs.PropsAdjacent.prop_step_facts hcontent hpeek ht hkt
    refine ⟨hcontent,hc,by omega,?_⟩
    rcases hc with rfl | rfl
    · obtain ⟨name,he⟩ := dispatchContent_anchor_tokens hcontent
      have hx : q.tokens[j]? = some ⟨(adOf p).currentPos,.anchor name,(adOf p).currentPos⟩ := by
        rw [he,hj']; simp
      rw [Array.getElem?_eq_getElem hj] at hx
      rw [Option.some.inj hx]; exact hadpos
    · obtain ⟨hd,sf,he⟩ := dispatchContent_tag_tokens hcontent
      have hx : q.tokens[j]? = some ⟨(adOf p).currentPos,.tag hd sf,(adOf p).currentPos⟩ := by
        rw [he,hj']; simp
      rw [Array.getElem?_eq_getElem hj] at hx
      rw [Option.some.inj hx]; exact hadpos

def Produced (input : String) (end_ : ScannerState) (j : Nat) (v : PT) : Prop :=
  ∃ s p q c, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
    scanNextToken_preprocess s = .ok (some (p,c)) ∧ (c = '&' ∨ c = '!') ∧
    scanNextToken_dispatchContent (adOf p) c = .ok q ∧ j+1 = q.tokens.size ∧ q.tokens[j]? = some v ∧
    v.pos = p.currentPos ∧
    Tail q end_

def Origins (input : String) (s : ScannerState) : Prop :=
  ∀ j v, s.tokens[j]? = some v → v.val.isNodeProperty = true → Produced input s j v

lemma origins_seed (input : String) : Origins input (scanSeed input) := by
  intro j v hv ht
  have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact consumeBOM_preserves_tokens _
    · rfl
  rw [he] at hv
  have hj : j < ((ScannerState.mk' input).emit .streamStart).tokens.size := by
    by_cases h : j < ((ScannerState.mk' input).emit .streamStart).tokens.size; exact h
    rw [Array.getElem?_eq_none (by omega : ((ScannerState.mk' input).emit .streamStart).tokens.size ≤ j)] at hv
    cases hv
  have e : j = 0 := by simp [ScannerState.emit,ScannerState.mk'] at hj; omega
  subst j
  simp [ScannerState.emit,ScannerState.mk'] at hv
  subst v
  simp [YamlToken.isNodeProperty] at ht

lemma origins_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (hs : Origins input s) (step : scanNextToken s = .ok (some q)) :
    Origins input q := by
  intro j v hv ht
  have hj : j < q.tokens.size := by
    by_cases h : j < q.tokens.size; exact h
    rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ j)] at hv
    cases hv
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  by_cases hold : j < p.tokens.size
  · rcases hD.old j hold with he | ⟨hp,u,he,hu⟩
    · have hprev : p.tokens[j]? = some v := he.symm.trans hv
      by_cases hjold : j < s.tokens.size
      · have hvold := (hP.old j hjold).symm.trans hprev
        obtain ⟨s0,p0,q0,c0,hr,hstep,hprep,hc,hvscan,hend,hv0,hpos,htail⟩ := hs j v hvold ht
        exact ⟨s0,p0,q0,c0,hr,hstep,hprep,hc,hvscan,hend,hv0,hpos,.step htail step⟩
      · obtain ⟨t,hget,hval,_⟩ := hP.mid (by omega) hold
        have hve := Option.some.inj (hget.symm.trans hprev)
        rw [←hve] at ht
        rcases hval with he | he <;> rw [he] at ht <;> simp [YamlToken.isNodeProperty] at ht
    · have eq := Option.some.inj (hv.symm.trans he)
      rw [eq] at ht
      rcases hu with ⟨hu,_⟩ | ⟨hu,_,_,_⟩ <;> simp [hu,YamlToken.isNodeProperty] at ht
  · have hv' : q.tokens[j].val.isNodeProperty = true := by
      rw [Array.getElem?_eq_getElem hj] at hv
      rw [Option.some.inj hv,ht]
    obtain ⟨he,hc,hend,hpos⟩ := new_property_producer hpre step (by omega) hj hv'
    have hp' : v.pos = p.currentPos := by
      have hget := hv
      rw [Array.getElem?_eq_getElem hj] at hget
      rw [←Option.some.inj hget]
      exact hpos
    exact ⟨s,p,q,c,path,step,hpre,hc,he,hend,hv,hp',.refl⟩

lemma origins_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Origins input s := by
  induction path with
  | seed => exact origins_seed input
  | step p h ih => exact origins_step p ih h

/-- No new value at EOF; every raw value is traceable to one actual colon
producer on the scan's successful prefix. -/
lemma raw_property_origin {input : String} {ts : Array PT} (h : scan input = .ok ts)
    {j : Nat} {v : PT} (hv : ts[j]? = some v) (ht : v.val.isNodeProperty = true) :
    ∃ end_, Produced input end_ j v ∧ ScanPrefix input end_ ∧
      end_.tokens.toList <+: ts.toList ∧
      (∃ E, ts.toList = end_.tokens.toList ++ E ∧ ∀ t ∈ E, t.val = .blockEnd ∨ t.val = .streamEnd) := by
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hp : s.tokens.toList <+: ts.toList := ⟨E,he.symm⟩
  by_cases hj : j < s.tokens.size
  · have hget : s.tokens[j]? = some v := by
      rw [←Array.getElem?_toList] at hv ⊢
      rw [he,List.getElem?_append_left (by simpa using hj)] at hv
      exact hv
    exact ⟨s,origins_of_prefix path j v hget ht,path,hp, E,he,hE⟩
  · rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simpa using Nat.le_of_not_lt hj)] at hv
    rcases hE v (List.mem_of_getElem? hv) with he | he <;> rw [he] at ht <;> simp [YamlToken.isNodeProperty] at ht


end L4YAML.Tests.Guards.PropertyProducerOrigin
