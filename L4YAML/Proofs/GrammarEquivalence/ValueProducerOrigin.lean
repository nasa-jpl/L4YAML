module
public import L4YAML.Proofs.GrammarEquivalence.FrozenBlockPrefix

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
namespace L4YAML.Tests.Guards.ValueProducerOrigin
set_option maxHeartbeats 5000000

lemma append_no_value {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, t ≠ .value)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) :
    b[j].val ≠ .value := by
  intro hv
  have eq := congrArg (fun l : List YamlToken => l[j]?) he
  rw [List.getElem?_append_right (by simpa [toks] using hlo)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
    Option.map_some,List.length_map,Array.length_toList,hv] at eq
  exact hn _ (List.mem_of_getElem? eq.symm) rfl

lemma append_tokens_no_value {a b : Array PT} {L : List PT}
    (he : b.toList = a.toList ++ L) (hn : ∀ t ∈ L, t.val ≠ .value)
    {j : Nat} (hlo : a.size ≤ j) (hj : j < b.size) : b[j].val ≠ .value := by
  apply append_no_value (L := L.map Positioned.val) (by simp [toks,he]) ?_ hlo hj
  intro t hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hn u hu

lemma structural_no_value {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .value := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : (scanDocumentStart p).tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentStart,(unwindIndents p (-1)).currentPos⟩]) := by
      unfold scanDocumentStart
      simp [advanceN_preserves_tokens,ScannerState.emit,hE]; rfl
    apply append_tokens_no_value ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp
    · obtain rfl : t = _ := by simpa using hm
      simp
  · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
    have ht : q.tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentEnd,(unwindIndents p (-1)).currentPos⟩]) := by
      rw [scanDocumentEnd_tokens_eq _ _ he]
      simp [ScannerState.emit,hE]; rfl
    apply append_tokens_no_value ht ?_ hlo hj
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [(hEl t hm).1]; simp
    · obtain rfl : t = _ := by simpa using hm
      simp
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


lemma blockEntry_no_value {p q : ScannerState} (h : scanBlockEntry p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .value := by
  have ht := scanBlockEntry_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushSeq_toks p p.col).2 with he | he
    · apply append_tokens_no_value (L := [⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp
    · apply append_tokens_no_value (L := [⟨p.currentPos,.blockSequenceStart,p.currentPos⟩,⟨(pushSequenceIndent p p.col).currentPos,.blockEntry,(pushSequenceIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp
  · rw [if_neg hf] at ht
    apply append_tokens_no_value (L := [⟨p.currentPos,.blockEntry,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp

lemma key_no_value {p q : ScannerState} (h : scanKey p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .value := by
  have ht := scanKey_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushMap_toks p p.col).2 with he | he
    · apply append_tokens_no_value (L := [⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he]) ?_ hlo hj
      intro t hm; simp at hm; subst t; simp
    · apply append_tokens_no_value (L := [⟨p.currentPos,.blockMappingStart,p.currentPos⟩,⟨(pushMappingIndent p p.col).currentPos,.key,(pushMappingIndent p p.col).currentPos⟩]) (by simp [ht,ScannerState.emit,he,List.append_assoc]) ?_ hlo hj
      intro t hm; simp at hm; rcases hm with rfl | rfl <;> simp
  · rw [if_neg hf] at ht
    apply append_tokens_no_value (L := [⟨p.currentPos,.key,p.currentPos⟩]) (by simp [ht,ScannerState.emit]) ?_ hlo hj
    intro t hm; simp at hm; subst t; simp

lemma prepare_no_new_value {p : ScannerState} {j : Nat}
    (hlo : p.tokens.size ≤ j) (hj : j < (scanValuePrepare p).tokens.size) :
    (scanValuePrepare p).tokens[j]!.val ≠ .value := by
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

lemma new_value_last {p q : ScannerState} (h : scanValue p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) (hv : q.tokens[j].val = .value) :
    j+1 = q.tokens.size := by
  let k := scanValueClearKey p
  have htok : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  have hv' : q.tokens[j]!.val = .value := by rwa [getElem!_pos q.tokens j hj]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h] at hj hv' ⊢
  change j < ((scanValuePrepare k).tokens.push _).size at hj
  change ((scanValuePrepare k).tokens.push _)[j]!.val = .value at hv'
  change j+1 = ((scanValuePrepare k).tokens.push _).size
  by_cases he : j < (scanValuePrepare k).tokens.size
  · rw [push_getElem!_below _ he] at hv'
    exact (prepare_no_new_value (p:=k) (by rwa [htok]) he hv').elim
  · simp only [Array.size_push] at hj ⊢; omega

lemma new_value_producer {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : q.tokens[j].val = .value) :
    scanValue (adOf p) = .ok q ∧ c = ':' ∧ j+1 = q.tokens.size := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact (structural_no_value hstr hlo hj hv).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    have hn : ∀ u ∈ [t], u ≠ .value := by
      intro u hu he
      obtain rfl : u = t := by simpa using hu
      rw [he] at hm
      simp [L4YAML.Proofs.FlowReplay.isBracket] at hm
    exact (append_no_value ht hn hlo' hj hv).elim
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨hc,he⟩
    · exact (blockEntry_no_value he hlo' hj hv).elim
    · exact (key_no_value he hlo' hj hv).elim
    · exact ⟨he,hc,new_value_last he hlo' hj hv⟩
  · obtain ⟨t,ht,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hcontent
    have hn : ∀ u ∈ [t], u ≠ .value := by
      intro u hu he
      obtain rfl : u = t := by simpa using hu
      rw [he] at hplain
      cases hplain
    exact (append_no_value ht hn hlo' hj hv).elim


open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.TopKeyTransport
lemma actual_halves {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (h : scanNextToken s = .ok (some q)) : ∃ p c n, scanNextToken_preprocess s = .ok (some (p,c)) ∧ Pre s p n ∧ Disp p q := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hfl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  refine ⟨p,c,n,hpre,hP,?_⟩
  rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow,hfl] using hnf) hpre
      exact disp_docStart (docStart_line hcp hat hnic) hst
    · exact disp_docEnd he
    · exact disp_directive hd
  · exact disp_ad (disp_flow hflow)
  · apply disp_ad
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact disp_ad (disp_content hcontent)


/-- Every already-emitted value has its concrete producing scanner step.
The value token is positioned and remains in its original raw slot. -/
def Produced (input : String) (end_ : ScannerState) (j : Nat) (v : PT) : Prop :=
  ∃ s p q c, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
    scanNextToken_preprocess s = .ok (some (p,c)) ∧ c = ':' ∧
    scanValue (adOf p) = .ok q ∧ j+1 = q.tokens.size ∧ q.tokens[j]? = some v ∧
    Tail q end_

def Origins (input : String) (s : ScannerState) : Prop :=
  ∀ j v, s.tokens[j]? = some v → v.val = .value → Produced input s j v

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
  cases ht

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
        obtain ⟨s0,p0,q0,c0,hr,hstep,hprep,hc,hvscan,hend,hv0,htail⟩ := hs j v hvold ht
        exact ⟨s0,p0,q0,c0,hr,hstep,hprep,hc,hvscan,hend,hv0,.step htail step⟩
      · obtain ⟨t,hget,hval,_⟩ := hP.mid (by omega) hold
        have hve := Option.some.inj (hget.symm.trans hprev)
        rw [←hve] at ht
        rcases hval with he | he <;> rw [he] at ht <;> cases ht
    · have eq := Option.some.inj (hv.symm.trans he)
      rw [eq] at ht
      rcases hu with ⟨hu,_⟩ | ⟨hu,_,_,_⟩ <;> simp [hu] at ht
  · have hv' : q.tokens[j].val = .value := by
      rw [Array.getElem?_eq_getElem hj] at hv
      rw [Option.some.inj hv,ht]
    obtain ⟨he,hc,hend⟩ := new_value_producer hpre step (by omega) hj hv'
    exact ⟨s,p,q,c,path,step,hpre,hc,he,hend,hv,.refl⟩

lemma origins_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Origins input s := by
  induction path with
  | seed => exact origins_seed input
  | step p h ih => exact origins_step p ih h

/-- No new value at EOF; every raw value is traceable to one actual colon
producer on the scan's successful prefix. -/
lemma raw_value_origin {input : String} {ts : Array PT} (h : scan input = .ok ts)
    {j : Nat} {v : PT} (hv : ts[j]? = some v) (ht : v.val = .value) :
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
    rcases hE v (List.mem_of_getElem? hv) with he | he <;> rw [he] at ht <;> cases ht


open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
/-- Existing flow depth is stable across future scanner reservations and
placeholder rewrites. -/
lemma depth_trans {a b c : Array PT} (hab : DepthKept a b) (hbc : DepthKept b c) :
    DepthKept a c := by
  obtain ⟨hs,ha⟩ := hab
  obtain ⟨ht,hb⟩ := hbc
  exact ⟨by omega,fun j hj d => (hb j (by omega) d).trans (ha j hj d)⟩

lemma step_depth {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q)) : DepthKept s.tokens q.tokens := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  obtain ⟨_,_,hk⟩ := fn_inv_of_prefix path
  exact depth_trans (pre_depth hP) (disp_depth hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hk))

lemma tail_depth {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (tail : Tail s q) : ScanPrefix input q ∧ DepthKept s.tokens q.tokens := by
  induction tail with
  | refl => exact ⟨path,⟨Nat.le_refl _,fun _ _ _ => rfl⟩⟩
  | step _ h ih => exact ⟨.step ih.1 h,depth_trans ih.2 (step_depth ih.1 h)⟩

lemma prefix_depth {a b : Array PT} (h : a.toList <+: b.toList) :
    DepthKept a b := by
  have hs : a.size ≤ b.size := by simpa using h.length_le
  refine ⟨hs,?_⟩
  intro j hj d
  have he := List.prefix_iff_getElem?.mp h j (by simpa using hj)
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem (by omega : j < b.size)] at he
  rw [Option.some.inj he]
  rfl

/-- A block-depth value in the final filtered token array must originate
from a block-context scanner colon dispatch, and it has that exact
producer, not just an abstract equivalent grammar marker. -/
lemma block_value_origin {input : String} {ts : Array PT}
    (h : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val = .value) (hz : flowNesting ts i = 0) :
    ∃ raw j v s p q c end_,
      scan input = .ok raw ∧ ts = raw.filter keep ∧
      FilterSite raw i j ∧ raw[j]? = some v ∧ v.val = .value ∧
      ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧ c = ':' ∧
      scanValue (adOf p) = .ok q ∧ p.inFlow = false ∧
      j+1 = q.tokens.size ∧ q.tokens[j]? = some v ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList ∧
      (∃ E, raw.toList = end_.tokens.toList ++ E ∧ ∀ t ∈ E, t.val = .blockEnd ∨ t.val = .streamEnd) := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hraw
    cases h
    obtain ⟨j,hj⟩ := filter_site raw i hi
    have hval : raw[j]!.val = .value := by
      rw [←hj.2.1,getElem!_pos (raw.filter keep) i hi]; exact hv
    have hj' := hj.1
    let v := raw[j]
    have hv' : v.val = .value := by rwa [getElem!_pos raw j hj'] at hval
    have hget : raw[j]? = some v := by simp [v,Array.getElem?_eq_getElem hj']
    obtain ⟨end_,hprod,_,hpref,hsuffix⟩ := raw_value_origin hraw hget hv'
    obtain ⟨s,p,q,c,path,hstep,hpre,hc,hscan,hend,hqv,htail⟩ := hprod
    have hqpath : ScanPrefix input q := .step path hstep
    have hdep := depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref)
    have hzero : flowNesting q.tokens j = 0 := by
      rw [←depth_kept hdep j (by omega),←hj.2.2.2.2]
      exact hz
    have hqj : j < q.tokens.size := by omega
    have hqval : q.tokens[j].val = .value := by
      rw [Array.getElem?_eq_getElem hqj] at hqv
      rw [Option.some.inj hqv,hv']
    have hzn := L4YAML.Proofs.ParserWellBehaved.flowNesting_non_flow_step q.tokens j hqj
      (by rw [hqval]; decide) (by rw [hqval]; decide)
      (by rw [hqval]; decide) (by rw [hqval]; decide)
    have hfn := (fn_inv_of_prefix hqpath).2.1
    have hlev : q.flowLevel = 0 := by
      rw [←hfn,←hend,hzn,hzero]
    have hqlev := scanValue_preserves_flowLevel _ _ hscan
    have had : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    have hpf : p.inFlow = false := by
      unfold ScannerState.inFlow
      rw [←had,←hqlev,hlev]
      rfl
    exact ⟨raw,j,v,s,p,q,c,end_,hraw,rfl,hj,hget,hv',path,hstep,hpre,hc,hscan,hpf,hend,hqv,htail,hpref,hsuffix⟩
  · cases h

end L4YAML.Tests.Guards.ValueProducerOrigin
