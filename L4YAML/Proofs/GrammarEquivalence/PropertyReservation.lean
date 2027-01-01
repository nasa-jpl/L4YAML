module
public import L4YAML.Proofs.GrammarEquivalence.DanglingStepCases

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.PropertyReservation

lemma prep_value_size (s : ScannerState) : s.tokens.size ≤ (scanValuePrepare s).tokens.size := by
  unfold scanValuePrepare
  repeat' split
  all_goals try simp
  all_goals
    rcases (pushMap_toks s s.col).2 with he | he <;> simp [he]

lemma append_last_real {a b : Array PT} {L : List YamlToken} {t : YamlToken}
    (h : toks b = toks a ++ L ++ [t]) (ht : t ≠ .placeholder) :
    ∃ i, a.size ≤ i ∧ i < b.size ∧ b[i]!.val ≠ .placeholder := by
  have hsize := congrArg List.length h
  simp [toks] at hsize
  let i := b.size-1
  have hi : i < b.size := by dsimp [i]; omega
  have hlast : b[i]!.val = t := by
    have hh : (toks b).getLast? = some t := by rw [h]; simp
    unfold toks at hh
    rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,Array.getElem?_toList,
      Array.getElem?_eq_getElem hi] at hh
    rw [getElem!_pos b i hi]
    exact Option.some.inj hh
  exact ⟨i,by dsimp [i]; omega,hi,by rw [hlast]; exact ht⟩

/-- Outside a directive run every successful scanner step emits a real
token, not just reservations. -/
lemma step_emits_real {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hs : s.allowDirectives = false)
    (step : scanNextToken s = .ok (some q)) :
    ∃ i, s.tokens.size ≤ i ∧ i < q.tokens.size ∧ q.tokens[i]!.val ≠ .placeholder := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  have hpa := (preprocess_preserves_allowDirectives s p c hpre).trans hs
  have hpt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hin : p.tokens.size ≤ q.tokens.size := hD.size
  have hpq : ∃ i, p.tokens.size ≤ i ∧ i < q.tokens.size ∧ q.tokens[i]!.val ≠ .placeholder := by
    rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
    · rcases structural_elim hstr with ⟨_,_,rfl⟩ | hend | hd
      · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
        apply append_last_real (a:=p.tokens) (L:=E.map Positioned.val) (t:=.documentStart) ?_ (by decide)
        simp [scanDocumentStart,ScannerState.emit,hE,advanceN_preserves_tokens,toks,vals,List.append_assoc]
      · obtain ⟨E,hE,hEl⟩ := unwind_toks p (-1)
        apply append_last_real (a:=p.tokens) (L:=E.map Positioned.val) (t:=.documentEnd) ?_ (by decide)
        rw [scanDocumentEnd_tokens_eq _ _ hend]
        simp [ScannerState.emit,hE,toks,vals,List.append_assoc]
      · have hh := L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd
        rw [hpa] at hh; cases hh
    · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
      have hne : t ≠ .placeholder := by intro he; subst t; simp [isBracket] at hm
      change toks q.tokens = toks (adOf p).tokens ++ _ at ht; rw [hpt] at ht
      exact append_last_real (L:=[]) (by simpa using ht) hne
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,hb⟩ | ⟨_,hb⟩ | ⟨_,hb⟩
      · have ht := scanBlockEntry_tokens _ _ hb
        by_cases hf : (!(adOf p).inFlow) = true
        · rw [if_pos hf] at ht
          rcases (pushSeq_toks (adOf p) (adOf p).col).2 with he | he
          · apply append_last_real (L:=[]) (t:=.blockEntry) ?_ (by decide)
            simp [toks,ht,ScannerState.emit,he,hpt]
          · apply append_last_real (L:=[.blockSequenceStart]) (t:=.blockEntry) ?_ (by decide)
            simp [toks,ht,ScannerState.emit,he,hpt,List.append_assoc]
        · rw [if_neg hf] at ht
          apply append_last_real (L:=[]) (t:=.blockEntry) ?_ (by decide)
          simp [toks,ht,ScannerState.emit,hpt]
      · rcases key_append hb with hh | hh
        · change toks q.tokens = toks (adOf p).tokens ++ _ at hh; rw [hpt] at hh
          exact append_last_real (L:=[]) (by simpa using hh) (by decide)
        · change toks q.tokens = toks (adOf p).tokens ++ _ at hh; rw [hpt] at hh
          exact append_last_real (L:=[.blockMappingStart]) (by simpa using hh) (by decide)
      · obtain ⟨t,ht,he⟩ := L4YAML.Proofs.IndentReplay.scanValue_tokens _ _ hb
        have hl := prep_value_size (scanValueClearKey (adOf p))
        rw [scanValueClearKey_preserves_tokens,hpt] at hl
        have hsz := congrArg List.length ht
        simp at hsz
        let i := q.tokens.size-1
        have hqi : i < q.tokens.size := by dsimp [i]; omega
        have hv : q.tokens[i]!.val = .value := by
          have hh : q.tokens.toList.getLast? = some t := by rw [ht]; simp
          rw [List.getLast?_eq_getElem?,Array.length_toList,Array.getElem?_toList,Array.getElem?_eq_getElem hqi] at hh
          rw [getElem!_pos q.tokens i hqi,Option.some.inj hh,he]
        exact ⟨i,by dsimp [i]; omega,hqi,by rw [hv]; decide⟩
    · obtain ⟨t,ht,hplain⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
      have hne : t ≠ .placeholder := by intro e; subst t; cases hplain
      change toks q.tokens = toks (adOf p).tokens ++ _ at ht; rw [hpt] at ht
      exact append_last_real (L:=[]) (by simpa using ht) hne
  obtain ⟨i,hi,hq,hn⟩ := hpq
  exact ⟨i,by have := hP.size_le; omega,hq,hn⟩

/-- If the value and first property are adjacent after filtering, the
property's producer follows the actual value-producing scanner state
immediately: no quiet directive can occur inside a begun document. -/
lemma direct_property_after_value {input : String} {raw : Array PT}
    {a s p q end_ : ScannerState} {c : Char} {j k : Nat}
    (ha : ScanPrefix input a) (had : a.allowDirectives = false)
    (hpath : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hsize : j+1 = a.tokens.size) (hps : p.tokens.size = k)
    (hqs : k+1 = q.tokens.size) (hkr : k < raw.size)
    (hgap : ∀ l (hl : l < raw.size), j < l → l < k → raw[l].val = .placeholder)
    (htail : Tail q end_) (hpref : end_.tokens.toList <+: raw.toList)
    (hjk : j < k) : s = a := by
  have before := forward_of_tail (producer_before ha hpath hstep (by omega))
  cases before with
  | refl => rfl
  | @cons a x z hax hrest =>
    obtain ⟨i,hi,hxi,hreal⟩ := step_emits_real ha had hax
    have hxpath : ScanPrefix input x := .step ha hax
    obtain ⟨_,hxslots⟩ := tail_exact hxpath hrest.tail
    obtain ⟨pp,cc,n,hpre',hP,hD⟩ := actual_halves hpath hstep
    rw [hpre] at hpre'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
    have hxs := hxslots.1
    have hsp := hP.size_le
    have hir : i < raw.size := by omega
    have hip : i < k := by omega
    have hrawph := hgap i hir (by omega) hip
    have hslots := exact_trans hxslots (exact_trans (pre_exact hP)
      (exact_slots_at_property hpath hstep hpre htail hpref))
    rcases hslots.2 i hxi with he | ⟨hph,_⟩
    · rw [he] at hrawph
      rw [getElem!_pos x.tokens i hxi,hrawph] at hreal; exact (hreal rfl).elim
    · rw [getElem!_pos x.tokens i hxi,hph] at hreal; exact (hreal rfl).elim

/-- The first property immediately after a produced block value has
a fresh, exact simple-key reservation. Its two slots must precede
the property's actual raw token, and the property keeps that key. -/
lemma first_property_reservation {input : String} {raw : Array PT}
    {a0 a : ScannerState} {j k : Nat}
    (hraw : scan input = .ok raw) (ha : ScanPrefix input a)
    (hvalue : scanValue a0 = .ok a)
    (had : a0.allowDirectives = false)
    (hcut : j+1 = a.tokens.size) (hjk : j < k) (hk : k < raw.size)
    (hprop : raw[k].val.isNodeProperty = true) (hz : flowNesting raw k = 0)
    (hgap : ∀ l (hl : l < raw.size), j < l → l < k → raw[l].val = .placeholder) :
    ∃ p q c, scanNextToken a = .ok (some q) ∧
      scanNextToken_preprocess a = .ok (some (p,c)) ∧
      scanNextToken_dispatchContent (adOf p) c = .ok q ∧
      q.simpleKey.possible = true ∧ q.simpleKey.tokenIndex = j+1 ∧
      q.simpleKey.pos = raw[k].pos ∧ k = j+3 ∧
      q.simpleKey.pos.line = q.line ∧ q.simpleKey.pos.offset < q.offset := by
  obtain ⟨s,p,q,c,end_,path,step,hpre,hc,hdis,hsize,hget,hpos,hps,hf,htail,hpref⟩ :=
    block_property_origin hraw hk hprop hz
  have had' := (scanValue_preserves_allowDirectives hvalue).trans had
  have hdir := direct_property_after_value ha had' path step hpre hcut hps hsize hk hgap htail hpref hjk
  subst s
  have hskey := L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hvalue
  have hpfresh := L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh hskey hf hpre
  obtain ⟨pp,cc,n,hpre',hP,hD⟩ := actual_halves ha step
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hslots := exact_slots_at_property ha step hpre htail hpref
  have hnzero : n = 0 := by
    by_cases hn : n = 0
    · exact hn
    · have hlt : a.tokens.size < p.tokens.size := by
        rcases hP.key with ⟨he,_⟩ | h
        · omega
        · have := h.size; omega
      obtain ⟨t,hget',htval,_⟩ := hP.ends a.tokens.size (Nat.le_refl _) (by omega)
      rw [Array.getElem?_eq_getElem hlt] at hget'
      have hi : a.tokens.size < raw.size := by omega
      have hpval : p.tokens[a.tokens.size].val = .blockEnd := by rw [Option.some.inj hget',htval]
      have hrawph := hgap a.tokens.size hi (by omega) (by omega)
      rcases hslots.2 a.tokens.size hlt with he | ⟨hph,_⟩
      · rw [he,hpval] at hrawph; cases hrawph
      · rw [hpval] at hph; cases hph
  have hpk := scanValue_clears_simpleKey _ _ hvalue
  have hFresh : Fresh a p n := by
    rcases hP.key with ⟨_,he⟩ | h
    · rw [he,hpk] at hpfresh
      cases hpfresh.1
    · exact h
  have hadkey : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hqkey : q.simpleKey = p.simpleKey := by
    rcases hc with rfl | rfl
    · exact (dispatchContent_anchor_simpleKey hdis).1.trans hadkey
    · exact (dispatchContent_tag_simpleKey hdis).1.trans hadkey
  have hflags := property_park_flags ha step hpre hf hc hdis
  have hpo := property_offset hpre hc hdis
  refine ⟨p,q,c,step,hpre,hdis,?_,?_,?_,?_,?_,?_⟩
  · rw [hqkey]; exact hFresh.poss
  · rw [hqkey,hFresh.idx,hnzero]; omega
  · rw [hqkey,hpfresh.2,hpos]
  · have h := hFresh.size; omega
  · rw [hqkey,hFresh.line,hflags.2.2.2.1]
  · rw [hqkey,hpfresh.2]; exact hpo

end L4YAML.Tests.Guards.PropertyReservation
