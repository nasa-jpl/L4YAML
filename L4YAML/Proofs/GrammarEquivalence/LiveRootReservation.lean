module
public import L4YAML.Proofs.GrammarEquivalence.RootAtomNext

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.SecondPropertyClosure
open L4YAML.Proofs.ParserWellBehaved
namespace L4YAML.Tests.Guards.LiveRootReservation

/-- Away from directive runs, a base park is either armed or has a live
key. A flow park carries that original live base key in stack slot zero. -/
def LiveBase (s : ScannerState) : Prop :=
  s.directivesPresent = false →
    (s.flowLevel = 0 → s.simpleKeyAllowed = true ∨ s.simpleKey.possible = true) ∧
    (0 < s.flowLevel → ∃ k, s.simpleKeyStack[0]? = some k ∧ k.possible = true)

lemma base_prepared {s p : ScannerState} {c : Char}
    (h : LiveBase s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hd : p.directivesPresent = false) (hf : p.flowLevel = 0) :
    p.simpleKey.possible = true := by
  have hdp := preprocess_preserves_directivesPresent s p c hpre
  have hfl := preprocess_preserves_flowLevel s p c hpre
  have h0 : s.flowLevel = 0 := hfl.symm.trans hf
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hf]; rfl
  by_cases ha : p.simpleKeyAllowed = true
  · exact (preprocess_flag_fresh hpre hnf ha).1
  have hsflag : s.simpleKeyAllowed = false := by
    by_cases he : s.simpleKeyAllowed = true
    · exact (ha (preprocess_simpleKeyAllowed_mono he hpre)).elim
    · simpa using he
  have hslive : s.simpleKey.possible = true := (h (hdp.symm.trans hd)).1 h0 |>.resolve_left (by intro he; rw [hsflag] at he; cases he)
  rcases preprocess_some_savedKey_shape hpre with he | he
  · exact he.1
  · rwa [he]

lemma marker_last_flow_zero {input : String} {q : ScannerState} {t : PT}
    (path : ScanPrefix input q) (ht : q.tokens.back? = some t)
    (hm : t.val = .documentStart ∨ t.val = .documentEnd) : q.flowLevel = 0 := by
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
    rcases hm with he | he <;> rw [he] at ha <;> simp [Allowed,L4YAML.Proofs.FlowReplay.plainTok,L4YAML.Proofs.FlowReplay.isBracket] at ha
  have hnext := flowNesting_non_flow_step q.tokens i hi
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
    (by rw [hh]; rcases hm with he | he <;> rw [he] <;> simp)
  have hn := (fn_inv_of_prefix path).2.1
  rw [show i+1 = q.tokens.size by dsimp [i]; omega,hn,hz] at hnext
  exact hnext

lemma live_base_seed (input : String) : LiveBase (scanSeed input) := by
  unfold LiveBase scanSeed
  split
  · simp only [ScannerState.consumeBOM,ScannerState.advance]
    repeat' split
    all_goals simp [ScannerState.emit,ScannerState.mk']
  · simp [ScannerState.emit,ScannerState.mk']

/-- Restoring the base key is independent of the grammar and of node
kind: the actual stack retains slot zero through all nested dispatches. -/
lemma live_base_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (ih : LiveBase s) : LiveBase q := by
  intro hqd
  obtain ⟨p,c,hpre,hkind⟩ := step_kind hstep
  have hfl := preprocess_preserves_flowLevel s p c hpre
  have hdp := preprocess_preserves_directivesPresent s p c hpre
  have hstk := preprocess_preserves_simpleKeyStack s p c hpre
  have hadfl : (adOf p).flowLevel = s.flowLevel := by unfold adOf; split <;> exact hfl
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadstk : (adOf p).simpleKeyStack = s.simpleKeyStack := by unfold adOf; split <;> exact hstk
  have hsyn := (repInv_of_prefix path).2
  have hlen : (adOf p).simpleKeyStack.size = (adOf p).flowLevel := by
    rw [hadstk,hadfl]; exact hsyn.2.trans hsyn.1.symm
  have liveP (hd : p.directivesPresent = false) (hf : (adOf p).flowLevel = 0) :
      (adOf p).simpleKey.possible = true := by
    rw [hadsk]
    exact base_prepared ih hpre hd (by rw [hfl,←hadfl]; exact hf)
  have liveStack (hd : p.directivesPresent = false) (hf : 0 < (adOf p).flowLevel) :
      ∃ k, (adOf p).simpleKeyStack[0]? = some k ∧ k.possible = true := by
    rw [hadstk]
    apply (ih (hdp.symm.trans hd)).2
    rwa [←hadfl]
  have keep (hd : p.directivesPresent = false)
      (hf : q.flowLevel = (adOf p).flowLevel)
      (hs : q.simpleKeyStack = (adOf p).simpleKeyStack)
      (hbase : q.flowLevel = 0 → q.simpleKeyAllowed = true ∨ q.simpleKey.possible = true) :
      (q.flowLevel = 0 → q.simpleKeyAllowed = true ∨ q.simpleKey.possible = true) ∧
      (0 < q.flowLevel → ∃ k, q.simpleKeyStack[0]? = some k ∧ k.possible = true) := by
    refine ⟨hbase,?_⟩
    intro hz
    rw [hs]
    exact liveStack hd (by omega)
  rcases hkind with ⟨_,_,_,hd⟩ | hm | ⟨hd,hflow⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
  · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hqd
    cases hqd
  · have hqpath : ScanPrefix input q := .step path hstep
    rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
    · obtain ⟨E,t,ht,_,hm⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
      have hb : (scanDocumentStart p).tokens.back? = some t := by
        rw [show (scanDocumentStart p).tokens.back? = (scanDocumentStart p).tokens.toList.getLast? by
          simp [Array.back?,List.getLast?_eq_getElem?],ht]; simp
      have hz := marker_last_flow_zero hqpath hb (.inl hm)
      exact ⟨fun _ => .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed p),fun h => by omega⟩
    · obtain ⟨E,t,ht,_,hm⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p q he
      have hb : q.tokens.back? = some t := by
        rw [show q.tokens.back? = q.tokens.toList.getLast? by simp [Array.back?,List.getLast?_eq_getElem?],ht]; simp
      have hz := marker_last_flow_zero hqpath hb (.inr hm)
      exact ⟨fun _ => .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed he),fun h => by omega⟩
  · have opn (hf : q.flowLevel = (adOf p).flowLevel+1)
        (hs : q.simpleKeyStack = (adOf p).simpleKeyStack.push (adOf p).simpleKey) :
        (q.flowLevel = 0 → q.simpleKeyAllowed = true ∨ q.simpleKey.possible = true) ∧
        (0 < q.flowLevel → ∃ k, q.simpleKeyStack[0]? = some k ∧ k.possible = true) := by
      refine ⟨fun h => by omega,fun _ => ?_⟩
      by_cases hz : (adOf p).flowLevel = 0
      · have he : (adOf p).simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero (by omega)
        refine ⟨(adOf p).simpleKey,?_,liveP hd hz⟩
        rw [hs,he]; rfl
      · obtain ⟨k,hget,hposs⟩ := liveStack hd (by omega)
        refine ⟨k,?_,hposs⟩
        rw [hs,Array.getElem?_push_lt (by omega)]
        simpa [Array.getElem?_eq_getElem (by omega : 0 < (adOf p).simpleKeyStack.size)] using hget
    have cls (hf : q.flowLevel = (adOf p).flowLevel-1)
        (hpos : 0 < (adOf p).flowLevel)
        (hs : q.simpleKeyStack = (adOf p).simpleKeyStack.pop)
        (hr : q.simpleKey = (adOf p).simpleKeyStack.back?.getD {}) :
        (q.flowLevel = 0 → q.simpleKeyAllowed = true ∨ q.simpleKey.possible = true) ∧
        (0 < q.flowLevel → ∃ k, q.simpleKeyStack[0]? = some k ∧ k.possible = true) := by
      obtain ⟨k,hget,hposs⟩ := liveStack hd hpos
      refine ⟨?_,?_⟩
      · intro hz
        right
        rw [hr,Array.back?_eq_getElem?,show (adOf p).simpleKeyStack.size-1=0 by omega,hget]
        exact hposs
      · intro hz
        refine ⟨k,?_,hposs⟩
        have hsz : 0 < (adOf p).simpleKeyStack.pop.size := by simp; omega
        rw [hs,Array.getElem?_pop,if_pos (by omega)]; exact hget
    unfold scanNextToken_dispatchFlowIndicators at hflow
    simp only [bind,Except.bind,pure,Except.pure] at hflow
    split at hflow
    · cases hflow
    · repeat' split at hflow
      all_goals first | cases hflow | (simp only [Except.ok.injEq,Option.some.injEq] at hflow; subst hflow) | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel _) (scanFlowSequenceStart_stack_pushed _)
      · have hpos : 0 < (adOf p).flowLevel := by
          simp only [beq_iff_eq] at *
          omega
        exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos _ hpos)
          hpos (scanFlowSequenceEnd_stack_popped _) (scanFlowSequenceEnd_simpleKey_restored _)
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel _) (scanFlowMappingStart_stack_pushed _)
      · have hpos : 0 < (adOf p).flowLevel := by
          simp only [beq_iff_eq] at *
          omega
        exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos _ hpos)
          hpos (scanFlowMappingEnd_stack_popped _) (scanFlowMappingEnd_simpleKey_restored _)
      · rename_i he
        exact keep hd (scanFlowEntry_preserves_flowLevel _ _ he)
          (scanFlowEntry_preserves_simpleKeyStack _ _ he) (fun hz => by
          have hp0 := scanFlowEntry_preserves_flowLevel _ _ he
          rw [hz] at hp0
          simp only [beq_iff_eq] at *
          omega)
  · refine keep hi.1 (dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2)
      (dispatchBlockIndicators_preserves_simpleKeyStack _ _ _ hi.2) (fun _ => .inl ?_)
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hi.2 with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact scanBlockEntry_simpleKeyAllowed h
    · exact scanKey_simpleKeyAllowed h
    · exact scanValue_simpleKeyAllowed h
  · refine keep hc.1 (dispatchContent_preserves_flowLevel _ _ _ hc.2.2)
      (dispatchContent_preserves_simpleKeyStack _ _ _ hc.2.2) ?_
    intro hz
    have hp0 : (adOf p).flowLevel = 0 := by rw [← dispatchContent_preserves_flowLevel _ _ _ hc.2.2]; exact hz
    have hk := liveP hc.1 hp0
    by_cases hprop : c = '&' ∨ c = '!'
    · right
      rcases hprop with rfl | rfl
      · rw [(dispatchContent_anchor_simpleKey hc.2.2).1]; exact hk
      · rw [(dispatchContent_tag_simpleKey hc.2.2).1]; exact hk
    · by_cases hbs : c = '|' ∨ c = '>'
      · exact .inl (dispatchContent_blockScalar_ska hbs hc.2.2)
      · exact .inr ((dispatchContent_value_key_facts hc.2.2
          (fun h => hprop (.inl h)) (fun h => hprop (.inr h))
          (fun h => hbs (.inl h)) (fun h => hbs (.inr h))).1.1.trans hk)

lemma live_base_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) : LiveBase s := by
  induction path with
  | seed => exact live_base_seed input
  | step hp hs ih => exact live_base_step hp hs ih

end L4YAML.Tests.Guards.LiveRootReservation
