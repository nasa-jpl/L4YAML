module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLiveFlowKey
public import L4YAML.Proofs.GrammarEquivalence.GrammarQuoteAcceptance
public import L4YAML.Proofs.Production.Acceptance.BlockIndicators

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarLiveFlowKey
namespace L4YAML.Tests.Guards.GrammarRoleIndicators

lemma blankHead_native {r : List Char} (h : blankHead r = true) :
    r.head?.all isBlankBool = true := by
  cases r with
  | nil => rfl
  | cons ch rest =>
    simp [blankHead] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl

lemma question_candidates {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hl : GLit '?' q r)
    (hf : s.inFlow = true) (hb : blankHead r.chars = true) :
    isKeyCandidate s = true ∧ flowKeyFollowerOk s = true := by
  cases hl with
  | mk rest k =>
    have hp : s.peekAt? 1 = rest.head? := by rw [peekAt_of_corr hc 1]; cases rest <;> rfl
    have he := blankHead_native hb
    cases rest with
    | nil => simp [isKeyCandidate,flowKeyFollowerOk,hp,hf]
    | cons ch tl =>
      simp at he
      simp [isKeyCandidate,flowKeyFollowerOk,hp,hf,he]

def IndicatorReceipt (s : ScannerState) (c : Char) (r : SurfPos) (k : List Bool) : Prop :=
  ∃ t, scanNextToken_dispatchBlockIndicators s c = .ok (some t) ∧
    ScannerSurfCorr t r ∧ agrees t k ∧ nativeRole t = .mid ∧ LastTokenReal t.tokens

/-- Every original flow question with its mandatory separator and fresh entry
predecessor executes the actual native indicator dispatch. -/
lemma question_receipt {s : ScannerState} {q r : SurfPos} {k : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit '?' q r)
    (hf : s.inFlow = true) (hr : nativeRole s = .fresh)
    (hb : blankHead r.chars = true) (hstack : agrees s k) :
    IndicatorReceipt s '?' r k := by
  obtain ⟨t,ht,hcorr,htoks⟩ := scanKey_accepts s hc hl (by simp [hf])
  have hh := question_candidates hc hl hf hb
  have hp := role_question_predecessor hr
  have htd : scanNextToken_dispatchBlockIndicators s '?' = .ok (some t) := by
    simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,hf,hh.1,hh.2,hp,ht]
  have ht' : t.tokens = s.tokens.push { pos := s.currentPos, val := .key } := by
    simpa [hf] using htoks
  refine ⟨t,htd,hcorr,?_,role_after_push ht' (by simp),?_⟩
  · unfold agrees at *
    rw [L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack _ _ _ htd]
    exact hstack
  · rw [ht']; exact lastTokenReal_push (by simp)

lemma colon_tab_guard {s : ScannerState} (hf : s.inFlow = true) :
    scanValueIndentTabCheck (scanValueClearKey s) = .ok () := by
  unfold scanValueIndentTabCheck
  have hfl : (scanValueClearKey s).inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [scanValueClearKey_flowLevel]
    exact hf
  simp [hfl]

/-- Actual native colon dispatch. In flow the two indentation/tab guards are
free. Only the original scanValueValidate obligation remains. -/
lemma colon_receipt {s : ScannerState} {q r : SurfPos} {k : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit ':' q r)
    (hf : s.inFlow = true) (hsel : isValueCandidate s = true)
    (hv : scanValueValidate (scanValueClearKey s) = .ok ())
    (hstack : agrees s k) : IndicatorReceipt s ':' r k := by
  obtain ⟨t,ht,hcorr,htoks⟩ := scanValue_accepts s hc hl hv (colon_tab_guard hf) (by simp [hf])
  have hd : scanNextToken_dispatchBlockIndicators s ':' = .ok (some t) := by
    simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,hsel,ht]
  refine ⟨t,hd,hcorr,?_,?_,?_⟩
  · unfold agrees at *
    rw [L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack _ _ _ hd]
    exact hstack
  · unfold nativeRole
    rw [htoks,lastRealTokenVal_push (by simp)]
    rfl
  · rw [htoks]; exact lastTokenReal_push (by simp)

lemma flow_other_none {s : ScannerState} {c : Char}
    (hc : c = '?' ∨ c = ':')
    (ha : scanNextToken_checkFlowAdjacency s c = .ok ()) :
    scanNextToken_dispatchFlowIndicators s c = .ok none := by
  rcases hc with rfl | rfl <;>
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,ha]


lemma read_seek_question {mode : Bool} {act : Action} {before : Role} {s m q : SurfPos} (h : Read mode s m act) (hn : Need mode before act)
    (hq : skipSep s = q) (hch : q.chars.head? = some '?') (hblank : q.chars[1]?.all isBlankBool = true) :
    (skipSep m = q ∧ (act = .trivia ∨ mode = false)) ∨ (act = .question ∧ GLit '?' q m ∧ (mode = false ∨ blankHead m.chars = true)) := by
  have he : (skipSep s).chars.head? = some '?' := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,Or.inl rfl⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,Or.inl rfl⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,Or.inl rfl⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,Or.inl rfl⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,Or.inl rfl⟩
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl ⟨(gstar_slComment_skip h).symm.trans hq,Or.inr hn⟩
    | bom _ _ _ _ => simp [skipSep,skip] at he
  | emptyNode h => cases h; exact .inl ⟨hq,Or.inl rfl⟩
  | plain h _ _ =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst ch
      exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he
    | colonSafe _ _ _ _ => simp at he
    | questionSafe next rest col hs =>
      have hq' : skipSep ⟨'?' :: next :: rest,col⟩ = ⟨'?' :: next :: rest,col⟩ := by simp [skipSep,skip]
      rw [hq'] at hq; subst q
      simp at hblank
      exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hblank (plainSafe_nsChar hs)).elim
  | directive h => cases h <;> simp [skipSep,skip] at he
  | docStart h => cases h <;> simp [skipSep,skip] at he
  | docEnd h => cases h <;> simp [skipSep,skip] at he
  | quotedSingle h _ _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | quotedDouble h _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | literal h _ => cases h <;> simp [skipSep,skip] at he
  | folded h _ => cases h <;> simp [skipSep,skip] at he
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he
  | dash h => cases h; simp [skipSep,skip] at he
  | colon h _ => cases h; simp [skipSep,skip] at he
  | gluedColon h => cases h; simp [skipSep,skip] at he
  | comma h => cases h; simp [skipSep,skip] at he
  | question h hb =>
    have hs : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [hs] at hq
    subst q
    exact .inr ⟨rfl,h,hb⟩




/-- Exact weakest useful local precondition for a prepared flow value.
This does not assume that the scanner has accepted the value. -/
def FlowValueReady (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → s.isInFlowSequence = true →
    s.explicitKeyLine = none → s.simpleKey.pos.line = s.line) ∧
  (s.simpleKey.possible = true → 0 < s.simpleKey.tokenIndex →
    ∀ t, s.tokens[s.simpleKey.tokenIndex-1]? = some t → t.val ≠ .value) ∧
  flowGluedCollectionValue s = false

lemma flow_value_validate_iff {s : ScannerState} (hf : s.inFlow = true) :
    scanValueValidate s = .ok () ↔ FlowValueReady s := by
  unfold scanValueValidate FlowValueReady
  simp only [bind,Except.bind,pure,Except.pure,hf,Bool.not_true,Bool.and_false,ite_false]
  cases hk : s.simpleKey.possible
  · cases he : s.explicitKeyLine <;> simp [hk,he]
  · simp only [hk,Bool.true_and,Bool.false_and,ite_false]
    cases hseq : s.isInFlowSequence <;> cases he : s.explicitKeyLine <;>
      simp only [hseq,he,Option.isNone_none,Option.isNone_some,Bool.true_and,Bool.false_and,Bool.and_false,ite_false,reduceCtorEq]
    all_goals
      by_cases hl : s.simpleKey.pos.line = s.line
      <;> by_cases hj : 0 < s.simpleKey.tokenIndex
      <;> cases htok : s.tokens[s.simpleKey.tokenIndex-1]?
      <;> simp only [hl,hj,htok,decide_eq_true_eq,decide_eq_false_iff_not,beq_iff_eq,
         bne_iff_ne,not_true_eq_false,not_false_eq_true,ite_true,ite_false,
         Bool.and_true,Bool.and_false,Except.ok.injEq,reduceCtorEq,true_imp_iff]
      <;> split <;> simp_all
    all_goals split <;> simp_all

lemma clear_flow_key {s : ScannerState} (hf : s.inFlow = true)
    (hkey : s.explicitKeyLine.isSome = true → s.simpleKey.possible = true →
      s.simpleKey.pos.offset ≠ s.offset) : scanValueClearKey s = s := by
  unfold scanValueClearKey
  cases he : s.explicitKeyLine with
  | none => rfl
  | some line =>
    cases hk : s.simpleKey.possible
    · simp [hk]
    · have ho := hkey (by simp [he]) hk
      simp [hk,ho,hf]

/-- The key-clearing arm cannot discard the actual flow entry's reservation:
a newly saved key has no explicit stamp and a retained one is strictly
behind the current scanner position. -/
lemma prepared_flow_clear_identity {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) : scanValueClearKey p = p := by
  have hflow : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hflow hp
  have hfw : w.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_flowLevel _ _ hw]
    exact hf
  have hpf : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
    exact hf
  apply clear_flow_key hpf
  intro hex hposs
  have hek : p.explicitKeyLine = w.explicitKeyLine := by
    rw [hp']
    unfold saveSimpleKey
    split <;> try rfl
    split <;> rfl
  have hsave : p = w := by
    rw [hp']; unfold saveSimpleKey
    simp [hfw,← hek,hex]
  have hks := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_simpleKey _ _ hw
  have hs : s.simpleKey.possible = true := by rwa [hsave,hks] at hposs
  have hbehind := (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path).kbc.1 hs
  have hoff := (L4YAML.Proofs.StreamAccum.preprocess_inFlow_facts hflow hp).2.1
  rw [show p.simpleKey = s.simpleKey by rw [hsave,hks]]
  omega

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.IndentReplay L4YAML.Tests.Guards.GrammarFlowGlued

lemma prepared_json_lookup {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hr : LastTokenReal s.tokens) (hj : nativeRole s = .json)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    ∃ tok, (if p.simpleKey.possible && p.simpleKey.pos.offset == p.offset
      then p.tokens[p.simpleKey.tokenIndex-1]? else p.tokens[p.tokens.size-1]?) = some tok ∧
      isJsonNodeToken tok.val = true := by
  have hflow : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨tok,htok,hjson⟩ := role_json_last hr hj
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hflow hp
  have hwt := skipToContent_preserves_tokens s w hw
  have hwk := skipToContent_preserves_simpleKey s w hw
  rcases saveSimpleKey_cases w with ⟨ht,hs⟩ | ⟨ht,hposs,hi,hpos⟩
  · have hpt : p.tokens = s.tokens := by rw [hp',ht,hwt]
    have hps : p.simpleKey = s.simpleKey := by rw [hp',hs,hwk]
    refine ⟨tok,?_,hjson⟩
    cases hposs : p.simpleKey.possible
    · simp [hposs,hpt,htok]
    · have hsposs : s.simpleKey.possible = true := by rwa [hps] at hposs
      have hbehind := (scanBundle_of_prefix path).kbc.1 hsposs
      have hpo := (preprocess_inFlow_facts hflow hp).2.1
      have hoff : p.simpleKey.pos.offset ≠ p.offset := by rw [hps]; omega
      simp [hposs,hoff,hpt,htok]
  · have hpp : p.simpleKey.possible = true := by rw [hp',hposs]
    have hpi : p.simpleKey.tokenIndex = s.tokens.size := by rw [hp',hi,hwt]
    have hpoff : p.simpleKey.pos.offset = p.offset := by rw [hp',hpos,saveSimpleKey_offset]; rfl
    have hpt : p.tokens = (s.tokens.push ⟨w.currentPos,.placeholder,w.currentPos⟩).push
        ⟨w.currentPos,.placeholder,w.currentPos⟩ := by rw [hp',ht,hwt]
    have ht' : p.tokens[p.simpleKey.tokenIndex - 1]? = some tok := by
      rw [hpt,hpi]
      have hsz := hr.1
      rw [Array.getElem?_push,ite_eq_right (by simp only [Array.size_push]; omega),
        Array.getElem?_push,ite_eq_right (by omega)]
      exact htok
    exact ⟨tok,by simp [hpp,hpoff,ht'],hjson⟩

/-- All JSON-grammar value indicators satisfy the native glued-collection
guard, including an adjacent flow collection value and a newly saved key. -/
lemma prepared_glued_collection_ok {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hr : LastTokenReal s.tokens) (hj : nativeRole s = .json)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    flowGluedCollectionValue p = false := by
  obtain ⟨tok,ht,hjson⟩ := prepared_json_lookup path hf hr hj hp
  unfold flowGluedCollectionValue
  rw [ht]
  simp [hjson]

lemma ordinary_glued_collection_ok {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hl : GLit ':' q r) (ho : OrdinaryColonFollow r.chars) :
    flowGluedCollectionValue s = false := by
  cases hl with
  | mk rest col =>
    have hp : s.peekAt? 1 = rest.head? := by rw [peekAt_of_corr hc 1]; cases rest <;> rfl
    unfold flowGluedCollectionValue
    rw [hp]
    cases rest with
    | nil => simp
    | cons d ds =>
      have h1 : d ≠ '[' := by simpa using ho.2.1
      have h2 : d ≠ '{' := by simpa using ho.2.2
      simp [h1,h2]


/-- The two remaining entry facts are the exact key-start line (only in a
sequence with implicit key) and the reservation's predecessor. All other
native flow value gates come from the grammar's ordinary/JSON distinction. -/
def FlowEntryReady (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → s.isInFlowSequence = true →
    s.explicitKeyLine = none → s.simpleKey.pos.line = s.line) ∧
  (s.simpleKey.possible = true → 0 < s.simpleKey.tokenIndex →
    ∀ t, s.tokens[s.simpleKey.tokenIndex-1]? = some t → t.val ≠ .value)

lemma prepared_value_iff_entry_ready {i : String} {s p : ScannerState} {r q : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hl : GLit ':' q r)
    (hfollow : OrdinaryColonFollow r.chars ∨ (LastTokenReal s.tokens ∧ nativeRole s = .json)) :
    scanValueValidate (scanValueClearKey p) = .ok () ↔ FlowEntryReady p := by
  have hpf : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hgl : flowGluedCollectionValue p = false := by
    rcases hfollow with h | ⟨hr,hj⟩
    · exact ordinary_glued_collection_ok hc hl h
    · exact prepared_glued_collection_ok path hf hr hj hp
  rw [prepared_flow_clear_identity path hf hp, flow_value_validate_iff hpf]
  simp [FlowValueReady,FlowEntryReady,hgl,and_assoc]


end L4YAML.Tests.Guards.GrammarRoleIndicators
