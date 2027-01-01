module
public import L4YAML.Proofs.GrammarEquivalence.ActualFlowSibling

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.ActualSiblingPair
open L4YAML.Tests.Guards.ActualFlowSibling
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport (keep)
open L4YAML.Tests.Guards.CrossedPropertyGuard
namespace L4YAML.Tests.Guards.ActualIndicatorSibling

/-- A rearmed block cursor cannot write its old reservation: preprocessing
overwrites the reservation with a fresh one before any dispatcher runs. -/
lemma rearmed_step_freezes {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (h : scanNextToken s = .ok (some q))
    (hf : s.inFlow = false) (ha : s.simpleKeyAllowed = true) :
    Frozen q s.tokens.size ∧ ∀ j, j < s.tokens.size → q.tokens[j]? = s.tokens[j]? := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path h
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow at hf ⊢
    rwa [preprocess_preserves_flowLevel _ _ _ hpre]
  have hpa := preprocess_simpleKeyAllowed_mono ha hpre
  obtain ⟨E,hT,hE,hposs,hidx,hpos⟩ := fresh_block_slots hpre hnf hpa
  have hsync := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre (repInv_of_prefix path).2
  have hstack : p.simpleKeyStack = #[] :=
    Array.eq_empty_of_size_eq_zero (L4YAML.Proofs.BlockBalance.stack_empty hsync hnf)
  have hp : s.tokens.size ≤ p.simpleKey.tokenIndex := by omega
  refine ⟨⟨by have := hP.size_le; have := hD.size; omega,?_⟩,?_⟩
  · intro k hm
    obtain ⟨k',hm',he,_⟩ := hD.keys k hm
    rw [←he]
    obtain ⟨he',hp'⟩ := mem_live.mp hm'
    rcases he' with rfl | he'
    · exact hp
    · rw [hstack] at he'; simp at he'
  · intro j hj
    rcases hD.old j (by have := hP.size_le; omega) with he | ⟨hk,v,he,hv⟩
    · exact he.trans (hP.old j hj)
    · rcases hv with ⟨_,hidx⟩ | ⟨_,hidx,_,_⟩ <;> omega

/-- The entire prefix of a rearmed block cursor persists unchanged through
any successful continuation, including immediate EOF. -/
lemma rearmed_final_prefix {input : String} {s : ScannerState} {raw : Array PT} {fuel : Nat}
    (path : ScanPrefix input s) (hf : s.inFlow = false) (ha : s.simpleKeyAllowed = true)
    (hs : scanLoop s fuel = .ok raw) :
    s.tokens.size ≤ raw.size ∧ ∀ j, j < s.tokens.size → raw[j]? = s.tokens[j]? := by
  cases fuel with
  | zero => simp [scanLoop] at hs
  | succ n =>
    cases h : scanNextToken s with
    | error e => simp [scanLoop,h] at hs
    | ok o =>
      cases o with
      | some q =>
        have htail : scanLoop q n = .ok raw := by simpa [scanLoop,h] using hs
        obtain ⟨hfreeze,he⟩ := rearmed_step_freezes path h hf ha
        obtain ⟨hsize,he'⟩ := frozen_scanLoop n q raw (.step path h) hfreeze htail
        exact ⟨hsize,fun j hj => (he' j hj).trans (he j hj)⟩
      | none =>
        unfold scanLoop at hs
        rw [h] at hs
        simp only [] at hs
        repeat' split at hs
        all_goals try contradiction
        all_goals
          cases hs
          obtain ⟨E,hE,_⟩ := unwind_toks s (-1)
          have he : ((unwindIndents s (-1)).emit .streamEnd).tokens.toList =
              s.tokens.toList ++ E ++ [⟨(unwindIndents s (-1)).currentPos,.streamEnd,(unwindIndents s (-1)).currentPos⟩] := by
            simp [ScannerState.emit,hE]
          have hsize := congrArg List.length he
          refine ⟨by simp at hsize; omega,?_⟩
          intro j hj
          rw [←Array.getElem?_toList,he,List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left (by simp; omega),Array.getElem?_toList]

/-- The dash branch leaves the same indentation stack and appends just
one real entry marker when its cursor is on the current indentation. -/
lemma same_level_dash {p q : ScannerState} (h : scanBlockEntry (adOf p) = .ok q)
    (hf : p.inFlow = false) (hc : (p.col : Int) = p.currentIndent) :
    q.tokens = p.tokens.push ⟨p.currentPos,.blockEntry,p.currentPos⟩ := by
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hadc : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadi : (adOf p).currentIndent = p.currentIndent := by unfold adOf; split <;> rfl
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadp : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
  rw [scanBlockEntry_tokens _ _ h]
  simp only [hadf,Bool.not_false,↓reduceIte,pushSequenceIndent,hadc,hadi,hc,Int.lt_irrefl,↓reduceIte]
  simp [ScannerState.emit,hadt,hadp]

lemma same_level_question {p q : ScannerState} (h : scanKey (adOf p) = .ok q)
    (hf : p.inFlow = false) (hc : (p.col : Int) = p.currentIndent) :
    q.tokens = p.tokens.push ⟨p.currentPos,.key,p.currentPos⟩ := by
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hadc : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadi : (adOf p).currentIndent = p.currentIndent := by unfold adOf; split <;> rfl
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadp : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
  rw [scanKey_tokens _ _ h]
  simp only [hadf,Bool.not_false,↓reduceIte,pushMappingIndent,hadc,hadi,hc,Int.lt_irrefl,↓reduceIte]
  simp [ScannerState.emit,hadt,hadp]

/-- Translate any exact final prefix of the shape old, unwind, reservation
pair, marker directly into the parser's next real token. -/
lemma exact_marker_follower {raw a b : Array PT} {E : List PT} {u v t : PT}
    (hT : b.toList = a.toList ++ E ++ [u,v,t])
    (hE : ∀ e ∈ E, e.val = .blockEnd) (hu : u.val = .placeholder)
    (hv : v.val = .placeholder) (ht : t.val ≠ .placeholder)
    (hkeep : ∀ j, j < b.size → raw[j]? = b[j]?) :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep a.size)
    f = some .blockEnd ∨ f = some t.val := by
  have hsize := congrArg List.length hT
  simp at hsize
  cases E with
  | nil =>
    simp at hsize hT
    have h0 : raw[a.size]? = some u := by
      rw [hkeep _ (by omega),←Array.getElem?_toList,hT,List.getElem?_append_right (by simp)]
      simp
    have h1 : raw[a.size+1]? = some v := by
      rw [hkeep _ (by omega),←Array.getElem?_toList,hT,List.getElem?_append_right (by simp)]
      simp
    have h2 : raw[a.size+2]? = some t := by
      rw [hkeep _ (by omega),←Array.getElem?_toList,hT,List.getElem?_append_right (by simp)]
      simp
    have hm0 : raw[a.size]?.any (·.val = .placeholder) = true := by simp [h0,hu]
    have hm1 : raw[a.size+1]?.any (·.val = .placeholder) = true := by simp [h1,hv]
    have hm2 : raw[a.size+2]?.any (·.val = t.val) = true := by simp [h2]
    have he := filter_kept_at hm2 ht
    rw [show a.size+2 = a.size+1+1 by omega,filter_skip_placeholder hm1,
      filter_skip_placeholder hm0] at he
    exact .inr he
  | cons e E =>
    simp at hsize
    have he : raw[a.size]? = some e := by
      rw [hkeep _ (by omega),←Array.getElem?_toList,hT,List.append_assoc,
        List.getElem?_append_right (by simp)]
      simp
    have hf : raw[a.size]?.any (·.val = .blockEnd) = true := by simp [he,hE e (by simp)]
    exact .inl (filter_kept_at hf (by decide))

/-- A dash or question after a completed node is a real entry/explicit-key
marker (possibly preceded by an actual unwind), never a new block opener. -/
lemma actual_dash_question_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hI : IndicatorStep p q c) (hc : c = '-' ∨ c = '?') (ha : p.simpleKeyAllowed = true) :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size)
    f = some .blockEnd ∨ f = some (if c = '-' then .blockEntry else .key) := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hpre,hf]; rfl
  obtain ⟨hcol,_,_,_,_⟩ := topLanding_rearmed path hf hstep hpre hG.1 hn ha
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  obtain ⟨E,hT,hE,_,_,_⟩ := fresh_block_slots hpre hnf ha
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
  have hshape : q.tokens.toList = s.tokens.toList ++ E ++
      [⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩,
       ⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩,
       ⟨p.currentPos,(if c = '-' then .blockEntry else .key),p.currentPos⟩] := by
    rw [hh.1,Array.toList_push,hT]
    simp [List.append_assoc]
  exact exact_marker_follower hshape hE rfl rfl (by split <;> simp) hkeep

lemma resolved_pair_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (ha : p.simpleKeyAllowed = true)
    (hpair : raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
       raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩) :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size)
    f = some .blockEnd ∨ f = some .key := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre,hf]
    rfl
  obtain ⟨E,hT,hE,hposs,hidx,hpos⟩ := fresh_block_slots hpre hnf ha
  cases E with
  | nil =>
    simp at hidx
    rw [hidx] at hpair
    have hk : raw[s.tokens.size+1]?.any (·.val = .key) = true := by simp [hpair.2]
    have he := filter_kept_at hk (by decide)
    rw [filter_skip_placeholder hpair.1] at he
    exact .inr he
  | cons e E =>
    have hsize := congrArg List.length hT
    simp at hsize
    have hi : s.tokens.size < p.tokens.size := by omega
    have hslots := prepared_final_slots path hraw hpre hstep
    have hir : s.tokens.size < raw.size := by have := hslots.1; omega
    have ht : p.tokens[s.tokens.size]? = some e := by
      rw [←Array.getElem?_toList,hT,List.append_assoc,List.getElem?_append_right (by simp)]
      simp
    rw [Array.getElem?_eq_getElem hi] at ht
    have hv : p.tokens[s.tokens.size].val = .blockEnd := by rw [Option.some.inj ht]; exact hE e (by simp)
    have hr : raw[s.tokens.size].val = .blockEnd := by
      rcases hslots.2 s.tokens.size hi with he | ⟨hph,_⟩
      · rw [he,hv]
      · rw [hv] at hph; cases hph
    exact .inl (filter_kept_at (by rw [Array.getElem?_eq_getElem hir]; simp [hr]) (by decide))

lemma level_value_clear_fields (p : ScannerState) :
    (scanValueClearKey p).indents = p.indents ∧ (scanValueClearKey p).col = p.col ∧
      (scanValueClearKey p).currentPos = p.currentPos := by
  unfold scanValueClearKey
  split
  · split
    · exact ⟨rfl,rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

lemma same_level_cleared_value {p q : ScannerState}
    (h : scanValue (adOf p) = .ok q)
    (hf : p.inFlow = false) (hc : (p.col : Int) = p.currentIndent)
    (hk : (scanValueClearKey (adOf p)).simpleKey.possible = false) :
    q.tokens = p.tokens.push ⟨p.currentPos,.value,p.currentPos⟩ := by
  let a := adOf p
  let k := scanValueClearKey a
  have hadf : a.inFlow = false := by unfold a adOf; split <;> exact hf
  have hadc : a.col = p.col := by unfold a adOf; split <;> rfl
  have hadi : a.currentIndent = p.currentIndent := by unfold a adOf; split <;> rfl
  have hadt : a.tokens = p.tokens := by unfold a adOf; split <;> rfl
  have hadp : a.currentPos = p.currentPos := by unfold a adOf; split <;> rfl
  have hF := level_value_clear_fields a
  have hci : k.currentIndent = p.currentIndent := by
    unfold k ScannerState.currentIndent
    rw [hF.1]
    exact hadi
  have hnf : k.inFlow = false := (scanValueClearKey_sameLine_reads a).2.2.2.1.trans hadf
  have htok : k.tokens = p.tokens := (scanValueClearKey_preserves_tokens a).trans hadt
  have hpos : k.currentPos = p.currentPos := hF.2.2.trans hadp
  have hcol : (k.col : Int) = k.currentIndent := by
    change ((scanValueClearKey a).col : Int) = k.currentIndent
    rw [hF.2.1,hadc,hci,hc]
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h]
  change ((scanValuePrepare k).emit .value).tokens = _
  unfold scanValuePrepare
  have hkp : k.simpleKey.possible = false := hk
  simp only [hkp,Bool.false_eq_true,↓reduceIte]
  split
  · change k.tokens.push ⟨k.currentPos,.value,k.currentPos⟩ = _
    rw [htok,hpos]
  · simp [hnf,pushMappingIndent,hcol,ScannerState.emit,htok,hpos]

/-- An actual rearmed colon at a completed node's level emits a key or
value (or is preceded by block-end unwind), not a new block opener. -/
lemma actual_rearmed_colon_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,':')))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p ':')
    (hI : IndicatorStep p q ':') (ha : p.simpleKeyAllowed = true) :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size)
    f = some .blockEnd ∨ f = some .key ∨ f = some .value := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hpre,hf]; rfl
  obtain ⟨hcol,_,_,hposs,hkcol⟩ := topLanding_rearmed path hf hstep hpre hG.1 hn ha
  have hval := dispatchBlock_colon_scanValue hI.2
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  have hfreeze := value_receipt_frozen path hpre hnf hval
  obtain ⟨hsize,hkeep⟩ := frozen_scanLoop fuel q raw hqpath hfreeze hscan
  obtain ⟨E,hT,hE,_,_,_⟩ := fresh_block_slots hpre hnf ha
  by_cases hk : (scanValueClearKey (adOf p)).simpleKey.possible = true
  · have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    have hadci : (adOf p).currentIndent = p.currentIndent := by unfold adOf; split <;> rfl
    have hlevel : ((adOf p).simpleKey.pos.col : Int) ≤ (adOf p).currentIndent := by
      rw [hadsk,hadci,hkcol,hcol]; omega
    have hpp : SimpleKeyPlaceholderInv (adOf p) := by
      have hp := (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre
        (L4YAML.Tests.Guards.TopBlockClosure.fn_inv_of_prefix path).2.2).1
      unfold adOf; split <;> exact hp
    have hposs' : (adOf p).simpleKey.possible = true := by rwa [hadsk]
    obtain ⟨hi,hb,hph,_⟩ := hpp hposs'
    have hph' : (adOf p).tokens[(adOf p).simpleKey.tokenIndex]?.any (·.val = .placeholder) = true := by
      rw [Array.getElem?_eq_getElem hi]; simp [hph hi]
    have hF := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre (repInv_of_prefix path).2
    have hstack : (adOf p).simpleKeyStack = #[] := by
      have hs := L4YAML.Proofs.BlockBalance.stack_empty hF hnf
      unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero hs
    have hh := L4YAML.Tests.Guards.ResolvedSiblingPair.final_same_level_pair hqpath hscan hval hadf hstack hk hlevel hb hph'
    rw [hadsk] at hh
    exact (resolved_pair_follower path hraw hf hpre hstep ha hh).imp id Or.inl
  · have hk' : (scanValueClearKey (adOf p)).simpleKey.possible = false := by simpa using hk
    have ht := same_level_cleared_value hval hnf hcol hk'
    have hshape : q.tokens.toList = s.tokens.toList ++ E ++
        [⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩,
         ⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩,
         ⟨p.currentPos,.value,p.currentPos⟩] := by
      rw [ht,Array.toList_push,hT]; simp [List.append_assoc]
    exact (exact_marker_follower hshape hE rfl rfl (by simp) hkeep).imp id Or.inr

/-- Resolving a live block key cannot append a new mapping start after
the completed node. A cleared key has an explicit owner; an uncleared
key installs the opener retrospectively in its own reservation. -/
lemma live_value_append {p q : ScannerState} (h : scanValue p = .ok q)
    (hf : p.inFlow = false) (hk : p.simpleKey.possible = true) :
    q.tokens[p.tokens.size]? = some ⟨p.currentPos,.value,p.currentPos⟩ := by
  let k := scanValueClearKey p
  have hF := level_value_clear_fields p
  have hnf : k.inFlow = false := (scanValueClearKey_sameLine_reads p).2.2.2.1.trans hf
  have htok : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  have hpos : k.currentPos = p.currentPos := hF.2.2
  have hsize : (scanValuePrepare k).tokens.size = p.tokens.size := by
    unfold scanValuePrepare
    by_cases hposs : k.simpleKey.possible = true
    · simp only [hposs,hnf,Bool.not_false,↓reduceIte]
      split <;> simp [htok]
    · have hm : k.explicitKeyLine.isSome = true := by
        cases he : p.explicitKeyLine with
        | none =>
          have hclear := scanValueClearKey_id_of_ek_none he
          exact (hposs (by change (scanValueClearKey p).simpleKey.possible = true; rw [hclear]; exact hk)).elim
        | some l =>
          change (scanValueClearKey p).explicitKeyLine.isSome = true
          rw [L4YAML.Proofs.ExplicitKeyCoupling.scanValueClearKey_preserves_explicitKeyLine,he]
          rfl
      simp [hposs,hm,htok]
  have hP : (scanValuePrepare k).currentPos = p.currentPos := by
    unfold scanValuePrepare
    repeat' split
    all_goals try exact hpos
    all_goals unfold pushMappingIndent
    all_goals split <;> exact hpos
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h]
  change ((scanValuePrepare k).tokens.push ⟨(scanValuePrepare k).currentPos,.value,(scanValuePrepare k).currentPos⟩)[p.tokens.size]? = _
  rw [←hsize,Array.getElem?_push_size,hP]

/-- The actual unarmed continuation of a completed node is a value
indicator at the old token cut, including retroactive key resolution. -/
lemma actual_unarmed_colon_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (ha : p.simpleKeyAllowed = false) :
    L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size) = some .value := by
  obtain ⟨rfl,hval,hind,htok⟩ := unarmed_node_colon_actual path hpre hstep hf hn ha
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hpre).trans hf
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hpf]; rfl
  have hAd := L4YAML.Tests.Guards.RootAtomTransition.nodeLast_allow_false path hn
  have hdp : s.directivesPresent = false := by
    by_cases hd : s.directivesPresent = true
    · have he := (dirInv_of_prefix path).2.dpAD hd
      rw [hAd] at he; cases he
    · simpa using hd
  have hpdp := (preprocess_preserves_directivesPresent _ _ _ hpre).trans hdp
  have hpkey := L4YAML.Tests.Guards.LiveRootReservation.base_prepared
    (L4YAML.Tests.Guards.LiveRootReservation.live_base_of_prefix path) hpre hpdp hpf
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hadsk : (adOf p).simpleKey.possible = true := by unfold adOf; split <;> exact hpkey
  have hadtok : (adOf p).tokens = s.tokens := by
    unfold adOf; split <;> exact htok
  have he := live_value_append hval hadf hadsk
  rw [hadtok] at he
  have hi : s.tokens.size < q.tokens.size := by
    by_cases hh : s.tokens.size < q.tokens.size
    · exact hh
    · rw [Array.getElem?_eq_none (by omega)] at he; cases he
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  obtain ⟨_,hkeep⟩ := frozen_scanLoop fuel q raw hqpath (value_receipt_frozen path hpre hnf hval) hscan
  have hr : raw[s.tokens.size]?.any (·.val = .value) = true := by rw [hkeep _ hi,he]; rfl
  exact filter_kept_at hr (by decide)

end L4YAML.Tests.Guards.ActualIndicatorSibling
