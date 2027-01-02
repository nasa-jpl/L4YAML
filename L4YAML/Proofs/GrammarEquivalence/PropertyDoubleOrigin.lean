module
public import L4YAML.Proofs.GrammarEquivalence.PropertySingleOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Tests.Guards.PropertyOriginFold
open L4YAML.Tests.Guards.IndicatorKindClosure L4YAML.Tests.Guards.PropertySingleOrigin
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.CouplingBridge L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
namespace L4YAML.Tests.Guards.PropertyDoubleOrigin
set_option maxHeartbeats 4000000

/-- Appending any number of placeholder tokens retains the last real index. -/
lemma prevRealIdx_append_ph (a : Array (Positioned YamlToken)) (xs : List (Positioned YamlToken))
    (h : ∀ x ∈ xs, x.val = .placeholder) :
    prevRealIdx? (a.toList ++ xs).toArray (a.toList ++ xs).toArray.size =
      prevRealIdx? a a.size := by
  have e : xs.reverse.reverse = xs := by simp
  rw [← e]
  generalize hz : xs.reverse = rs
  have hh : ∀ x ∈ rs, x.val = .placeholder := by
    rw [← hz]
    intro x hx
    exact h x (by simpa using hx)
  clear h e hz xs
  induction rs with
  | nil => simp
  | cons x rest ih =>
    have he : (a.toList ++ (x :: rest).reverse).toArray =
        (a.toList ++ rest.reverse).toArray.push x := by
      apply Array.ext'
      simp [List.reverse_cons,List.append_assoc]
    rw [he,prevRealIdx?_push_placeholder_top (hh x (by simp))]
    exact ih (fun y hy => hh y (by simp [hy]))

/-- The old two-property proposition entails an actual earlier real property
below its final token. -/
lemma full_prev_property {s : ScannerState} (h : PropFull s) :
    ∃ j, prevRealIdx? s.tokens (s.tokens.size - 1) = some j ∧ s.tokens[j]!.val.isNodeProperty = true := by
  obtain ⟨ts,a,mid,b,ht,ha,hb,hm⟩ := h
  let base := ts.toArray.push a
  let pref := (base.toList ++ mid).toArray
  have he : s.tokens = pref.push b := by
    apply Array.ext'
    simp [pref,base,List.append_assoc,ht]
  have han : a.val ≠ .placeholder := by intro h; rw [h] at ha; cases ha
  have hr : prevRealIdx? pref pref.size = some ts.toArray.size := by
    change prevRealIdx? (base.toList ++ mid).toArray (base.toList ++ mid).toArray.size = _
    rw [prevRealIdx_append_ph base mid hm]
    simpa [base,Array.size_push] using (prevRealIdx?_push_top (ts := ts.toArray) han)
  have hidx := prevRealIdx?_lt hr
  refine ⟨ts.toArray.size,?_,?_⟩
  · rw [he,Array.size_push,Nat.add_sub_cancel,prevRealIdx?_push _ (Nat.le_refl _)]
    exact hr
  · rw [he,push_getElem!_below _ hidx]
    have hbase : ts.toArray.size < base.size := by simp [base]
    have hget : pref[ts.toArray.size]! = a := by
      rw [getElem!_pos pref _ hidx]
      have hsame : pref[ts.toArray.size] = base[ts.toArray.size] := by
        have hl : ts.toArray.size < base.toList.length := by simpa using hbase
        rw [List.getElem_toArray,List.getElem_append_left hl,Array.getElem_toList]
      rw [hsame]
      simp [base]
    rw [hget]; exact ha

/-- A real property with no earlier real property is a singleton run. -/
lemma single_of_no_prev_property {s : ScannerState} (hpl : PropLast s)
    (hreal : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (h : ∀ j, prevRealIdx? s.tokens (s.tokens.size - 1) = some j → s.tokens[j]!.val.isNodeProperty = false) :
    SinglePropertyTail s := by
  obtain ⟨i,hi,hprop⟩ := hpl.top hreal
  rw [lastTokenReal_prevRealIdx hreal] at hi
  obtain rfl := Option.some.inj hi
  unfold SinglePropertyTail propsRunStart
  simp only [lastTokenReal_prevRealIdx hreal,hprop,↓reduceIte]
  cases hj : prevRealIdx? s.tokens (s.tokens.size - 1) with
  | none => rfl
  | some j => simp [h j hj]

/-- There is no reachable unrecognized two-property sequence origin. -/
lemma double_property_origin {input : String} {sc p t : ScannerState}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt sc p '-') (hpl : PropLast sc)
    (hnot : ¬ SinglePropertyTail sc) : PropertyOrigin input sc := by
  obtain ⟨hnd,hind,_,hface⟩ := seqAt_property_clear B hp hi hseq hpl
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨prev,q,c,path,h0,hq,hok,hcs,hc⟩ := property_step_of_prefix B.2.2.1 B.2.1 hdp hpl
  obtain ⟨tok,htok,hpush⟩ := dispatchContent_tokens_push_prop hcs.2.2 hc
  let a : Positioned YamlToken := { pos := (adOf q).currentPos, val := tok }
  have hane : a.val ≠ .placeholder := by intro h; change tok = _ at h; rw [h] at htok; cases htok
  have hadd : (adOf q).indents = q.indents := by unfold adOf; split <;> rfl
  have hadt : (adOf q).tokens = q.tokens := by unfold adOf; split <;> rfl
  have hadf : (adOf q).inFlow = q.inFlow := by unfold adOf; split <;> rfl
  have hindq : sc.indents = q.indents :=
    (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcs.2.2).trans hadd
  have hnfsc : sc.inFlow = false := by unfold ScannerState.inFlow; rw [B.2.1]; rfl
  have hnfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hnicq := preprocess_nic_false_of_noflow prev q c hq hnfq
  have hnicad : (adOf q).needIndentCheck = false := by unfold adOf; split <;> exact hnicq
  have hpeek : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  have hprevq : ∃ k, prevRealIdx? q.tokens q.tokens.size = some k ∧ q.tokens[k]!.val.isNodeProperty = true := by
    apply Classical.byContradiction
    intro hno
    have h' : ∀ j, prevRealIdx? (adOf q).tokens (adOf q).tokens.size = some j →
        (adOf q).tokens[j]!.val.isNodeProperty = false := by
      intro j hj
      rw [hadt] at hj ⊢
      cases h : q.tokens[j]!.val.isNodeProperty with
      | false => rfl
      | true => exact (hno ⟨j,hj,h⟩).elim
    apply hnot
    unfold SinglePropertyTail
    rw [hpush,Array.size_push,Nat.add_sub_cancel]
    simpa [a,Array.size_push] using (propsRunStart_push_prop_of_nonprop htok hane h')
  obtain ⟨k,hk,hkp⟩ := hprevq
  have hkeep : q.indents = prev.indents := by
    apply Classical.byContradiction
    intro h
    rw [preprocess_pop_pred_nonprop hq h k hk] at hkp
    cases hkp
  have hdpPrev : prev.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hq]
    exact hcs.1
  have hreal := lastReal_of_prefix path hdpPrev
  have hprevraw : prevRealIdx? prev.tokens prev.tokens.size = some k ∧ prev.tokens[k]!.val.isNodeProperty = true := by
    rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
    · rw [he] at hk hkp
      exact ⟨hk,hkp⟩
    · rw [he,prevRealIdx?_push_placeholder_top ha,prevRealIdx?_push_placeholder_top ha] at hk
      have hlt := prevRealIdx?_lt hk
      rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt] at hkp
      exact ⟨hk,hkp⟩
  have hkpos : k = prev.tokens.size - 1 := by
    rw [lastTokenReal_prevRealIdx hreal] at hprevraw
    exact (Option.some.inj hprevraw.1).symm
  let u := prev.tokens[k]!
  have hu : prev.tokens.back? = some u := by
    have hlt := prevRealIdx?_lt hprevraw.1
    dsimp [u]
    rw [Array.back?_eq_getElem?,← hkpos,Array.getElem?_eq_getElem hlt]
    exact congrArg some (getElem!_pos prev.tokens _ hlt).symm
  have hup : u.val.isNodeProperty = true := hprevraw.2
  have hpPrev : PropLast prev := ⟨u,hu,hup⟩
  have hqget : q.tokens[k]! = u := by
    dsimp [u]
    rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
    · rw [he]
    · have hlt := prevRealIdx?_lt hprevraw.1
      rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt]
  have hadget : (adOf q).tokens[k]! = u := by rw [hadt,hqget]
  have hkad : prevRealIdx? (adOf q).tokens (adOf q).tokens.size = some k := by rw [hadt]; exact hk
  have hprevOne : ∀ j, prevRealIdx? prev.tokens (prev.tokens.size - 1) = some j →
      prev.tokens[j]!.val.isNodeProperty = false := by
    intro j hj
    cases h : prev.tokens[j]!.val.isNodeProperty with
    | false => rfl
    | true =>
      exfalso
      have hjq : prevRealIdx? q.tokens k = some j := by
        rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
        · rw [he,hkpos]; exact hj
        · rw [he,prevRealIdx?_push k (by rw [Array.size_push]; have := prevRealIdx?_lt hprevraw.1; omega),
            prevRealIdx?_push k (by have := prevRealIdx?_lt hprevraw.1; omega),hkpos]
          exact hj
      have hjget : q.tokens[j]!.val.isNodeProperty = true := by
        rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
        · rw [he]; exact h
        · have hlt := prevRealIdx?_lt hj
          rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ (by omega)]
          exact h
      exact (stayProp_of_full hcs.2.2 hnfsc hc
        ⟨k,j,hkad,by rw [hadt]; exact hkp,by rw [hadt]; exact hjq,by rw [hadt]; exact hjget⟩
        hnicad hpeek).1 hnd
  have hsinglePrev := single_of_no_prev_property hpPrev hreal hprevOne
  have hnotFull : ¬ PropFull prev := by
    intro h
    obtain ⟨j,hj,hjp⟩ := full_prev_property h
    rw [hprevOne j hj] at hjp
    cases hjp
  have hkinds : u.val.isAnchorProperty = true ∨ u.val.isTagProperty = true := by
    cases hv : u.val <;> simp_all [YamlToken.isNodeProperty,YamlToken.isAnchorProperty,YamlToken.isTagProperty]
  have hother : (c = '!' ∧ AnchorLast prev) ∨ (c = '&' ∧ TagLast prev) := by
    rcases hc with rfl | rfl
    · rcases hkinds with ha | ht
      · exact ((stayProp_of_dup hcs.2.2 hnfsc
          ⟨k,hkad,.inl ⟨rfl,by rw [hadget]; exact ha⟩⟩ hnicad hpeek).1 hnd).elim
      · exact .inr ⟨rfl,u,hu,ht⟩
    · rcases hkinds with ha | ht
      · exact .inl ⟨rfl,u,hu,ha⟩
      · exact ((stayProp_of_dup hcs.2.2 hnfsc
          ⟨k,hkad,.inr ⟨rfl,by rw [hadget]; exact ht⟩⟩ hnicad hpeek).1 hnd).elim
  have hnfprev : prev.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
  have hprevnic : prev.needIndentCheck = false := by
    obtain ⟨v,z,kc,_,hv,hz,_,hstep,hch⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
    have hnfz : z.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hz,hv]; rfl
    have hpk : (adOf z).peek? = some kc := by rw [adOf_peek]; exact preprocess_some_peek hz
    rw [(dispatchContent_prop_flags hpk hstep.2.2 hch).1]
    unfold adOf; split <;> exact preprocess_nic_false_of_noflow v z kc hz hnfz
  have hprevska : prev.simpleKeyAllowed = false := by
    obtain ⟨v,z,kc,_,_,hz,_,hstep,hch⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
    have hpk : (adOf z).peek? = some kc := by rw [adOf_peek]; exact preprocess_some_peek hz
    exact (dispatchContent_prop_flags hpk hstep.2.2 hch).2
  have hprevcol : 0 < prev.col := by
    obtain ⟨v,z,kc,_,hv,hz,_,hstep,_⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
    have he := lineStart_of_content hv hz hstep
    by_cases h : prev.col = 0
    · have h' := he h
      rw [hprevska] at h'
      cases h'
    · omega
  obtain ⟨sp,hcor⟩ := corr_of_prefix path
  have hndPrev := propsPark_dangling_of_prop hcor hq hnfprev hnfq
    (by rw [hcor.col_eq]; exact hprevcol) hprevnic hprevska (dangling_check_of_step hok hq)
    ⟨k,hprevraw.1,hprevraw.2⟩ hadt hadd hadf hc hcs.2.2 hnd
  obtain ⟨_,_,ks,hlev⟩ := hseq
  have hlevsc : levelsOf sc = FrameLevel.map p.col :: ks :=
    (levelsOf_congr hind (fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hp)).symm.trans hlev
  have hlevprev : levelsOf prev = FrameLevel.map p.col :: ks := by
    have hwalk : ∀ k, sameIndentSequenceOpen sc.tokens k = sameIndentSequenceOpen prev.tokens k := by
      intro k
      rw [ValueTail.content_walk hcs.2.2,hadt,ValueTail.preprocess_walk hq]
    exact (levelsOf_congr (hindq.trans hkeep) hwalk).symm.trans hlevsc
  have hsz : ¬ prev.indents.size ≤ 1 := by
    intro h
    rw [levelsOf_nil_of_top (bundle_of_prefix path).base (bundle_of_prefix path).mono (.inr h)] at hlevprev
    cases hlevprev
  have hfacePrev := (slotGate_of_prefix path h0 hdpPrev hndPrev).resolve_left hsz
  have horigin := single_property_origin_of_clear path h0 hdpPrev hlevprev hndPrev hfacePrev hpPrev hsinglePrev
  have hright : q.currentIndent < (q.col : Int) := by
    have hf := L4YAML.Proofs.ColFloor.preprocessFloor (bundle_of_prefix path).cf (bundle_of_prefix path).base q c hq hnfq
    apply Classical.byContradiction
    intro he
    have heq : q.currentIndent = (q.col : Int) := by omega
    have hon := landing_on_stack_of_floor_eq heq
    have hadcol : (adOf q).col = q.col := by unfold adOf; split <;> rfl
    have hadline : (adOf q).line = q.line := by unfold adOf; split <;> rfl
    have hadon : (adOf q).indents.any (fun e => e.column == ((adOf q).col : Int)) = true := by rw [hadd,hadcol]; exact hon
    -- A crossing into a level is rejected by the scanner; a same-line step
    -- is strictly right because the preceding property's own park was right.
    have hlineU : u.pos.line = prev.line := by
      have h := property_last_on_line path h0 hdpPrev hpPrev
      have hlast : lastRealToken? prev.tokens = some u := by
        rw [lastRealToken_of_real hreal,← hkpos]
      unfold lastTokenIsNodePropertyOnLine at h
      rw [hlast] at h
      simpa [hup] using h
    have hlge := preprocess_line_ge hq
    by_cases hl : prev.line < q.line
    · exact (stayProp_of_crossed hcs.2.2 hc hnfsc ⟨k,hkad,by rw [hadt]; exact hkp,
        by rw [hadget,hadline,hlineU]; exact hl⟩ hadon hnicad hpeek).1 hnd
    · have hle : q.line = prev.line := by omega
      obtain ⟨v,z,kc,vpath,_,hz,_,hstep,hkind⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
      obtain ⟨tok',_,hpush'⟩ := dispatchContent_tokens_push_prop hstep.2.2 hkind
      have huPos : u.pos = (adOf z).currentPos := by
        rw [hpush',Array.back?_push] at hu
        exact congrArg Positioned.pos (Option.some.inj hu).symm
      have hnfz : z.inFlow = false := by
        have hfc := dispatchContent_preserves_flowLevel _ _ _ hstep.2.2
        unfold ScannerState.inFlow
        rw [← adOf_flowLevel z,← hfc,h0]; rfl
      have hfz := L4YAML.Proofs.ColFloor.preprocessFloor (bundle_of_prefix vpath).cf
        (bundle_of_prefix vpath).base z kc hz hnfz
      have hiz : prev.indents = z.indents := by
        rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hstep.2.2]
        split <;> rfl
      have hzc : (adOf z).col = z.col := by unfold adOf; split <;> rfl
      have hzl : (adOf z).line = z.line := by unfold adOf; split <;> rfl
      have huc : u.pos.col = z.col := by rw [huPos]; exact hzc
      have hul : u.pos.line = z.line := by rw [huPos]; exact hzl
      have hrun := runStart_off_stack_of_dangling_none hnfprev hprevraw.1 hprevraw.2 hndPrev
      rw [hsinglePrev,← hkpos] at hrun
      change (prev.indents.any fun e => e.column == (u.pos.col : Int)) = false at hrun
      have hzr : z.currentIndent < (z.col : Int) := by
        apply Classical.byContradiction
        intro h
        have he : z.currentIndent = (z.col : Int) := by omega
        have ho := landing_on_stack_of_floor_eq he
        rw [hiz,huc,ho] at hrun
        cases hrun
      have hci := currentIndent_of_indents_eq hkeep
      have hic := currentIndent_of_indents_eq hiz
      have hpkz : (adOf z).peek? = some kc := by rw [adOf_peek]; exact preprocess_some_peek hz
      have hnz : ((adOf z).col == 0 && atDocumentBoundary (adOf z)) = false := by
        by_cases h : (adOf z).col = 0
        · simp [h,hstep.2.1 h]
        · simp [h]
      have hoff := dispatchContent_offset_gt _ _ _ (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt hpkz) hpkz hnz hstep.2.2
      have hzoff : (adOf z).offset = z.offset := by unfold adOf; split <;> rfl
      rw [hzoff] at hoff
      have hqoff := preprocess_offset_ge prev q c hq
      have hco := cursorInv_of_prefix vpath
      obtain ⟨sz,hcz⟩ := corr_of_prefix vpath
      obtain ⟨sz',hcz'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcz _ _ hz
      have atz := at_of_corr (preprocess_cur hz hco.1) hcz' ((L4YAML.Proofs.TabIndentBridge.preprocess_input hz).trans hco.2)
      have hcoq := cursorInv_of_prefix path
      obtain ⟨sq',hcq'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcor _ _ hq
      have atq := at_of_corr (preprocess_cur hq hcoq.1) hcq' ((L4YAML.Proofs.TabIndentBridge.preprocess_input hq).trans hcoq.2)
      have hbefore := atz.past atq (by omega)
      unfold Past at hbefore
      change z.line < q.line ∨ z.line = q.line ∧ z.col < q.col at hbefore
      omega
  exact .more horigin path h0 hprevcol hq hok hcs hother hnotFull hright

/-- Every successful zero-indented sequence behind a block property has the
scanner-only origin carried by the corrected fold. No acceptance oracle,
token-length bound, or case-search assumption is needed. -/
lemma property_origin_complete {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt s p '-') (hpl : PropLast s) :
    PropertyOrigin input s := by
  by_cases h : SinglePropertyTail s
  · exact single_property_origin B hp hi hseq hpl h
  · exact double_property_origin B hp hi hseq hpl h

/-- The last indicator residual is now impossible at every reachable state. -/
lemma indicator_frontier_property_closed (input : String) : IndicatorFrontierProperty input := by
  intro s t p c B hz hp hg hi hc hn hr
  obtain ⟨_,hseq,hpl,hnorigin⟩ := hr
  have hcr := hseq.1
  subst c
  exact (hnorigin (property_origin_complete B hp hi hseq hpl)).elim

lemma indicator_frontier_origin_closed (input : String) : IndicatorFrontierOrigin input :=
  (indicator_frontier_iff_property input).mpr (indicator_frontier_property_closed input)


open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus
open L4YAML.Tests.Guards.CloseKeyRoute in
/-- Only content and the shared key demand remain of the original trace split. -/
lemma traceAll_of_content_and_key (hcontent : SideAll SideContentRest)
    (hkey : SideAll RemainingKeyDemand) : TraceAll :=
  traceAll_of_origin_residual hcontent (fun input _ _ _ => indicator_frontier_origin_closed input) hkey

end L4YAML.Tests.Guards.PropertyDoubleOrigin
