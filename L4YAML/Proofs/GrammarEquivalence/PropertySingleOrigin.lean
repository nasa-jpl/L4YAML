module
public import L4YAML.Proofs.GrammarEquivalence.IndicatorKindClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Tests.Guards.PropertyOriginFold
open L4YAML.Tests.Guards.IndicatorKindClosure
namespace L4YAML.Tests.Guards.PropertySingleOrigin
set_option maxHeartbeats 4000000

/-- The actual property's run consists of one property iff the scanner's
uncapped physical last index is also its property-run start. -/
def SinglePropertyTail (s : ScannerState) : Prop :=
  propsRunStart s.tokens s.tokens.size = s.tokens.size - 1

/-- A new property at an open map column cannot be the sole property of a
nondangling run. The scanner's own run-start check supplies the strict floor. -/
lemma single_property_origin_of_clear {input : String} {sc : ScannerState} {n : Nat} {ks : List FrameLevel}
    (pathsc : ScanPrefix input sc) (h0sc : sc.flowLevel = 0) (hdp : sc.directivesPresent = false)
    (hlevsc : levelsOf sc = FrameLevel.map n :: ks)
    (hnd : danglingNodePos? sc = none) (hface : SlotFace sc.tokens)
    (hpl : PropLast sc) (hsingle : SinglePropertyTail sc) :
    PropertyOrigin input sc := by
  have hnfsc : sc.inFlow = false := by unfold ScannerState.inFlow; rw [h0sc]; rfl
  obtain ⟨i,hr,hprop⟩ := hpl.top (lastReal_of_prefix pathsc hdp)
  have hstart := runStart_off_stack_of_dangling_none hnfsc hr hprop hnd
  obtain ⟨prev,q,c,path,h0,hq,hok,hcs,hc⟩ := property_step_of_prefix pathsc h0sc hdp hpl
  obtain ⟨tok,htok,hpush⟩ := dispatchContent_tokens_push_prop hcs.2.2 hc
  have hadd : (adOf q).indents = q.indents := by unfold adOf; split <;> rfl
  have hadt : (adOf q).tokens = q.tokens := by unfold adOf; split <;> rfl
  have hadcol : (adOf q).col = q.col := by unfold adOf; split <;> rfl
  have hindq : sc.indents = q.indents :=
    (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcs.2.2).trans hadd
  have hnfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have floorq := L4YAML.Proofs.ColFloor.preprocessFloor (bundle_of_prefix path).cf
    (bundle_of_prefix path).base q c hq hnfq
  have hright : q.currentIndent < (q.col : Int) := by
    apply Classical.byContradiction
    intro he
    have heq : q.currentIndent = (q.col : Int) := by omega
    have hon := landing_on_stack_of_floor_eq heq
    rw [hsingle,hpush,Array.size_push,Nat.add_sub_cancel,push_getElem!_top,hindq] at hstart
    change (q.indents.any fun e => e.column == ((adOf q).col : Int)) = false at hstart
    rw [hadcol,hon] at hstart
    cases hstart
  have hkeep : q.indents = prev.indents := by
    rcases preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hcs.not_boundary) hq with h | h
    · exact h
    · omega
  have hlevprev : levelsOf prev = FrameLevel.map n :: ks := by
    rw [← levelsOf_content_of_right hq hcs hright]
    exact hlevsc
  have hprevw := levelsOf_head_width (bundle_of_prefix path).base (bundle_of_prefix path).mono hlevprev
  have hprevtop : 0 ≤ prev.currentIndent := by simp at hprevw; omega
  have hslot : OfferPred q.tokens := by
    have hsz : 0 < sc.tokens.size := by rw [hpush,Array.size_push]; omega
    rcases hface with he | ⟨j,hj,ho⟩
    · rw [hsingle] at he; omega
    · rw [hsingle,hpush,Array.size_push,Nat.add_sub_cancel] at hj
      rw [prevRealIdx?_push _ (Nat.le_refl _),hadt] at hj
      have hjlt := prevRealIdx?_lt hj
      rw [hpush,push_getElem!_below _ (by rw [hadt]; exact hjlt),hadt] at ho
      exact ⟨j,hj,ho⟩
  have hoff : OfferPred prev.tokens := by
    obtain ⟨j,hj,ho⟩ := hslot
    rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
    · rw [he] at hj ho
      exact ⟨j,hj,ho⟩
    · rw [he,prevRealIdx?_push_placeholder_top ha,prevRealIdx?_push_placeholder_top ha] at hj
      have hjlt := prevRealIdx?_lt hj
      rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hjlt] at ho
      exact ⟨j,hj,ho⟩
  have hdpPrev : prev.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hq]
    exact hcs.1
  have hreal := lastReal_of_prefix path hdpPrev
  obtain ⟨j,hj,ho⟩ := hoff
  rw [lastTokenReal_prevRealIdx hreal] at hj
  obtain rfl := Option.some.inj hj
  let u := prev.tokens[prev.tokens.size - 1]!
  have hu : prev.tokens.back? = some u := by
    dsimp [u]
    have hsz : prev.tokens.size - 1 < prev.tokens.size := by have := hreal.1; omega
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem hsz]
    exact congrArg some (getElem!_pos prev.tokens _ hsz).symm
  have huv : u.val.offersNodeSlot = true := ho
  have hn : ¬ NodeLast prev := by
    rintro ⟨v,hv,hkind⟩
    rw [hu] at hv; obtain rfl := Option.some.inj hv
    rcases hkind with h | h | h <;> cases hv : u.val <;> simp_all [YamlToken.isNodeBody,YamlToken.offersNodeSlot]
  have hnp : ¬ PropLast prev := by
    rintro ⟨v,hv,hkind⟩
    rw [hu] at hv; obtain rfl := Option.some.inj hv
    exact Bool.noConfusion ((offersNodeSlot_not_isNodeProperty huv).symm.trans hkind)
  obtain ⟨v,hv,hvkind⟩ := last_block_indicator_at_open_level path h0 hdpPrev hprevtop hn hnp
  rw [hu] at hv
  obtain rfl := Option.some.inj hv
  have hwhere := L4YAML.Proofs.StepFacts.behind_of_prefix path
  have hbi : L4YAML.Proofs.StepFacts.blockInd u.val = true := by
    rcases hvkind with h | h | h <;> rw [h] <;> rfl
  have hwd : L4YAML.Proofs.StepFacts.indicator u.val = some 1 := by
    rcases hvkind with h | h | h <;> rw [h] <;> rfl
  have hcol := (hwhere.1 u (by rw [hu]; simp) 1 (by rw [hwd]; simp)).2.2
  have hprevcol : 0 < prev.col := by omega
  have hlast : u.val = .value ∨ u.val = .key := by
    rcases hvkind with h | h | h
    · exfalso
      have ht := (L4YAML.Proofs.StepFacts.atIndent_of_prefix path) h0 u (by rw [hu]; simp) hbi
      have huc : (u.pos.col : Int) = prev.currentIndent := ht.2.2 (by rw [h]; decide)
      have hwalk := walk_of_dash_last hu h rfl
      have hwalk' : sameIndentSequenceOpen prev.tokens prev.currentIndent = true := by
        rw [← huc]; exact hwalk
      have hs := levelsOf_head_seq hlevprev hwalk'
      cases hs
    · exact .inr h
    · exact .inl h
  exact .first path h0 hprevcol hprevtop ⟨u,hu,hlast⟩ hq hok hcs hc hright

lemma single_property_origin {input : String} {sc p t : ScannerState}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt sc p '-') (hpl : PropLast sc)
    (hsingle : SinglePropertyTail sc) :
    PropertyOrigin input sc := by
  obtain ⟨hnd,hind,_,hface⟩ := seqAt_property_clear B hp hi hseq hpl
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨_,_,ks,hlev⟩ := hseq
  have he := levelsOf_congr hind (fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hp)
  exact single_property_origin_of_clear B.2.2.1 B.2.1 hdp (he.symm.trans hlev) hnd hface hpl hsingle

end L4YAML.Tests.Guards.PropertySingleOrigin
