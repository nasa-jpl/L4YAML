module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowDanglingPark
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyRunReceipt
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepWalk

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarPropertyHistory L4YAML.Tests.Guards.GrammarPropertyRunReceipt
open L4YAML.Tests.Guards.GrammarEntryLineHistory L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.GrammarBlockPropertyHistory
open L4YAML.Tests.Guards.GrammarDanglingTail
open L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarLineStamp L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
namespace L4YAML.Tests.Guards.GrammarDanglingSource

def NoProp (s : ScannerState) : Prop :=
  ∀ j, prevRealIdx? s.tokens s.tokens.size=some j → s.tokens[j]!.val.isNodeProperty=false

lemma no_prop_ad {s : ScannerState} (h : NoProp s) : NoProp (adOf s) := by
  unfold adOf; split <;> exact h

lemma armed_no_prop {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (ha : s.simpleKeyAllowed=true) :
    NoProp p := by
  intro j hj
  by_cases hprop : p.tokens[j]!.val.isNodeProperty=true
  · have hlt := prevRealIdx?_lt hj
    have hget : p.tokens[j]?=some p.tokens[j]! := by rw [Array.getElem?_eq_getElem hlt,getElem!_pos p.tokens j hlt]
    have hlast := prepared_last_property path hp hget hprop
      (fun k hk hks => beq_iff_eq.mp (prevRealIdx?_gap hj k hk hks))
    have hfalse := (prop_last path hlast hprop).2
    rw [ha] at hfalse; contradiction
  · cases he : p.tokens[j]!.val.isNodeProperty <;> simp_all

lemma first_property_full_receipt {i : String} {u s : ScannerState} {a r q : SurfPos} {c : Char}
    (path : ScanPrefix i u) (hseg : Segment u s) (hal : skipSep a=skipSep (surf i u))
    (hend : skipSep r=skipSep q) (hq : skipSep q=skipSep (surf i s))
    (hg : FirstProperty a r c)
    (hclear : ∀ p, scanNextToken_preprocess u=.ok (some (p,c)) → ScannerSurfCorr p a → NoProp p) :
    ∃ base v, NoProp base ∧ s.tokens=base.tokens.push v ∧ v.val≠.placeholder ∧
      v.pos.line=base.line ∧ (c='&' → v.val.isAnchorProperty=true) ∧ (c='!' → v.val.isTagProperty=true) := by
  cases hseg with
  | nil =>
    have hlt : (skipSep r).chars.length<(skipSep a).chars.length := by
      cases hg with
      | anchor h => exact anchor_source_progress h
      | tag h ht => exact tag_source_progress h ht
    rw [hend,hq,hal] at hlt
    omega
  | cons hs htail =>
    cases hg with
    | anchor h =>
      have hstop : skipSep a=a := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      obtain ⟨p,d,hp,hcorr,hhead⟩ := prepared_boundary path hs hal hstop
      have hh : a.chars.head?=some '&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      have he := Option.some.inj (hhead.symm.trans hh)
      subst d
      have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
      have hpk : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨hct,_,_⟩ := native_anchor_span (ad_corr hcorr) hpk h hd
      have hpath := ScanPrefix.step path hs
      have hsuf := surf_of_corr (prefix_input hpath) hct
      have hsame := segment_same_landing_eq hpath htail (by rw [hsuf]; exact hend.trans hq)
      subst s
      obtain ⟨name,ht⟩ := dispatchContent_anchor_tokens hd
      exact ⟨adOf p,_,no_prop_ad (hclear p hp hcorr),ht,by simp,rfl,by simp [YamlToken.isAnchorProperty],by simp⟩
    | tag h hstop' =>
      have hstop : skipSep a=a := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      obtain ⟨p,d,hp,hcorr,hhead⟩ := prepared_boundary path hs hal hstop
      have hh : a.chars.head?=some '!' := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      have he := Option.some.inj (hhead.symm.trans hh)
      subst d
      have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
      have hpk : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨hct,_,_⟩ := native_tag_span (ad_corr hcorr) hpk h hstop' hd
      have hpath := ScanPrefix.step path hs
      have hsuf := surf_of_corr (prefix_input hpath) hct
      have hsame := segment_same_landing_eq hpath htail (by rw [hsuf]; exact hend.trans hq)
      subst s
      obtain ⟨handle,suffix,ht⟩ := dispatchContent_tag_tokens hd
      exact ⟨adOf p,_,no_prop_ad (hclear p hp hcorr),ht,by simp,rfl,by simp,by simp [YamlToken.isTagProperty]⟩


lemma flags_preprocess {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    propsBlockScanLoop p.tokens p.tokens.size=propsBlockScanLoop s.tokens s.tokens.size ∨
      propsBlockScanLoop p.tokens p.tokens.size=(false,false,none) := by
  by_cases hi : p.indents=s.indents
  · left
    rcases preprocess_tokens_of_indents_eq hp hi with he|⟨v,hv,he⟩
    · rw [he]
    · rw [he,Array.size_push,propsBlockScanLoop_succ,push_getElem!_top,hv]
      simp only [beq_self_eq_true,↓reduceIte]
      rw [propsBlockScanLoop_congr_below ((s.tokens.push v).size) (fun j hj => push_getElem!_below j hj)]
      rw [Array.size_push,propsBlockScanLoop_succ,push_getElem!_top,hv]
      simp only [beq_self_eq_true,↓reduceIte]
      exact propsBlockScanLoop_congr_below s.tokens.size (fun j hj => push_getElem!_below j hj)
  · exact .inr (props_clear_of_nonprop (preprocess_pop_pred_nonprop hp hi))

lemma one_prop_flags {base s : ScannerState} {v : GrammarDanglingTail.PT}
    (h : NoProp base) (hs : s.tokens=base.tokens.push v)
    (hv : v.val.isNodeProperty=true) :
    propsBlockScanLoop s.tokens s.tokens.size=(v.val.isAnchorProperty,v.val.isTagProperty,none) := by
  rw [hs,Array.size_push,propsBlockScanLoop_succ,push_getElem!_top]
  have he := propsBlockScanLoop_congr_below base.tokens.size (fun j hj => push_getElem!_below (p:=v) j hj)
  rw [he,props_clear_of_nonprop h]
  have hn := not_placeholder_of_isNodeProperty hv
  simp [hn,hv]

open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarBlockOwnerNative

lemma property_lead_flags {i : String} {s p : ScannerState} {A : Warrant} {o : Owner} {b q : SurfPos} {c d : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,d)))
    (hb : AtBoundary i s A q) (ha : A o) (henv : WindowEnv i b A) (hl : PropertyLead o q c) :
    (c='&' → (propsBlockScanLoop p.tokens p.tokens.size).1=false) ∧
    (c='!' → (propsBlockScanLoop p.tokens p.tokens.size).2.1=false) := by
  cases hl with
  | first hf =>
    have hn := armed_no_prop path hp (owner_start_armed hb ha henv hf)
    simp [props_clear_of_nonprop hn]
  | afterTag hf hg ht he _ =>
    obtain ⟨u,hu,hseg,hal,harmed⟩ := owner_first_state hb ha henv hf
    obtain ⟨base,v,hclear,hpush,hv,hvl,_,htag⟩ := first_property_full_receipt hu hseg hal he hb.aligned (.tag hg ht)
      (fun p hp _ => armed_no_prop hu hp harmed)
    have htag' := htag rfl
    have hkind : v.val.isAnchorProperty=false := by cases hv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isAnchorProperty]
    have hprop : v.val.isNodeProperty=true := by cases hv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isNodeProperty]
    have he := one_prop_flags hclear hpush hprop
    rcases flags_preprocess hp with h|h <;> simp [h,he,hkind]
  | afterAnchor hf hg he _ =>
    obtain ⟨u,hu,hseg,hal,harmed⟩ := owner_first_state hb ha henv hf
    obtain ⟨base,v,hclear,hpush,hv,hvl,hanchor,_⟩ := first_property_full_receipt hu hseg hal he hb.aligned (.anchor hg)
      (fun p hp _ => armed_no_prop hu hp harmed)
    have ha' := hanchor rfl
    have hkind : v.val.isTagProperty=false := by cases hv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isAnchorProperty]
    have hprop : v.val.isNodeProperty=true := by cases hv : v.val <;> simp_all [YamlToken.isAnchorProperty,YamlToken.isNodeProperty]
    have he := one_prop_flags hclear hpush hprop
    rcases flags_preprocess hp with h|h <;> simp [h,he,hkind]

end L4YAML.Tests.Guards.GrammarDanglingSource
