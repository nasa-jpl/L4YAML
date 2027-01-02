module
public import L4YAML.Proofs.GrammarEquivalence.PropertySeqAtRoute
public import L4YAML.Proofs.GrammarEquivalence.TraceIndicatorRoute

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.PropertySeqAtRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.PropertyRouteCarrier

/-- A block-out park before its property. This is the native pendingMapValue /
block-out pendingKey continuation already present in the fold. -/
def OutPark (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_block sp_scan n ev_c ev,
    TSLYamlStream sp_start sc sp_block ev_c ev [] ∧ ScannerSurfCorr sc sp_scan ∧
      (∀ sp_mid ev_n, TBlockNode n .blockOut sp_scan sp_mid ev_n →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n)) ∧
      IndentFloor sc n ∧ NextIsSep sc

/-- A property run with the original block-out continuation retained. -/
def PropOutPark (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_block sp_scan sp_node sp_p n ev_c ev_o ev_p,
    TSLYamlStream sp_start sc sp_block ev_c (ev_o ++ ev_p) [] ∧
      ScannerSurfCorr sc sp_scan ∧ SSeparate n .flowOut sp_node sp_p ∧
      TCNsProperties n .flowOut sp_p sp_scan ev_p ∧
      (∀ sp_mid ev_n, TBlockNode n .blockOut sp_node sp_mid ev_n →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev_o ++ ev_n)) ∧
      IndentFloor sc n ∧ NextIsSep sc ∧ PropsShape sc sp_p sp_scan ev_p

private lemma property_floor {s s' : ScannerState} {c : Char} {n : Nat} (hc : c = '&' ∨ c = '!')
    (hpeek : s.peek? = some c) (hok : scanNextToken_dispatchContent s c = .ok s')
    (h_nic : s.needIndentCheck = false) (h_floor : n ≤ minContentIndentOf s) : IndentFloor s' n := by
  refine ⟨?_,by rw [minContentIndentOf_congr (dispatchContent_props_indents hc hok)]; exact h_floor⟩
  rcases hc with rfl | rfl
  · rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek hok).2]; exact h_nic
  · rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek hok).2]; exact h_nic

/-- The relevant property step really starts at its park's floor. No grammar
hypothesis is added; the white-run under-landing is excluded by the scanner's
right-of-level check. -/
lemma property_landing {sc p t : ScannerState} {c : Char} {n : Nat} {sp : SurfPos}
    (h0 : sc.flowLevel = 0) (hcol : 0 < sc.col) (hf : IndentFloor sc n)
    (hn : NextIsSep sc) (hcor : ScannerSurfCorr sc sp)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hc : ContentStep p t c) (hcr : c = '&' ∨ c = '!')
    (hr : p.currentIndent < (p.col : Int)) :
    ∃ sp_p, ScannerSurfCorr (adOf p) sp_p ∧ SSeparate n .flowOut sp sp_p ∧ n ≤ minContentIndentOf (adOf p) := by
  obtain ⟨sp_p,hcor_p,h_or⟩ := preprocess_some_separate_at_floor n sc sp p c hf hcor hp (GStar.nil _) (fun _ _ => hn.gate)
  have hcor_ad : ScannerSurfCorr (adOf p) sp_p := corr_of_allowDirectives_update hcor_p
  have hpeek : (adOf p).peek? = some c := by
    have h := preprocess_some_peek hp
    unfold adOf; split <;> exact h
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hfa : (adOf p).flowLevel = 0 := (adOf_flowLevel p).trans hpf
  have hd : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  rcases h_or with ⟨hsep | ⟨he,_,_⟩,hfl⟩ | ⟨sp_mid,hssl,hmc,hu,_,_,_⟩
  · refine ⟨sp_p,hcor_ad,hsep,?_⟩
    unfold adOf; split <;> exact hfl
  · exfalso
    have hz := hn.eps_col0 hcor hcor_ad hpeek (hfa.trans h0.symm) hd he.symm
    rw [hcor.col_eq] at hz
    omega
  · have h := underRun_col hf hcor hcor_p hssl hmc hu hp
      (by rcases hcr with rfl | rfl <;> decide) (.inl hcol)
    have hge := floor_of_right hp (notBoundary_of_col0 hc.not_boundary) hr
    omega

/-- A real `:` or `?` tail with an open level already supplies OutPark; this
is derived from the existing frame invariant, not an independently supplied
route. Both native parked constructors have the block-out continuation. -/
lemma outPark_of_frames_value {sp_start : SurfPos} {s : ScannerState}
    (T : TFrames0 sp_start s) (htop : 0 ≤ s.currentIndent)
    (last : ∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) : OutPark sp_start s := by
  obtain ⟨u,hu,hv⟩ := last
  have hnp : ¬ PropLast s := by
    rintro ⟨t,ht,h⟩
    rw [hu] at ht; cases ht
    rcases hv with h' | h' <;> simp [h',YamlToken.isNodeProperty] at h
  have hnn : ¬ NodeLast s := by
    rintro ⟨t,ht,h⟩
    rw [hu] at ht; cases ht
    rcases hv with h' | h' <;> simp [h',YamlToken.isNodeBody] at h
  have hnf : ¬ FinishedLast s := fun h => h.elim hnn (fun h => hnp h.1)
  have hnb : ¬ ∃ t, s.tokens.back? = some t ∧ t.val = .blockEntry := by
    rintro ⟨t,ht,h⟩
    rw [hu] at ht; cases ht
    rcases hv with h' | h' <;> simp [h'] at h
  obtain ⟨b,sp_block,sp_scan,ev_c,ev,p,hS,hP,hcorr,_,_,_,_,_⟩ := T
  cases hP with
  | noPending _ _ _ _ _ _ _ ht => omega
  | pendingDocEnd _ _ _ _ _ _ _ _ ht => omega
  | pendingDirective _ _ _ _ _ _ ht => omega
  | pendingDocStart _ _ _ _ _ _ _ _ _ ht => omega
  | pendingContent _ _ _ _ _ _ _ _ _ _ hl => exact (hnf hl).elim
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl => exact (hnp hl).elim
  | pendingBlock _ _ _ _ _ _ _ _ _ _ _ _ hd => exact (hnb (by obtain ⟨t,ht,hv,_⟩ := hd; exact ⟨t,ht,hv⟩)).elim
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ _ _ _ _ =>
    exact ⟨_,_,n+1,_,_,hS,hcorr,h_close,h_floor,h_next⟩
  | pendingKey _ _ n _ _ h_close h_floor h_next _ _ _ _ _ =>
    exact ⟨_,_,n+1,_,_,hS,hcorr,fun _ _ h => h_close _ _ (.node _ _ _ _ _ h),h_floor,h_next⟩
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ _ hl => exact (hnn hl).elim

/-- Birth of the missing carrier, for any input and either tag or anchor at a
block-out park. The route is the same route, merely transported through the
actual content step and its mark/level change. -/
lemma propOutPark_birth {sp_start : SurfPos} {sc p t : ScannerState} {c : Char}
    (P : OutPark sp_start sc) (h0 : sc.flowLevel = 0) (hcol : 0 < sc.col)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hok : scanNextToken sc = .ok (some t)) (hc : ContentStep p t c)
    (hcr : c = '&' ∨ c = '!') (hr : p.currentIndent < (p.col : Int)) : PropOutPark sp_start t := by
  obtain ⟨sp_block,sp_scan,n,ev_c,ev,hS,hcor,hroute,hfloor,hnext⟩ := P
  obtain ⟨sp_p,hcor_ad,hsep,hfl⟩ := property_landing h0 hcol hfloor hnext hcor hp hc hcr hr
  have hpeek : (adOf p).peek? = some c := by
    have h := preprocess_some_peek hp
    unfold adOf; split <;> exact h
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hfa : (adOf p).flowLevel = 0 := (adOf_flowLevel p).trans hpf
  have hd : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have h_nic : (adOf p).needIndentCheck = false := by
    have h_nic' := preprocess_nic_false_of_noflow sc p c hp (by unfold ScannerState.inFlow; rw [hpf]; rfl)
    unfold adOf; split <;> exact h_nic'
  obtain ⟨sp_a,arm⟩ := contentArm_of_dispatch (adOf p) sp_p c hcor_ad hpeek hc.2.1 (fun h => by omega) hd
  have hcorr_a := ContentArm_corr arm
  obtain ⟨ev_p,hpush,hdisj⟩ := accum_step_content_trace_out arm hcor_ad hpeek hfa hd
  have htokeq : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hS' : TSLYamlStream sp_start t sp_block ev_c (ev++ev_p) [] := by
    refine ⟨hS.stream,?_⟩
    rw [hpush.goOut_at [],htokeq,preprocess_goOut hp,hS.events]; simp
  have hroute' : ∀ sp_mid ev_n, TBlockNode n .blockOut sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream sp_start t) (pendLevels t) sp_mid (ev_c++ev++ev_n) := by
    intro sp_mid ev_n hn
    exact ((hroute _ _ hn).ride (hc.marksLe hp) (levelsOf_content_of_right hp hc hr)).imp
      (fun e ev' h hd' => h (docFree_back hcor hok hp hc.not_boundary e hd'))
  have hf' := property_floor hcr hpeek hd h_nic hfl
  rcases hdisj with ⟨_,_,_,_,_,hv⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨ha,haProp,hnext'⟩ | ⟨ht,htProp,hnext'⟩ | ⟨hn,_⟩
  · exact (hcr.elim hv.1 hv.2.1).elim
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · refine ⟨sp_block,sp_a,sp_scan,sp_p,n,ev_c,ev,ev_p,hS',hcorr_a,hsep,?_,hroute',hf',hnext',?_⟩
    · simpa using TCNsProperties.anchorFirst sp_p sp_a sp_a ev_p [] haProp (TOpt.none _)
    · exact .inl ⟨haProp,anchorLast_of_anchor (ha ▸ hd)⟩
  · refine ⟨sp_block,sp_a,sp_scan,sp_p,n,ev_c,ev,ev_p,hS',hcorr_a,hsep,?_,hroute',hf',hnext',?_⟩
    · simpa using TCNsProperties.tagFirst sp_p sp_a sp_a ev_p [] htProp (TOpt.none _)
    · exact .inr (.inl ⟨htProp,tagLast_of_tag (ht ▸ hd)⟩)
  · rcases hcr with rfl | rfl <;> cases hn

private lemma anchor_tag_disjoint {s : ScannerState} (ha : AnchorLast s) (ht : TagLast s) : False := by
  obtain ⟨a,ha,hav⟩ := ha
  obtain ⟨b,hb,hbv⟩ := ht
  rw [ha] at hb
  have e := Option.some.inj hb
  subst e
  cases h : a.val <;> simp_all [YamlToken.isAnchorProperty,YamlToken.isTagProperty]

/-- Preserve the route across the other kind of property in the same legal run.
This carries the original block-out continuation without adding a history index. -/
lemma propOutPark_more {sp_start : SurfPos} {sc p t : ScannerState} {c : Char}
    (P : PropOutPark sp_start sc) (h0 : sc.flowLevel = 0) (hcol : 0 < sc.col)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hok : scanNextToken sc = .ok (some t)) (hc : ContentStep p t c)
    (h_other : (c = '!' ∧ AnchorLast sc) ∨ (c = '&' ∧ TagLast sc))
    (h_notfull : ¬ PropFull sc) (hr : p.currentIndent < (p.col : Int)) : PropOutPark sp_start t := by
  obtain ⟨sp_block,sp_scan,sp_node,sp_p,n,ev_c,ev_o,ev_p,hS,hcor,hsep,hprops,hroute,hfloor,hnext,hshape⟩ := P
  have hcr : c = '&' ∨ c = '!' := h_other.elim (fun h => .inr h.1) (fun h => .inl h.1)
  have h_one : (c = '!' ∧ TCNsAnchorProperty sp_p sp_scan ev_p) ∨
      (c = '&' ∧ TCNsTagProperty sp_p sp_scan ev_p) := by
    rcases hshape with ⟨hprop,ha⟩ | ⟨hprop,ht⟩ | hf
    · rcases h_other with ⟨hc,_⟩ | ⟨_,ht⟩
      · exact .inl ⟨hc,hprop⟩
      · exact (anchor_tag_disjoint ha ht).elim
    · rcases h_other with ⟨_,ha⟩ | ⟨hc,_⟩
      · exact (anchor_tag_disjoint ha ht).elim
      · exact .inr ⟨hc,hprop⟩
    · exact (h_notfull hf).elim
  have hpl : PropLast sc := by
    rcases hshape with ⟨_,ha⟩ | ⟨_,ht⟩ | hf
    · obtain ⟨u,hu,hv⟩ := ha
      exact ⟨u,hu,by cases h : u.val <;> simp_all [YamlToken.isNodeProperty,YamlToken.isAnchorProperty,YamlToken.isTagProperty]⟩
    · obtain ⟨u,hu,hv⟩ := ht
      exact ⟨u,hu,by cases h : u.val <;> simp_all [YamlToken.isNodeProperty,YamlToken.isAnchorProperty,YamlToken.isTagProperty]⟩
    · exact (h_notfull hf).elim
  obtain ⟨sp_prep,hcorr_ad,hsepNew,hfl⟩ := property_landing h0 hcol hfloor hnext hcor hp hc hcr hr
  have hpeek : (adOf p).peek? = some c := by
    have h := preprocess_some_peek hp
    unfold adOf; split <;> exact h
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hfa : (adOf p).flowLevel = 0 := (adOf_flowLevel p).trans hpf
  have hd : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have h_nic : (adOf p).needIndentCheck = false := by
    have h_nic' := preprocess_nic_false_of_noflow sc p c hp (by unfold ScannerState.inFlow; rw [hpf]; rfl)
    unfold adOf; split <;> exact h_nic'
  obtain ⟨sp_a,arm⟩ := contentArm_of_dispatch (adOf p) sp_prep c hcorr_ad hpeek hc.2.1 (fun h => by omega) hd
  have hcorr_a := ContentArm_corr arm
  obtain ⟨ev_n,hpush,hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek hfa hd
  have htokeq : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hS' : TSLYamlStream sp_start t sp_block ev_c (ev_o++(ev_p++ev_n)) [] := by
    refine ⟨hS.stream,?_⟩
    rw [hpush.goOut_at [],htokeq,preprocess_goOut hp,hS.events]; simp [List.append_assoc]
  have hroute' : ∀ sp_mid ev_n', TBlockNode n .blockOut sp_node sp_mid ev_n' →
      TResumeFrames (TDocStream sp_start t) (pendLevels t) sp_mid (ev_c++ev_o++ev_n') := by
    intro sp_mid ev_n' hn
    exact ((hroute _ _ hn).ride (hc.marksLe hp) (levelsOf_content_of_right hp hc hr)).imp
      (fun e ev' h hd' => h (docFree_back hcor hok hp hc.not_boundary e hd'))
  have h_ind : p.indents = sc.indents := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
  have hfull := propFull_of_prop hpl hp h_ind htokeq hd hcr
  have common : TCNsProperties n .flowOut sp_p sp_a (ev_p++ev_n) → NextIsSep t → PropOutPark sp_start t := fun hprops' hnext' =>
    ⟨sp_block,sp_a,sp_node,sp_p,n,ev_c,ev_o,ev_p++ev_n,hS',hcorr_a,hsep,hprops',hroute',
      property_floor hcr hpeek hd h_nic hfl,hnext',.inr (.inr hfull)⟩
  rcases hdisj with ⟨_,_,_,_,_,hv⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨ha,haProp,hnext'⟩ | ⟨ht,htProp,hnext'⟩ | ⟨hn,_⟩
  · exact (hcr.elim hv.1 hv.2.1).elim
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · rcases h_one with ⟨h,_⟩ | ⟨_,htag⟩
    · rw [ha] at h; cases h
    · apply common _ hnext'
      simpa using TCNsProperties.tagFirst sp_p sp_scan sp_a ev_p ([]++ev_n) htag
        (TOpt.some _ _ _ (TSeq.mk sp_scan sp_prep sp_a [] ev_n ⟨hsepNew,rfl⟩ haProp))
  · rcases h_one with ⟨_,hanc⟩ | ⟨h,_⟩
    · apply common _ hnext'
      simpa using TCNsProperties.anchorFirst sp_p sp_scan sp_a ev_p ([]++ev_n) hanc
        (TOpt.some _ _ _ (TSeq.mk sp_scan sp_prep sp_a [] ev_n ⟨hsepNew,rfl⟩ htProp))
    · rw [ht] at h; cases h
  · rcases hcr with rfl | rfl <;> cases hn

/-- The universal consumer: the retained block-out route pays the actual
same-indent property sequence at any reachable left `-`; no refutation
or extra acceptance test is needed. -/
lemma propOutPark_seqAt {input : String} {s p t : ScannerState}
    (P : PropOutPark ⟨input.toList,0⟩ s)
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hle : (p.col : Int) ≤ p.currentIndent)
    (h_keep : s.currentIndent ≤ p.currentIndent) {ks : List FrameLevel}
    (h_top : levelsOf p = FrameLevel.map p.col :: ks) : TFrames0At ⟨input.toList,0⟩ s t := by
  obtain ⟨sp_block,sp_scan,sp_node,sp_p,n,ev_c,ev_o,ev_p,hS,hcorr,hsep,hprops,hroute,hfloor,hnext,_⟩ := P
  have b := bundle_of_prefix path
  exact (seqAtOpen_of_props hS hcorr h0 b.base b.mono hp hi hle h_keep h_top hsep hprops hroute hfloor hnext).resolve_right
    (fun ⟨_,hcor,hws,hnz⟩ => left_indicator_no_stay path h0 hp hi (.inl rfl) hle ⟨_,_,hcorr,hcor,hws,hnz⟩)

/-- The exact property-run producer path: the fold's real frame invariant at
birth, then any sequence of successful legal other-kind property steps. The
latter are on the scanner's actual path, and require no new frame assumption. -/
inductive PropertyOutPath (input : String) : ScannerState → Prop where
  | first {s p t c} : ScanPrefix input s → TFrames0 ⟨input.toList,0⟩ s → s.flowLevel = 0 →
      0 < s.col → 0 ≤ s.currentIndent →
      (∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → (c = '&' ∨ c = '!') → p.currentIndent < (p.col : Int) →
      PropertyOutPath input t
  | more {s p t c} : PropertyOutPath input s → s.flowLevel = 0 → 0 < s.col →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → ((c = '!' ∧ AnchorLast s) ∨ (c = '&' ∧ TagLast s)) →
      ¬ PropFull s → p.currentIndent < (p.col : Int) → PropertyOutPath input t




end L4YAML.Tests.Guards.PropertyRouteCarrier
