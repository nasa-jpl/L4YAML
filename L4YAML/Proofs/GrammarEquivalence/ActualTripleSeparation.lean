module
public import L4YAML.Proofs.GrammarEquivalence.ActualAliasSeparation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.ActualPropertyFrontier
open L4YAML.Tests.Guards.RawAliasOrigin
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.PendingKeySound
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.PropertyReservation
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.RootPropertyRun
open L4YAML.Tests.Guards.ActualAliasSeparation
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.RootSavedGap
open L4YAML.Tests.Guards.AllBlockTop
namespace L4YAML.Tests.Guards.ActualTripleSeparation
set_option maxHeartbeats 4000000

lemma tail_prepend {s t end_ : ScannerState} (h : scanNextToken s = .ok (some t))
    (ht : Tail t end_) : Tail s end_ := by
  induction ht with
  | refl => exact .step .refl h
  | step _ hs ih => exact .step ih hs

lemma property_keeps_key {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) (hc : c = '&' ∨ c = '!') :
    q.simpleKey = p.simpleKey ∧ q.simpleKeyAllowed = false := by
  have had : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  rcases hc with rfl | rfl
  · obtain ⟨he,ha⟩ := dispatchContent_anchor_simpleKey h; exact ⟨he.trans had,ha⟩
  · obtain ⟨he,ha⟩ := dispatchContent_tag_simpleKey h; exact ⟨he.trans had,ha⟩

lemma property_line_eq {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : c = '&' ∨ c = '!') (h : scanNextToken_dispatchContent (adOf p) c = .ok q) :
    q.line = p.line := by
  have hpk : (adOf p).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hpre
  have had : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  rcases hc with rfl | rfl
  · exact (dispatchContent_anchor_line_nic hpk h).1.trans had
  · exact (dispatchContent_tag_line_nic hpk h).1.trans had

lemma property_directives_false {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) : p.directivesPresent = false := by
  have had : q.allowDirectives = false := by
    rw [dispatchContent_preserves_allowDirectives _ _ _ h]
    unfold adOf; split
    · rfl
    · rename_i he; simpa using he
  have hdp : q.directivesPresent = false := by
    have hh := (dirInv_of_prefix (.step path hstep)).2.dpAD
    cases he : q.directivesPresent
    · rfl
    · rw [had] at hh; cases hh he
  have he := dispatchContent_preserves_directivesPresent _ _ _ h
  rw [hdp] at he
  unfold adOf at he; split at he <;> exact he.symm

/-- A line crossing before a real property installs a fresh reservation
within the preceding raw adjacency gap. On that later line no explicit
key marker already owns the reservation. -/
lemma crossed_property_gap {input : String} {raw : Array PT} {s p q : ScannerState} {c : Char}
    {j k : Nat} (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hc : c = '&' ∨ c = '!')
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) (hsf : s.inFlow = false)
    (hline : s.line < p.line) (hjs : s.tokens.size = j+1) (hkp : k = p.tokens.size)
    (hgap : Gap raw j k) :
    q.simpleKey.possible = true ∧ NoMarkAt q q.simpleKey.pos.line ∧
      raw[q.simpleKey.tokenIndex+1]!.val = .placeholder := by
  have hf : p.inFlow = false := by unfold ScannerState.inFlow at hsf ⊢; rwa [preprocess_preserves_flowLevel _ _ _ hpre]
  have hpa := preprocess_armed_later hpre hsf hline
  obtain ⟨E,hT,hE,hposs,hidx,hpos⟩ := fresh_block_slots hpre hf hpa
  have hlen := congrArg List.length hT
  simp at hlen
  have hkey := property_keeps_key h hc
  have hmark : NoMarkAt q p.line := (no_future_mark path hline).transport
    (step_no_block_key_marks path hstep hpre (by intro _; rcases hc with rfl | rfl <;> decide))
  refine ⟨by rwa [hkey.1],by rw [hkey.1,hpos]; exact hmark,?_⟩
  rw [hkey.1]
  exact hgap.2 _ (by omega) (by omega)

/-- The full immediate-property run on the current line necessarily
fires one of the actual property's guards. -/
lemma same_line_three_refuted {p q : ScannerState} {c : Char} {j l : Nat}
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) (hc : c = '&' ∨ c = '!')
    (hp : prevRealIdx? p.tokens p.tokens.size = some l)
    (hl : prevRealIdx? p.tokens l = some j)
    (hjprop : p.tokens[j]!.val.isNodeProperty = true) (hlprop : p.tokens[l]!.val.isNodeProperty = true)
    (hjline : p.tokens[j]!.pos.line = p.line) (hlline : p.tokens[l]!.pos.line = p.line) : False := by
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadl : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hfull : propertyRunFull (adOf p) = true := by
    unfold propertyRunFull
    rw [hadt,hp]
    simp only []
    rw [hl]
    simp only []
    rw [hjprop,hlprop,hadl,hjline,hlline]
    simp
  rcases hc with rfl | rfl
  · rw [propertyRunFull_false_of_anchor_dispatch h] at hfull; cases hfull
  · rw [propertyRunFull_false_of_tag_dispatch h] at hfull; cases hfull

lemma raw_no_triple {input : String} {raw : Array PT}
    (hraw : scan input = .ok raw) {j l k : Nat}
    (hj : j < raw.size) (hl : l < raw.size) (hk : k < raw.size)
    (hjl : Gap raw j l) (hlk : Gap raw l k)
    (hpj : raw[j].val.isNodeProperty = true)
    (hpl : raw[l].val.isNodeProperty = true)
    (hpk : raw[k].val.isNodeProperty = true)
    (hf : flowNesting raw k = 0) : False := by
  obtain ⟨s,p,q,c,end_,path,step,hpre,hc,hdis,hsize,hget,hpos,hps,hpf,htail,hpref⟩ :=
    block_property_origin hraw hk hpk hf
  have hqpath : ScanPrefix input q := .step path step
  have hslots := slots_trans (tail_slots hqpath htail).2 (prefix_slots hpref)
  have hdepth := depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref)
  have hpark := property_park_actual path step hpre hpf hc hdis
  have hpslots := exact_slots_at_property path step hpre htail hpref
  have hjp : j < p.tokens.size := by have := hjl.1; have := hlk.1; omega
  have hlp : l < p.tokens.size := by have := hlk.1; omega
  have hej := property_exact_back hpslots hjp hj hpj
  have hel := property_exact_back hpslots hlp hl hpl
  have hpropJ : p.tokens[j]!.val.isNodeProperty = true := by rw [getElem!_pos p.tokens _ hjp,hej]; exact hpj
  have hpropL : p.tokens[l]!.val.isNodeProperty = true := by rw [getElem!_pos p.tokens _ hlp,hel]; exact hpl
  have hpPrev : prevRealIdx? p.tokens p.tokens.size = some l := by
    apply prevReal_of_gap hlp (by intro he; rw [he] at hpropL; cases hpropL)
    intro r h1 h2
    exact exact_gap_placeholder hpslots hlk (by omega) r h1 (by omega)
  have hlPrev : prevRealIdx? p.tokens l = some j := by
    apply prevReal_of_gap hjl.1 (by intro he; rw [he] at hpropJ; cases hpropJ)
    exact exact_gap_placeholder hpslots hjl (by omega)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hpropJa : (adOf p).tokens[j]!.val.isNodeProperty = true := by rwa [hadtok]
  have hpropLa : (adOf p).tokens[l]!.val.isNodeProperty = true := by rwa [hadtok]
  have hpPreva : prevRealIdx? (adOf p).tokens (adOf p).tokens.size = some l := by rwa [hadtok]
  have hlPreva : prevRealIdx? (adOf p).tokens l = some j := by rwa [hadtok]
  obtain ⟨t,ht,hpush⟩ := dispatchContent_tokens_push_prop hdis hc
  have hrun := trailingNodeRun?_dispatch_prop_onProp hdis hc hpPreva hpropLa
  have hst : q.tokens[l]!.val.isNodeProperty = true := by
    rw [hpush,push_getElem!_below _ (prevRealIdx?_lt hpPreva)]
    exact hpropLa
  have hx : crossedPropsExcessPos? q.tokens ≠ none := by
    rw [hpush]
    exact crossedPropsExcessPos?_push_prop_three ht hpPreva hpropLa hlPreva hpropJa
  have hdang := danglingNodePos?_ne_none_of_crossed hpark.1 hrun hst hx
  have hdp := property_directives_false path step hdis
  have hds : s.directivesPresent = false := by rwa [←preprocess_preserves_directivesPresent s p c hpre]
  have hflP : s.flowLevel = 0 := by
    have hfl := preprocess_preserves_flowLevel s p c hpre
    have hpf' : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hpf
    omega
  have hsf : s.inFlow = false := by simp [ScannerState.inFlow,hflP]
  obtain ⟨hls,hplast,hprevS,hprevP⟩ := property_prev_exact path hpre step htail hpref hl hps.symm hlk hpl hdp
  have hlinege := preprocess_line_ge hpre
  have hkinfo : q.simpleKey.possible = true ∧ NoMarkAt q q.simpleKey.pos.line ∧ raw[q.simpleKey.tokenIndex+1]!.val = .placeholder := by
    by_cases hcross : s.line < p.line
    · exact crossed_property_gap path hpre step hc hdis hsf hcross hls hps.symm hlk
    · have he : p.line = s.line := by omega
      obtain ⟨prev,pp,c',path',hf',hp',step',hcontent,hprop⟩ := property_step_of_prefix path hflP hds hplast
      have hp2 : pp.inFlow = false := by
        have hflow := preprocess_preserves_flowLevel prev pp c' hp'
        simp [ScannerState.inFlow,hflow,hf']
      have hsline := property_line_eq hp' hprop hcontent.2.2
      have hprevf : prev.inFlow = false := by simp [ScannerState.inFlow,hf']
      have hpreline := preprocess_line_ge hp'
      have hps' : l = pp.tokens.size := by
        obtain ⟨a,ha,hpush'⟩ := dispatchContent_tokens_push_prop hcontent.2.2 hprop
        have hadt' : (adOf pp).tokens = pp.tokens := by unfold adOf; split <;> rfl
        rw [hadt'] at hpush'
        rw [hpush',Array.size_push] at hls; omega
      have htail' : Tail s end_ := tail_prepend step htail
      have hdp' := property_directives_false path' step' hcontent.2.2
      obtain ⟨hjs,hpl',hprevS',hprevP'⟩ := property_prev_exact path' hp' step' htail' hpref hj hps' hjl hpj hdp'
      by_cases hcross' : prev.line < pp.line
      · obtain ⟨hkey,hmark,hgap⟩ := crossed_property_gap path' hp' step' hprop hcontent.2.2 hprevf hcross' hjs hps' hjl
        have hsk := property_keeps_key hcontent.2.2 hprop
        have hpreKey := (preprocess_of_line_eq hpre he).2 hsk.2
        have hqkey := (property_keeps_key hdis hc).1.trans hpreKey
        have hmarkq := hmark.transport (step_no_block_key_marks path step hpre (by intro _; rcases hc with rfl | rfl <;> decide))
        rw [←hqkey] at hkey hgap
        exact ⟨hkey,by rw [hqkey]; exact hmarkq,hgap⟩
      · exfalso
        have hprevline : pp.line = prev.line := by omega
        have hpreDP : prev.directivesPresent = false := by rwa [←preprocess_preserves_directivesPresent prev pp c' hp']
        have hfirstline := property_last_on_line path' hf' hpreDP hpl'
        have hsecondline := property_last_on_line path hflP hds hplast
        unfold lastTokenIsNodePropertyOnLine at hfirstline hsecondline
        simp only [hprevS',hpj,Bool.true_and] at hfirstline
        simp only [hprevS,hpl,Bool.true_and] at hsecondline
        have hja : raw[j].pos.line = prev.line := eq_of_beq hfirstline
        have hla : raw[l].pos.line = s.line := eq_of_beq hsecondline
        have hjline : p.tokens[j]!.pos.line = p.line := by rw [getElem!_pos p.tokens _ hjp,hej,hja,he,hsline,hprevline]
        have hlline : p.tokens[l]!.pos.line = p.line := by rw [getElem!_pos p.tokens _ hlp,hel,hla,he]
        exact same_line_three_refuted hdis hc hpPrev hlPrev hpropJ hpropL hjline hlline
  obtain ⟨hkey,hmark,hgap⟩ := hkinfo
  have hbound := ((AllBlockTop.fn_inv_of_prefix hqpath).2.2.1 hkey).2.1
  have hoff := (scanBundle_of_prefix hqpath).kbc.1 hkey
  obtain ⟨fuel,hs⟩ := actual_scan_suffix hqpath hraw
  exact property_park_gap_refuted hqpath hpark hdang hkey hoff hmark hbound hgap hraw fuel hs

lemma filtered_no_three_properties {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i+2 < ts.size)
    (hf : flowNesting ts i = 0)
    (h1 : (ts[i]'(by omega)).val.isNodeProperty = true)
    (h2 : (ts[i+1]'(by omega)).val.isNodeProperty = true)
    (h3 : ts[i+2].val.isNodeProperty = true) : False := by
  have hi1 : i < ts.size := by omega
  have hi2 : i+1 < ts.size := by omega
  have hf3 : flowNesting ts (i+2) = 0 := by
    rw [show i+2=i+1+1 by omega,prop_preserves_flow hi2 h2,prop_preserves_flow hi1 h1,hf]
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i < (raw.filter keep).size at hi1
    change i+1 < (raw.filter keep).size at hi2
    change i+2 < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val.isNodeProperty = true at h1
    change (raw.filter keep)[i+1].val.isNodeProperty = true at h2
    change (raw.filter keep)[i+2].val.isNodeProperty = true at h3
    change flowNesting (raw.filter keep) (i+2) = 0 at hf3
    obtain ⟨j,hj⟩ := filter_site raw i hi1
    obtain ⟨l,hl⟩ := filter_site raw (i+1) hi2
    obtain ⟨k,hk⟩ := filter_site raw (i+2) hi
    have hjl := filter_gap hj hl
    have hlk := filter_gap hl hk
    have hpropJ : (raw[j]'hj.1).val.isNodeProperty = true := by
      have he := hj.2.1
      rw [getElem!_pos (raw.filter keep) _ hi1,getElem!_pos raw _ hj.1] at he
      rwa [he] at h1
    have hpropL : (raw[l]'hl.1).val.isNodeProperty = true := by
      have he := hl.2.1
      rw [getElem!_pos (raw.filter keep) _ hi2,getElem!_pos raw _ hl.1] at he
      rwa [he] at h2
    have hpropK : (raw[k]'hk.1).val.isNodeProperty = true := by
      have he := hk.2.1
      rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hk.1] at he
      rwa [he] at h3
    have hfraw := hk.2.2.2.2.symm.trans hf3
    exact raw_no_triple hraw hj.1 hl.1 hk.1 hjl hlk hpropJ hpropL hpropK hfraw
  · cases hs

lemma property_site {ts : Array PT} {i : Nat} (h : isProp (tok ts i) = true) :
    ∃ hi : i < ts.size, ts[i].val.isNodeProperty = true := by
  cases he : tok ts i with
  | none => simp [isProp,he] at h
  | some t =>
    have hi := tok_lt he
    have hv : ts[i].val = t := by simpa [tok,Array.getElem?_eq_getElem hi] using he
    exact ⟨hi,by rw [hv]; simpa [isProp,he] using h⟩

lemma property_separation_of_scan {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) : PropertySeparation ts := by
  constructor
  · intro i hf h1 h2
    cases he : isProp (tok ts (i+2)) with
    | false => rfl
    | true =>
      obtain ⟨hi1,hp1⟩ := property_site h1
      obtain ⟨hi2,hp2⟩ := property_site h2
      obtain ⟨hi3,hp3⟩ := property_site he
      exact (filtered_no_three_properties hs hi3 hf hp1 hp2 hp3).elim
  · intro i name hf h1 ha
    obtain ⟨hi,hp⟩ := property_site h1
    have ha' := tok_lt ha
    have hv : ts[i+1].val = .alias name := by simpa [tok,Array.getElem?_eq_getElem ha'] using ha
    exact filtered_no_prop_alias hs ha' hf hp (by rw [hv]; rfl)

/-- The original two final parser-shape obligations, unconditional. -/
lemma actual_last_two : ShapeAt 30 ∧ ShapeAt 36 :=
  last_two_from_property_separation (fun _ _ hs => property_separation_of_scan hs)

end L4YAML.Tests.Guards.ActualTripleSeparation
