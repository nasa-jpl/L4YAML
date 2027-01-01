module
public import L4YAML.Proofs.GrammarEquivalence.FirstPropertyClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.KeySiteCoordinateReduction
open L4YAML.Tests.Guards.ValueOwnerReceipt
open L4YAML.Tests.Guards.PropertyReservation
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.PropertySiteFloor
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.EntrySiteClosure
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.FirstPropertyClosure
open L4YAML.Proofs.KeySlot
open L4YAML.Tests.Guards.NarrowFrontier
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.CrossedPropertyGuard
namespace L4YAML.Tests.Guards.SecondPropertyClosure

lemma preprocess_flag_fresh {s p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (ha : p.simpleKeyAllowed = true) :
    p.simpleKey.possible = true ∧ p.simpleKey.pos = p.currentPos := by
  obtain ⟨u,skip,hs,he,hcases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hu : u.simpleKeyAllowed = true := by
    rw [he, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
      saveSimpleKey_allowed] at ha
    exact ha
  have huf : u.inFlow = false := by
    rw [he,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow,
      L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow] at hf
    exact hf
  rw [he,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_currentPos]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [huf]),ite_eq_left hu]
  exact ⟨rfl,rfl⟩

lemma raw_second_cross_at_level_refuted {input : String} {raw : Array PT}
    {a0 a : ScannerState} {j l k : Nat}
    (hraw : scan input = .ok raw) (ha : ScanPrefix input a)
    (hvalue : scanValue a0 = .ok a) (hflowa : a0.inFlow = false) (had : a0.allowDirectives = false)
    (hcut : j+1 = a.tokens.size) (hjl : j < l) (hlk : l < k) (hk : k < raw.size)
    (hv : (raw[j]'(by omega)).val = .value)
    (hlprop : (raw[l]'(by omega)).val.isNodeProperty = true)
    (hkprop : raw[k].val.isNodeProperty = true)
    (hzl : flowNesting raw l = 0) (hzk : flowNesting raw k = 0)
    (hlines : (raw[l]'(by omega)).pos.line < raw[k].pos.line)
    (hgap : ∀ r (hr : r < raw.size), j < r → r < k → r ≠ l → raw[r].val = .placeholder)
    (hmem : ∃ e ∈ a.indents, e.column = (raw[k].pos.col : Int) ∧ e.column ≥ 0) : False := by
  have hlr : l < raw.size := by omega
  have hgap1 : ∀ r (hr : r < raw.size), j < r → r < l → raw[r].val = .placeholder :=
    fun r hr h1 h2 => hgap r hr h1 (by omega) (by omega)
  have hgap2 : ∀ r (hr : r < raw.size), l < r → r < k → raw[r].val = .placeholder :=
    fun r hr h1 h2 => hgap r hr (by omega) h2 (by omega)
  obtain ⟨p1,q1,c1,hs1,pr1,ds1,hposs1,hidx1,hpos1,hlcut,hline1,hoff1⟩ :=
    first_property_reservation hraw ha hvalue had hcut hjl hlr hlprop hzl hgap1
  obtain ⟨sa,pa,qa,ca,ea,hpa,hsa,hpra,hca,hdsa,hsizea,hgeta,hposa,hpsa,hfa,hta,hpfa⟩ :=
    block_property_origin hraw hlr hlprop hzl
  have hada := (scanValue_preserves_allowDirectives hvalue).trans had
  have he := direct_property_after_value ha hada hpa hsa hpra hcut hpsa hsizea hlr hgap1 hta hpfa hjl
  subst sa
  rw [hs1] at hsa
  obtain rfl := Option.some.inj (Except.ok.inj hsa)
  rw [pr1] at hpra
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpra))
  have hq1path : ScanPrefix input q1 := .step ha hs1
  have hpark1 := property_park_actual ha hs1 pr1 hfa hca ds1
  have had1 : q1.allowDirectives = false := by
    rw [dispatchContent_preserves_allowDirectives _ _ _ ds1]
    unfold adOf; split <;> simp_all [preprocess_preserves_allowDirectives a p1 c1 pr1]
  obtain ⟨s2,p2,q2,c2,e2,hpath2,hs2,pr2,hc2,ds2,hsize2,hget2,hpos2,hps2,hf2,ht2,hpref2⟩ :=
    block_property_origin hraw hk hkprop hzk
  have he2 := direct_property_after_value hq1path had1 hpath2 hs2 pr2 hsizea hps2 hsize2 hk hgap2 ht2 hpref2 hlk
  subst s2
  have hcross : q1.line < p2.line := by
    rw [←hline1,hpos1]
    have he := congrArg YamlPos.line hpos2
    change raw[k].pos.line = p2.line at he
    omega
  obtain ⟨sp,hcorr⟩ := corr_of_prefix hq1path
  obtain ⟨sm,sw,ss,hlanding,_,_,_,_,_⟩ := preprocess_some_ssl_comments_anyCol q1 sp p2 c2 hcorr pr2
  have hflag : p2.simpleKeyAllowed = true := by
    rcases hlanding with h | h
    · have hcol : sp.col ≠ 0 := by rw [hcorr.col_eq]; have := hpark1.2.1; omega
      exact (h.2.2.2 hcol hf2).2.2.1
    · have he := (h.2.1 hpark1.2.2.1 hpark1.2.2.2.2.1).1
      omega
  have freshPos := preprocess_flag_fresh pr2 hf2 hflag
  obtain ⟨pp,cc,n,hpre',hP,hD⟩ := actual_halves hq1path hs2
  rw [pr2] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hslots := exact_slots_at_property hq1path hs2 pr2 ht2 hpref2
  have hnzero : n = 0 := by
    by_cases hn : n = 0
    · exact hn
    · have hlt : q1.tokens.size < p2.tokens.size := by
        rcases hP.key with ⟨he,_⟩ | h
        · omega
        · have := h.size; omega
      obtain ⟨t,hget',htval,_⟩ := hP.ends q1.tokens.size (Nat.le_refl _) (by omega)
      rw [Array.getElem?_eq_getElem hlt] at hget'
      have hi : q1.tokens.size < raw.size := by omega
      have hpval : p2.tokens[q1.tokens.size].val = .blockEnd := by rw [Option.some.inj hget',htval]
      have hrawph := hgap2 q1.tokens.size hi (by omega) (by omega)
      rcases hslots.2 q1.tokens.size hlt with he | ⟨hph,_⟩
      · rw [he,hpval] at hrawph; cases hrawph
      · rw [hpval] at hph; cases hph
  have hFresh : Fresh q1 p2 n := by
    rcases hP.key with ⟨_,he⟩ | h
    · have hh := congrArg (fun sk => sk.pos.line) he
      rw [freshPos.2,hline1] at hh
      change p2.line = q1.line at hh
      omega
    · exact h
  have hadkey : (adOf p2).simpleKey = p2.simpleKey := by unfold adOf; split <;> rfl
  have hqkey : q2.simpleKey = p2.simpleKey := by
    rcases hc2 with rfl | rfl
    · exact (dispatchContent_anchor_simpleKey ds2).1.trans hadkey
    · exact (dispatchContent_tag_simpleKey ds2).1.trans hadkey
  have hposs : q2.simpleKey.possible = true := by rw [hqkey]; exact hFresh.poss
  have hidx : q2.simpleKey.tokenIndex = l+1 := by rw [hqkey,hFresh.idx,hnzero]; omega
  have hgapidx : k = l+3 := by have := hFresh.size; omega
  have hoff : q2.simpleKey.pos.offset < q2.offset := by
    rw [hqkey,freshPos.2]; exact property_offset pr2 hc2 ds2
  have hmark : NoMarkAt q1 q2.simpleKey.pos.line := by
    rw [hqkey,hFresh.line]; exact no_future_mark hq1path hcross
  have hn : p2.inFlow = false → c2 ≠ '?' := by
    intro _ he
    rcases hc2 with hc | hc <;> rw [hc] at he <;> cases he
  have hmark2 := hmark.transport (step_no_block_key_marks hq1path hs2 pr2 hn)
  have hfr := block_value_frozen hvalue hflowa (by
    have hqf : a.inFlow = false := by
      have he := scanValue_preserves_flowLevel _ _ hvalue
      unfold ScannerState.inFlow at hflowa ⊢; rwa [he]
    have hh := L4YAML.Proofs.BlockBalance.stack_empty (repInv_of_prefix ha).2 hqf
    rw [scanValue_preserves_simpleKeyStack _ _ hvalue] at hh
    exact Array.eq_empty_of_size_eq_zero hh)
  obtain ⟨s',p',q',c',end',hpath',hstep',hpre',hdis',hsize',hget',htail',hprefix',hdang⟩ :=
    raw_second_cross_dangling hraw ha hfr hcut hjl hlk hk hv hlprop hkprop hzk hlines hgap hmem
  obtain ⟨v,he,_⟩ := dispatchContent_pushPlain (adOf p') c' q' hdis'
  have hlen := congrArg List.length he
  have hadtok' : (adOf p').tokens = p'.tokens := by unfold adOf; split <;> rfl
  simp [vals,toks,hadtok'] at hlen
  have hps' : p'.tokens.size = k := by omega
  have he' := direct_property_after_value hq1path had1 hpath' hstep' hpre' hsizea hps' hsize' hk hgap2 htail' hprefix' hlk
  subst s'
  rw [hs2] at hstep'
  obtain rfl := Option.some.inj (Except.ok.inj hstep')
  have hq2path : ScanPrefix input q2 := .step hq1path hs2
  have hpark2 := property_park_actual hq1path hs2 pr2 hf2 hc2 ds2
  have hb : q2.simpleKey.tokenIndex+1 < q2.tokens.size := by omega
  have hph : raw[q2.simpleKey.tokenIndex+1]!.val = .placeholder := by
    rw [getElem!_pos raw _ (by omega)]
    exact hgap2 _ (by omega) (by omega) (by omega)
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hq2path hraw
  exact property_park_gap_refuted hq2path hpark2 hdang hposs hoff hmark2 hb hph hraw fuel hscan

lemma second_equal_site_refuted {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (hk : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value)
    (hi : q.pos+2 < ts.size)
    (hp1 : (ts[q.pos+1]'(by omega)).val.isNodeProperty = true)
    (hp2 : ts[q.pos+2].val.isNodeProperty = true)
    (he : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col = ts[q.pos+2].pos.col) : False := by
  obtain ⟨hqt,_,hzq⟩ := key_span ht hp hz hk
  have hqi : q.pos < ts.size := by omega
  have hq1 : q.pos+1 < ts.size := by omega
  have hqv : ts[q.pos].val = .value := by simpa [←hqt] using L4YAML.Tests.Guards.ParserFloor.peek_val hv
  have hz1 := property_depth hqi hq1 (by omega) hqv hzq (fun l _ a b => by omega)
  have hz2 := property_depth hqi hi (by omega) hqv hzq (fun l hl a b => by
    have e : l = q.pos+1 := by omega
    subst l; exact hp1)
  have hpf := property_site_weak hs ht hp hz hk hv (q.pos+1)
    (by change q.pos+1 ≤ q.pos+1; omega)
    (by simp [ParseState.advance,hqt]; omega)
    (fun j ha hb => by change q.pos+1 ≤ j at ha; omega)
    (by change q.tokens[q.pos+1]!.val.isNodeProperty = true; rwa [hqt,getElem!_pos ts _ hq1])
  change (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ≤ q.tokens[q.pos+1]!.pos.col at hpf
  rw [hqt,getElem!_pos ts _ hq1] at hpf
  have horder := filtered_properties_strict hs hq1 hi (by omega) hp1 hp2 hz1 hz2
  have hlines : ts[q.pos+1].pos.line < ts[q.pos+2].pos.line := by
    unfold Past at horder
    rcases horder with h | ⟨_,hc⟩
    · exact h
    · omega
  obtain ⟨raw,j,v,s,pre,out,c,end_,hraw,hts,hjsite,hvg,hvv,hpath,hstep,hpre,hc,hscan,hf,hcut,hqvget,htail,hprefix,_,hmem⟩ :=
    key_col_le_value_indent hs ht hp hz hk hv
  have hq1' : q.pos+1 < (raw.filter keep).size := by rwa [←hts]
  have hq2' : q.pos+2 < (raw.filter keep).size := by rwa [←hts]
  obtain ⟨l,hlsite⟩ := filter_site raw (q.pos+1) hq1'
  obtain ⟨k,hksite⟩ := filter_site raw (q.pos+2) hq2'
  have hlr := hlsite.1
  have hkr := hksite.1
  have hjr := hjsite.1
  have hel := hlsite.2.1
  have hek := hksite.2.1
  rw [getElem!_pos (raw.filter keep) (q.pos+1) hq1',getElem!_pos raw l hlr] at hel
  rw [getElem!_pos (raw.filter keep) (q.pos+2) hq2',getElem!_pos raw k hkr] at hek
  have hlprop : raw[l].val.isNodeProperty = true := by rw [←hel]; simpa [hts] using hp1
  have hkprop : raw[k].val.isNodeProperty = true := by rw [←hek]; simpa [hts] using hp2
  have hrlines : raw[l].pos.line < raw[k].pos.line := by rw [←hel,←hek]; simpa [hts] using hlines
  have hzRaw : flowNesting raw k = 0 := by rw [←hksite.2.2.2.2,←hts]; exact hz2
  have hrv : raw[j].val = .value := by
    rw [Array.getElem?_eq_getElem hjr] at hvg
    rw [Option.some.inj hvg]; exact hvv
  have hec : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col = raw[k].pos.col := by
    rw [←hek]; simpa [hts] using he
  have hgap1 := filter_gap hjsite hlsite
  have hgap2 := filter_gap hlsite hksite
  have hrawgap : ∀ r (hr : r < raw.size), j < r → r < k → r ≠ l → raw[r].val = .placeholder := by
    intro r hr h1 h2 hne
    by_cases hrl : r < l
    · have hh := hgap1.2 r h1 hrl
      rwa [getElem!_pos raw r hr] at hh
    · have hh := hgap2.2 r (by omega) h2
      rwa [getElem!_pos raw r hr] at hh
  rw [hec] at hmem
  have hzlRaw : flowNesting raw l = 0 := by rw [←hlsite.2.2.2.2,←hts]; exact hz1
  have hf' : (adOf pre).inFlow = false := by unfold adOf; split <;> exact hf
  have had : (adOf pre).allowDirectives = false := by unfold adOf; split <;> simp_all
  exact raw_second_cross_at_level_refuted hraw (.step hpath hstep) hscan hf' had hcut
    hgap1.1 hgap2.1 hkr hrv hlprop hkprop hzlRaw hzRaw hrlines hrawgap hmem

/-- Both property positions are unconditionally valid on any successful scan. -/
lemma no_later_equal_universal {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) : NoLaterEqual ts := by
  intro p q fuel key ht hp hz hk hv i hi hj hprops hprop hline he
  obtain ⟨hqt,_,_⟩ := key_span ht hp hz hk
  have hqi : q.pos < ts.size := by
    rw [←hqt]; exact pos_lt_of_peek hv
  change q.pos+1 ≤ i at hi
  change i < min (q.pos+1+2) q.tokens.size at hj
  rw [hqt] at hj
  have hii : i < ts.size := by omega
  change q.tokens[i]!.val.isNodeProperty = true at hprop
  change (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col = q.tokens[i]!.pos.col at he
  rw [hqt,getElem!_pos ts _ hii] at hprop he
  change valueLine q.advance < q.tokens[i]!.pos.line at hline
  rw [hqt,getElem!_pos ts _ hii] at hline
  have hvl : valueLine q.advance = ts[q.pos].pos.line := by
    unfold valueLine
    change (if q.pos+1 > 0 then q.tokens[q.pos+1-1]!.pos.line else 0) = ts[q.pos].pos.line
    rw [ite_eq_left (by omega),show q.pos+1-1=q.pos by omega,hqt,getElem!_pos ts _ hqi]
  rw [hvl] at hline
  have hcases : i = q.pos+1 ∨ i = q.pos+2 := by omega
  rcases hcases with rfl | rfl
  · exact (Nat.ne_of_lt (first_property_strict hs ht hp hz hk hv hii hprop hline)) he
  · have h1i : q.pos+1 < ts.size := by omega
    have h1 := hprops (q.pos+1) (by change q.pos+1 ≤ q.pos+1; omega) (by omega)
    change q.tokens[q.pos+1]!.val.isNodeProperty = true at h1
    rw [hqt,getElem!_pos ts _ h1i] at h1
    exact second_equal_site_refuted hs ht hp hz hk hv hii h1 hprop he

lemma property_sites_universal {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) : PropertySites ts :=
  (property_sites_iff_equal hs).mpr (no_later_equal_universal hs)


end L4YAML.Tests.Guards.SecondPropertyClosure
