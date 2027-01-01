module
public import L4YAML.Proofs.GrammarEquivalence.PropertyParkRefutation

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
namespace L4YAML.Tests.Guards.FirstPropertyClosure

lemma raw_first_later_at_level_refuted {input : String} {raw : Array PT} {a0 a : ScannerState} {j k : Nat}
    (hraw : scan input = .ok raw) (ha : ScanPrefix input a)
    (hvalue : scanValue a0 = .ok a) (hfa : a0.inFlow = false) (had : a0.allowDirectives = false)
    (hcut : j+1 = a.tokens.size)
    (hjk : j < k) (hk : k < raw.size) (hv : (raw[j]'(by omega)).val = .value)
    (hprop : raw[k].val.isNodeProperty = true) (hz : flowNesting raw k = 0)
    (hlater : a.line < raw[k].pos.line)
    (hgap : ∀ l (hl : l < raw.size), j < l → l < k → raw[l].val = .placeholder)
    (hmem : ∃ e ∈ a.indents, e.column = (raw[k].pos.col : Int) ∧ e.column ≥ 0) : False := by
  have hfr := block_value_frozen hvalue hfa (by
    have hqf : a.inFlow = false := by
      have he := scanValue_preserves_flowLevel _ _ hvalue
      unfold ScannerState.inFlow at hfa ⊢; rwa [he]
    have hh := L4YAML.Proofs.BlockBalance.stack_empty (repInv_of_prefix ha).2 hqf
    rw [scanValue_preserves_simpleKeyStack _ _ hvalue] at hh
    exact Array.eq_empty_of_size_eq_zero hh)
  obtain ⟨p,q,c,hstep,hpre,hdis,hposs,hidx,hpos,hkcut,hline,hoff⟩ :=
    first_property_reservation hraw ha hvalue had hcut hjk hk hprop hz hgap
  obtain ⟨s',p',q',c',end',hpath',hstep',hpre',hc',hdis',hsize',hget',htail',hprefix',hdang⟩ :=
    raw_first_at_level_dangling hraw ha hfr hcut hjk hk hv hprop hz hgap hmem
  obtain ⟨v,he,_⟩ := dispatchContent_pushPlain (adOf p') c' q' hdis'
  have hlen := congrArg List.length he
  have hadtok' : (adOf p').tokens = p'.tokens := by unfold adOf; split <;> rfl
  simp [vals,toks,hadtok'] at hlen
  have hps' : p'.tokens.size = k := by omega
  have had' := (scanValue_preserves_allowDirectives hvalue).trans had
  have hs' := direct_property_after_value ha had' hpath' hstep' hpre' hcut hps' hsize' hk hgap htail' hprefix' hjk
  subst s'
  rw [hstep] at hstep'
  obtain rfl := Option.some.inj (Except.ok.inj hstep')
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hqpath : ScanPrefix input q := .step ha hstep
  have hf : p.inFlow = false := by
    have hqf : a.inFlow = false := by
      have he := scanValue_preserves_flowLevel _ _ hvalue
      unfold ScannerState.inFlow at hfa ⊢; rwa [he]
    have he := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel a p c hpre
    unfold ScannerState.inFlow at hqf ⊢; rwa [he]
  have hpark := property_park_actual ha hstep hpre hf hc' hdis
  have hm : NoMarkAt a q.simpleKey.pos.line := by rw [hpos]; exact no_future_mark ha hlater
  have hn : p.inFlow = false → c ≠ '?' := by
    intro _ he
    rcases hc' with hc | hc <;> rw [hc] at he <;> cases he
  have hm' := hm.transport (step_no_block_key_marks ha hstep hpre hn)
  have hb : q.simpleKey.tokenIndex+1 < q.tokens.size := by omega
  have hph : raw[q.simpleKey.tokenIndex+1]!.val = .placeholder := by
    rw [getElem!_pos raw _ (by omega)]
    exact hgap _ (by omega) (by omega) (by omega)
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  exact property_park_gap_refuted hqpath hpark hdang hposs hoff hm' hb hph hraw fuel hscan

/-- The value marker is emitted on the actual colon producer's line. -/
lemma value_producer_line {s p a : ScannerState} {c : Char} {j : Nat} {v : PT}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (hc : c = ':')
    (hval : scanValue (adOf p) = .ok a)
    (hcut : j+1 = a.tokens.size) (hget : a.tokens[j]? = some v) :
    a.line = v.pos.line := by
  have hpk := preprocess_peek_eq _ _ _ hpre
  have hadpk : (adOf p).peek? = some ':' := by unfold adOf; split <;> exact hc ▸ hpk
  have ha := L4YAML.Proofs.ColFloor.scanValue_line hadpk hval
  have hb : a.tokens.back? = some v := by
    rw [Array.back?_eq_getElem?,show a.tokens.size-1=j by omega]; exact hget
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hval] at hb
  simp [ScannerState.emit,Array.back?_push] at hb
  rw [←hb]
  change a.line = (scanValuePrepare (scanValueClearKey (adOf p))).line
  rw [(L4YAML.Proofs.ColFloor.scanValuePrepare_fields _).1,
    (scanValueClearKey_sameLine_reads (adOf p)).2.1]
  exact ha

/-- Universal strict indentation for the first property after a parsed
mapping value, if it is on a later line. -/
lemma first_property_strict {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (hk : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value)
    (hi : q.pos+1 < ts.size) (hprop : ts[q.pos+1].val.isNodeProperty = true)
    (hlater : (ts[q.pos]'(by omega)).pos.line < ts[q.pos+1].pos.line) :
    (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col < ts[q.pos+1].pos.col := by
  obtain ⟨hqt,_,hzq⟩ := key_span ht hp hz hk
  have hqi' : q.pos < ts.size := by omega
  have hqv : ts[q.pos].val = .value := by simpa [←hqt] using L4YAML.Tests.Guards.ParserFloor.peek_val hv
  have hzi := property_depth hqi' hi (by omega) hqv hzq (fun l _ ha hb => by omega)
  have hweak := property_site_weak hs ht hp hz hk hv (q.pos+1)
    (by change q.pos+1 ≤ q.pos+1; omega)
    (by simp [ParseState.advance,hqt]; omega)
    (fun j ha hb => by change q.pos+1 ≤ j at ha; omega)
    (by change q.tokens[q.pos+1]!.val.isNodeProperty = true; rwa [hqt,getElem!_pos ts _ hi])
  change (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ≤ q.tokens[q.pos+1]!.pos.col at hweak
  rw [hqt,getElem!_pos ts _ hi] at hweak
  by_cases hlt : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col < ts[q.pos+1].pos.col
  · exact hlt
  exfalso
  have he : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col = ts[q.pos+1].pos.col := by omega
  obtain ⟨raw,j,v,s,pre,out,c,end_,hraw,hts,hjsite,hvg,hvv,hpath,hstep,hpre,hc,hscan,hf,hcut,hqvget,htail,hprefix,_,hmem⟩ :=
    key_col_le_value_indent hs ht hp hz hk hv
  have hii' : q.pos+1 < (raw.filter keep).size := by rwa [←hts]
  obtain ⟨k,hksite⟩ := filter_site raw (q.pos+1) hii'
  have hkr := hksite.1
  have hjr := hjsite.1
  have hpropRaw : raw[k].val.isNodeProperty = true := by
    have he' := hksite.2.1
    rw [getElem!_pos (raw.filter keep) (q.pos+1) hii',getElem!_pos raw k hkr] at he'
    rw [←he']; simpa [hts] using hprop
  have hzRaw : flowNesting raw k = 0 := by rw [←hksite.2.2.2.2,←hts]; exact hzi
  have hrv : raw[j].val = .value := by
    rw [Array.getElem?_eq_getElem hjr] at hvg
    rw [Option.some.inj hvg]; exact hvv
  have hek := hksite.2.1
  rw [getElem!_pos (raw.filter keep) (q.pos+1) hii',getElem!_pos raw k hkr] at hek
  have hec : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col = raw[k].pos.col := by
    rw [←hek]; simpa [hts] using he
  have hej := hjsite.2.1
  have hqi'' : q.pos < (raw.filter keep).size := by rwa [←hts]
  rw [getElem!_pos (raw.filter keep) q.pos hqi'',getElem!_pos raw j hjr] at hej
  have hrl : raw[j].pos.line < raw[k].pos.line := by rw [←hej,←hek]; simpa [hts] using hlater
  have hvpos : raw[j] = v := by
    rw [Array.getElem?_eq_getElem hjr] at hvg
    exact Option.some.inj hvg
  have haLine := value_producer_line hpre hc hscan hcut hqvget
  rw [hvpos,←haLine] at hrl
  have hgap := filter_gap hjsite hksite
  have hrawgap : ∀ l (hl : l < raw.size), j < l → l < k → raw[l].val = .placeholder := by
    intro l hl h1 h2
    have hh := hgap.2 l h1 h2
    rwa [getElem!_pos raw l hl] at hh
  rw [hec] at hmem
  have hf' : (adOf pre).inFlow = false := by unfold adOf; split <;> exact hf
  have had : (adOf pre).allowDirectives = false := by unfold adOf; split <;> simp_all
  exact raw_first_later_at_level_refuted hraw (.step hpath hstep) hscan hf' had hcut hgap.1 hkr hrv hpropRaw hzRaw hrl hrawgap hmem

end L4YAML.Tests.Guards.FirstPropertyClosure
