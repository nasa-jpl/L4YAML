module
public import L4YAML.Proofs.GrammarEquivalence.PropertyIndentFloor
public import L4YAML.Proofs.GrammarEquivalence.NarrowFrontier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.KeySiteCoordinateReduction
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueOwnerReceipt
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.NarrowFrontier
open L4YAML.Tests.Guards.EntrySiteClosure
open L4YAML.Tests.Guards.DocumentProgress
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.PropertySiteFloor

lemma raw_gap_flat {raw : Array PT} {i m j k : Nat}
    (hi : i < m) (h1 : FilterSite raw i j) (h2 : FilterSite raw m k)
    (hflat : ∀ l (hl : l < (raw.filter keep).size), i < l → l < m →
      (raw.filter keep)[l].val.isNodeProperty = true) :
    j < k ∧ ∀ l (hl : l < raw.size), j < l → l < k → w raw[l] = 0 := by
  obtain ⟨hj,_,hkj,hctj,_⟩ := h1
  obtain ⟨hk,_,hkk,hctk,_⟩ := h2
  have hjk : j < k := by
    by_cases h : j < k
    · exact h
    · have hm := count_mono raw.toList keep (show k ≤ j by omega)
      omega
  refine ⟨hjk,?_⟩
  intro l hl hjl hlk
  by_cases hph : raw[l].val = .placeholder
  · simp [w,hph,L4YAML.Proofs.BlockBalance.wt]
  · have hkl : keep raw[l] = true := by simp [keep,hph]
    have hkj' : keep raw.toList[j] = true := by rw [getElem!_pos raw j hj] at hkj; exact hkj
    have hmj := count_succ_true raw.toList keep j (by simpa using hj) hkj'
    have hml := count_succ_true raw.toList keep l (by simpa using hl) hkl
    have hle1 := count_mono raw.toList keep (show j+1 ≤ l by omega)
    have hle2 := count_mono raw.toList keep (show l+1 ≤ k by omega)
    obtain ⟨hidx,hval⟩ := array_filter_getElem_correspondence raw keep l hl hkl
    have hidx' : countBefore raw.toList keep l < (raw.filter keep).size := hidx
    have hp := hflat _ hidx' (by omega) (by omega)
    change (raw.filter keep)[countBefore raw.toList keep l] = raw[l] at hval
    rw [hval] at hp
    unfold w
    cases he : raw[l].val <;> simp_all [YamlToken.isNodeProperty,L4YAML.Proofs.BlockBalance.wt]

/-- Depth zero is unchanged across the value and any initial property run. -/
lemma property_depth {ts : Array PT} {a b : Nat}
    (ha : a < ts.size) (hb : b < ts.size) (hab : a < b)
    (hv : ts[a].val = .value) (hz : flowNesting ts a = 0)
    (hprop : ∀ i (hi : i < ts.size), a < i → i < b → ts[i].val.isNodeProperty = true) :
    flowNesting ts b = 0 := by
  have step (i : Nat) (hi : i < ts.size) (ht : ts[i].val = .value ∨ ts[i].val.isNodeProperty = true) :
      flowNesting ts (i+1) = flowNesting ts i := by
    apply L4YAML.Proofs.ParserWellBehaved.flowNesting_non_flow_step ts i hi
    all_goals intro e
    all_goals rw [e] at ht
    all_goals simp [YamlToken.isNodeProperty] at ht
  have hind : ∀ k, a < k → k ≤ b → flowNesting ts k = 0 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro h1 h2
      have hki : k < ts.size := by omega
      by_cases he : k = a
      · subst k; rw [step a ha (.inl hv),hz]
      · rw [step k hki (.inr (hprop k hki (by omega) (by omega)))]
        exact ih (by omega) (by omega)
  exact hind b hab (Nat.le_refl _)

/-- The full local property site's weak indentation bound is universal.
Only equality on a later line still needs the scanner's refusal guard. -/
lemma property_site_weak {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (hk : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value) :
    ∀ i, q.advance.pos ≤ i → i < min (q.advance.pos+2) q.advance.tokens.size →
      (∀ j, q.advance.pos ≤ j → j < i → q.advance.tokens[j]!.val.isNodeProperty = true) →
      q.advance.tokens[i]!.val.isNodeProperty = true →
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ≤ q.advance.tokens[i]!.pos.col := by
  intro i hi hj hprops hpr
  obtain ⟨hqt,_,hzq⟩ := key_span ht hp hz hk
  have hqi := pos_lt_of_peek hv
  have hqi' : q.pos < ts.size := by rwa [←hqt]
  have hqv : ts[q.pos].val = .value := by simpa [←hqt] using L4YAML.Tests.Guards.ParserFloor.peek_val hv
  have hii : i < ts.size := by
    have h := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    simpa [ParseState.advance,hqt] using h
  have hprop : ts[i].val.isNodeProperty = true := by
    change q.tokens[i]!.val.isNodeProperty = true at hpr
    rwa [hqt,getElem!_pos ts i hii] at hpr
  have hmid : ∀ l (hl : l < ts.size), q.pos < l → l < i → ts[l].val.isNodeProperty = true := by
    intro l hl h1 h2
    have hh := hprops l (by change q.pos+1 ≤ l; omega) h2
    change q.tokens[l]!.val.isNodeProperty = true at hh
    rwa [hqt,getElem!_pos ts l hl] at hh
  have hlt : q.pos < i := by change q.pos+1 ≤ i at hi; omega
  have hzi := property_depth hqi' hii hlt hqv hzq hmid
  obtain ⟨raw,j,v,s,pre,out,c,end_,hraw,hts,hjsite,hvg,hvv,hpath,hstep,hpre,hc,hscan,hf,hcut,hqvget,htail,hprefix,_,hmem⟩ :=
    key_col_le_value_indent hs ht hp hz hk hv
  have hii' : i < (raw.filter keep).size := by rwa [←hts]
  obtain ⟨k,hksite⟩ := filter_site raw i hii'
  have hkr := hksite.1
  have hpropRaw : raw[k].val.isNodeProperty = true := by
    have he := hksite.2.1
    rw [getElem!_pos (raw.filter keep) i hii',getElem!_pos raw k hksite.1] at he
    rw [←he]; simpa [←hts] using hprop
  have hzRaw : flowNesting raw k = 0 := by rw [←hksite.2.2.2.2,←hts]; exact hzi
  have hmid' : ∀ l (hl : l < (raw.filter keep).size), q.pos < l → l < i →
      (raw.filter keep)[l].val.isNodeProperty = true := by
    intro l hl ha hb; simpa [←hts] using hmid l (by rwa [hts]) ha hb
  obtain ⟨hjk,hgap⟩ := raw_gap_flat hlt hjsite hksite hmid'
  have H := raw_property_floor hraw (.step hpath hstep) (value_receipt_frozen hpath hpre hf hscan)
    hcut hjk hksite.1 hpropRaw hzRaw hgap _ hmem
  have he := hksite.2.1
  rw [getElem!_pos (raw.filter keep) i hii',getElem!_pos raw k hksite.1] at he
  change (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ≤ q.tokens[i]!.pos.col
  rw [hqt,hts,getElem!_pos (raw.filter keep) i hii',he]
  exact_mod_cast H.1

/-- The sole unpaid mapping-entry subcase: a property on a later line
cannot sit at exactly the parsed key column. -/
def NoLaterEqual (ts : Array PT) : Prop :=
  ∀ (p q : ParseState) (fuel : Nat) (key : YamlValue),
    p.tokens = ts → p.peek? = some .key → flowNesting ts p.pos = 0 →
    (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q) →
    q.peek? = some .value →
    ∀ i, q.advance.pos ≤ i → i < min (q.advance.pos+2) q.advance.tokens.size →
      (∀ j, q.advance.pos ≤ j → j < i → q.advance.tokens[j]!.val.isNodeProperty = true) →
      q.advance.tokens[i]!.val.isNodeProperty = true →
      valueLine q.advance < q.advance.tokens[i]!.pos.line →
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ≠ q.advance.tokens[i]!.pos.col

lemma property_sites_iff_equal {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) : PropertySites ts ↔ NoLaterEqual ts := by
  constructor
  · intro h p q fuel key ht hp hz hk hv i hi hj hprops hprop hline he
    rcases h p fuel key q ht hp hz hk hv i hi hj hprops hprop with hl | hc <;> omega
  · intro h p fuel key q ht hp hz hk hv i hi hj hprops hprop
    have hw := property_site_weak hs ht hp hz hk hv i hi hj hprops hprop
    have ho := (key_value_line_order hs ht hp hz hk hv).2 i hi (by omega)
    by_cases hl : q.advance.tokens[i]!.pos.line = valueLine q.advance
    · exact .inl hl
    · have he := h p q fuel key ht hp hz hk hv i hi hj hprops hprop (by omega)
      exact .inr (by omega)


end L4YAML.Tests.Guards.PropertySiteFloor
