module
public import L4YAML.Proofs.GrammarEquivalence.RootStreamStartUniqueness

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FuelClosure
open L4YAML.Tests.Guards.RootAtomicParser
open L4YAML.Tests.Guards.RootPropertyRun
open L4YAML.Tests.Guards.RootPropertyParserDepth
open L4YAML.Tests.Guards.RootAliasClosure
open L4YAML.Tests.Guards.RawAliasOrigin
open L4YAML.Tests.Guards.RootFlowEntryDepth
open L4YAML.Tests.Guards.RootStreamStartUniqueness
open L4YAML.Tests.Guards.RootIndicatorExclusion
open L4YAML.Tests.Guards.RootEntryDepth
open L4YAML.Tests.Guards.RootHeadDepth
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.BoundaryOnlyFrontier
open L4YAML.Tests.Guards.InitialExpect
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.RootParserReduction

/-- Only explicit block collections remain to be shown to consume their
whole root span. All other root node kinds discharge their endpoint. -/
def RootBlockEnds (ts : Array PT) : Prop :=
  ∀ p q : ParseState, ∀ v : YamlValue, ∀ fuel : Nat,
    p.tokens = ts → df ts 0 p.pos = 0 → flowNesting ts p.pos = 0 → Bound p fuel 3 →
    ((p.peek? = some .blockSequenceStart ∧ parseBlockSequence p fuel = .ok (v,q)) ∨
     (p.peek? = some .blockMappingStart ∧ parseBlockMapping p fuel = .ok (v,q))) →
    isBoundary (tok ts q.pos) = true

lemma no_filtered_placeholder {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size) :
    ts[i].val ≠ .placeholder := by
  intro he
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    have hm := Array.getElem_mem hi
    have hk := (Array.mem_filter.mp hm).2
    simp [he] at hk
  · cases hs

lemma root_properties_no_alias {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {props : NodeProperties}
    (ht : p.tokens = ts) (hb : df ts 0 p.pos = 0) (hf : flowNesting ts p.pos = 0)
    (hn : ∀ n, p.peek? ≠ some (.alias n))
    (h : parseNodeProperties p = .ok (props,q)) : ∀ n, q.peek? ≠ some (.alias n) := by
  intro n hal
  obtain ⟨htq,hl⟩ := properties_layout p props q h
  have htok : q.tokens = ts := htq.trans ht
  have hqi : q.pos < ts.size := by rw [←htok]; exact pos_lt_of_peek hal
  have hva : isAlias (ts[q.pos]'hqi).val = true := by
    have hv : (q.tokens[q.pos]'(pos_lt_of_peek hal)).val = .alias n := peek_val hal
    have hv' : q.tokens[q.pos]!.val = .alias n := by rw [getElem!_pos q.tokens q.pos (pos_lt_of_peek hal)]; exact hv
    rw [htok,getElem!_pos ts q.pos hqi] at hv'
    simp [hv',isAlias]
  rcases hl with ⟨hpos,_⟩ | ⟨hpos,hp,_⟩ | ⟨hpos,hp,hp2⟩
  · apply hn n
    rw [peek_eq_tok,htq,hpos,←peek_eq_tok] at hal
    exact hal
  · obtain ⟨hi,h1⟩ := property_at hp
    have h1' : p.tokens[p.pos]!.val.isNodeProperty = true := by rwa [getElem!_pos p.tokens p.pos hi]
    rw [ht] at hi h1'
    rw [getElem!_pos ts p.pos hi] at h1'
    have hqi' : p.pos+1 < ts.size := by rwa [hpos] at hqi
    have ha' : isAlias ts[p.pos+1].val = true := by
      have he : isAlias ts[q.pos]!.val = true := by rwa [getElem!_pos ts q.pos hqi]
      rwa [hpos,getElem!_pos ts (p.pos+1) hqi'] at he
    exact root_no_prop_alias hs hqi' hb hf h1' ha'
  · obtain ⟨hi,h2⟩ := property_at hp2
    have h2' : p.advance.tokens[p.advance.pos]!.val.isNodeProperty = true :=
      by rwa [getElem!_pos p.advance.tokens p.advance.pos hi]
    change p.pos+1 < p.tokens.size at hi
    change p.tokens[p.pos+1]!.val.isNodeProperty = true at h2'
    rw [ht] at hi h2'
    rw [getElem!_pos ts (p.pos+1) hi] at h2'
    have hqi' : p.pos+1+1 < ts.size := by rw [hpos] at hqi; omega
    have ha' : isAlias ts[p.pos+1+1].val = true := by
      have he : isAlias ts[q.pos]!.val = true := by rwa [getElem!_pos ts q.pos hqi]
      rw [hpos] at he
      rw [show p.pos+2=p.pos+1+1 by omega,getElem!_pos ts _ hqi'] at he
      exact he
    have hflat := property_flat hp
    rw [ht] at hflat
    exact root_no_prop_alias hs hqi' (hflat.1.trans hb) (hflat.2.trans hf) h2' ha'

lemma root_content_boundary {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (hblocks : RootBlockEnds ts)
    {p q : ParseState} {v : YamlValue} {fuel : Nat} {props : NodeProperties} {seq : Bool}
    (ht : p.tokens = ts) (hp : 0 < p.pos) (hb : df ts 0 p.pos = 0) (hf : flowNesting ts p.pos = 0)
    (hfuel : Bound p fuel 3) (hprop : isProp p.peek? = false) (ha : ∀ n, p.peek? ≠ some (.alias n))
    (h : parseNodeContent p fuel props seq = .ok (v,q)) : isBoundary (tok ts q.pos) = true := by
  have hpk := peek_eq_tok p
  rw [ht] at hpk
  unfold parseNodeContent at h
  cases he : p.peek? with
  | none =>
    rw [he] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    rw [←hpk,he]; rfl
  | some t =>
    have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek he
    have hv : ts[p.pos].val = t := by simpa [←ht] using peek_val he
    rw [he] at h hprop hpk
    cases t
    case scalar str style =>
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact root_body_boundary hs ht he rfl hb hf
    case flowSequenceStart => exact root_sequence_boundary hs ht he h hb hf
    case flowMappingStart => exact root_mapping_boundary hs ht he h hb hf
    case blockSequenceStart => exact hblocks p q v fuel ht hb hf hfuel (.inl ⟨he,h⟩)
    case blockMappingStart => exact hblocks p q v fuel ht hb hf hfuel (.inr ⟨he,h⟩)
    case blockEntry => exact (zero_depth_not_blockEntry hs _ hi hb hv).elim
    case blockEnd => exact (zero_block_no_closer hs _ hi hb hv).elim
    case key => exact (zero_depth_not_key hs _ hi hb hf hv).elim
    case value => exact (zero_depth_not_value hs _ hi hb hf hv).elim
    case flowEntry => exact (zero_flow_not_comma hs _ hi hf hv).elim
    case flowSequenceEnd => exact ((zero_flow_no_closer hs _ hi hf).1 hv).elim
    case flowMappingEnd => exact ((zero_flow_no_closer hs _ hi hf).2 hv).elim
    case alias n => exact (ha n he).elim
    case streamStart => have hz := filtered_unique_start hs _ hi hv; omega
    case placeholder => exact (no_filtered_placeholder hs _ hi hv).elim
    case comment str =>
      have hm : ts[p.pos].val ∈ toks ts := List.mem_map.mpr ⟨ts[p.pos], Array.mem_toList_iff.mpr (Array.getElem_mem hi),rfl⟩
      have hc := L4YAML.Proofs.TagShape.scanFiltered_emitOk input ts hs _ hm
      rw [hv] at hc
      cases hc
    case anchor n => cases hprop
    case tag hd suf => cases hprop
    all_goals
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      rw [←hpk]; rfl

lemma root_head_positive_depth {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hhead : RootNodeHead ts i) :
    0 < i ∧ df ts 0 i = 0 ∧ flowNesting ts i = 0 := by
  have hactual :
      i = 1 ∨ (0 < i ∧ (tok ts (i-1) = some .documentStart ∨ tok ts (i-1) = some .documentEnd)) ∨
        isBoundary (tok ts i) = true := by
    rcases hhead with (⟨hp,he | he⟩ | hbd) | ⟨hp,he⟩
    · have hi := tok_lt he
      have hv : ts[i-1].val = .streamStart := by
        unfold tok at he
        rw [Array.getElem?_eq_getElem hi] at he
        exact Option.some.inj he
      have hz := filtered_unique_start hs (i-1) hi hv
      exact .inl (by omega)
    · exact .inr (.inl ⟨hp,.inr he⟩)
    · exact .inr (.inr hbd)
    · exact .inr (.inl ⟨hp,.inl he⟩)
  refine ⟨?_,actual_head_depth_zero hs hactual⟩
  rcases hactual with rfl | ⟨hp,_⟩ | hbd
  · omega
  · exact hp
  · by_cases hi : 0 < i
    · exact hi
    have he : i = 0 := by omega
    rw [he,filtered_head hs] at hbd
    cases hbd

/-- The exact last two parser-shape leaves now require only the explicit
block collection endpoint, not a property/alias/flow premise. -/
lemma root_node_from_blocks {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (hblocks : RootBlockEnds ts) : RootNodeEnds ts := by
  intro p q val ht hhead h
  obtain ⟨hp,hb,hf⟩ := root_head_positive_depth hs hhead
  change parseNode p ((4*ts.size+3)+1) = .ok (val,q) at h
  unfold parseNode at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · rename_i _ n hal
    have hend := root_body_boundary hs ht hal rfl hb hf
    split at h <;> first | contradiction | skip
    split at h <;> (
      simp only [Except.ok.injEq] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj h
      exact hend)
  · rename_i hno
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨props,pp⟩ := r
      dsimp only [] at h
      have ht' := (properties_layout p props pp hr).1.trans ht
      obtain ⟨hb',hf',hprop⟩ := root_properties_endpoint hs ht hb hf hr
      have hpp : 0 < pp.pos := by
        rcases (properties_layout p props pp hr).2 with ⟨he,_⟩ | ⟨he,_⟩ | ⟨he,_⟩ <;> omega
      have hna : ∀ n, p.peek? ≠ some (.alias n) := by
        intro n he
        exact hno n he
      have halias := root_properties_no_alias hs ht hb hf hna hr
      have hbudget : Bound pp (4*ts.size+3) 3 := by
        unfold Bound rem
        rw [ht']
        omega
      split at h <;> first | contradiction | skip
      split at h
      · contradiction
      · rename_i cr hcr
        obtain ⟨v,pc⟩ := cr
        dsimp only [] at h
        have hc := root_content_boundary hs hblocks ht' hpp hb' hf' hbudget hprop halias hcr
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        change isBoundary (tok ts (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.pos) = true
        rwa [applyNodeFinalization_pos]

lemma last_two_from_blocks
    (hroot : ∀ input ts, scanFiltered input = .ok ts → RootBlockEnds ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  last_two_from_node (fun i t hs => root_node_from_blocks hs (hroot i t hs))

end L4YAML.Tests.Guards.RootParserReduction
