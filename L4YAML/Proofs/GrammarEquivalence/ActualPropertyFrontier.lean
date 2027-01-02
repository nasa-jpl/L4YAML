module
public import L4YAML.Proofs.GrammarEquivalence.ActualParserFrontier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.DirectiveRuns (toks)
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.ActualMapNodeClosure
open L4YAML.Tests.Guards.ActualContentBalance
open L4YAML.Tests.Guards.ActualAtomFollower
open L4YAML.Tests.Guards.RootParserReduction
open L4YAML.Tests.Guards.RootHeadDepth
open L4YAML.Tests.Guards.RootFlowEntryDepth
open L4YAML.Tests.Guards.RootStreamStartUniqueness
open L4YAML.Tests.Guards.RootDepthBasis
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.ActualPropertyFrontier

/-- Only these two scanner adjacency patterns can defeat the real
property reader, at any block depth. -/
def PropertySeparation (ts : Array PT) : Prop :=
  (∀ i, flowNesting ts i = 0 → isProp (tok ts i) = true → isProp (tok ts (i+1)) = true →
    isProp (tok ts (i+2)) = false) ∧
  (∀ i name, flowNesting ts i = 0 → isProp (tok ts i) = true → tok ts (i+1) ≠ some (.alias name))

lemma props_clean_from_separation {ts : Array PT} (hc : PropertySeparation ts)
    {p pp : ParseState} {props : NodeProperties} (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hna : ∀ name, p.peek? ≠ some (.alias name))
    (h : parseNodeProperties p = .ok (props,pp)) : isProp pp.peek? = false ∧ ∀ name, pp.peek? ≠ some (.alias name) := by
  obtain ⟨ht',hl⟩ := properties_layout p props pp h
  have htpp := ht'.trans ht
  have hppeek := peek_eq_tok p
  rw [ht] at hppeek
  have hpppeek := peek_eq_tok pp
  rw [htpp] at hpppeek
  have hAdvPeek := peek_eq_tok p.advance
  change p.advance.peek? = tok p.tokens (p.pos+1) at hAdvPeek
  rw [ht] at hAdvPeek
  rcases hl with ⟨he,hnp⟩ | ⟨he,hp,hnp⟩ | ⟨he,hp,hp2⟩
  · rw [hpppeek,he,←hppeek]; exact ⟨hnp,hna⟩
  · rw [hpppeek,he,←hAdvPeek]
    have h1 : isProp (tok ts p.pos) = true := by rwa [←hppeek]
    refine ⟨hnp,fun name hn => hc.2 p.pos name hf h1 ?_⟩
    rwa [←hAdvPeek]
  · have h1 : isProp (tok ts p.pos) = true := by rwa [←hppeek]
    have h2 : isProp (tok ts (p.pos+1)) = true := by rwa [←hAdvPeek]
    have hf1 := (prop_flat hp).2
    rw [ht,hf] at hf1
    rw [hpppeek,he]
    refine ⟨hc.1 p.pos hf h1 h2,?_⟩
    intro name ha
    exact hc.2 (p.pos+1) name hf1 h2 (by simpa [Nat.add_assoc] using ha)

lemma positive_after_marker {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {i : Nat} (hi : 0 < i) (hf : flowNesting ts i = 0)
    (hp : tok ts (i-1) = some .blockEntry ∨ tok ts (i-1) = some .key ∨ tok ts (i-1) = some .value) :
    0 < df ts 0 i := by
  rcases hp with he | hkv
  · have hj := tok_lt he
    have hv : ts[i-1].val = .blockEntry := by simpa [tok,Array.getElem?_eq_getElem hj] using he
    obtain ⟨b,hown,_⟩ := filtered_entry_receipt hs hj hv
    have hR : R ts i = R ts (i-1) := by
      calc
        R ts i = R ts (i-1+1) := congrArg (R ts) (by omega)
        _ = R ts (i-1) := by rw [R_succ hj,act,hv]
    exact positive_owner_depth hs (by omega) (by rw [hR]; exact hown)
  · obtain ⟨c,ho,_⟩ := prior_map_flag hs hi hf hkv
    have hj : i-1 < ts.size := by rcases hkv with h | h <;> exact tok_lt h
    exact positive_owner_depth hs (by omega) ho

/-- All other empty-head constructors are ruled out by existing scanner
invariants. The two property adjacency patterns are the exact remaining
inputs to the parser frontier, not a collection of speculative cases. -/
lemma empty_head_from_property_separation {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (hc : PropertySeparation ts) : EmptyHeadSafe ts := by
  intro p pp props ht hf hpos hprev hna hprop hEmpty
  have hdepth := positive_after_marker hs hpos hf hprev
  have hflat := props_flat ht hprop
  have hdepth' : 0 < df ts 0 pp.pos := by rw [hflat.1]; exact hdepth
  have hfp := hflat.2.trans hf
  have hcf := parseNodeProperties_cf p props pp hprop
  have htpp := hcf.1.trans ht
  have hpppos : 0 < pp.pos := by have := hcf.2.1; omega
  obtain ⟨hnp,hnalias⟩ := props_clean_from_separation hc ht hf hna hprop
  have hpk := peek_eq_tok pp
  rw [htpp] at hpk
  cases he : pp.peek? with
  | none => right; rw [←hpk,he]
  | some t =>
    have hi : pp.pos < ts.size := by rw [←htpp]; exact pos_lt_of_peek he
    have hv : ts[pp.pos].val = t := by simpa [←htpp] using ParserFloor.peek_val he
    rw [he] at hEmpty hnp hpk
    cases t
    case flowEntry => exact (zero_flow_not_comma hs _ hi hfp hv).elim
    case flowSequenceEnd => exact ((zero_flow_no_closer hs _ hi hfp).1 hv).elim
    case flowMappingEnd => exact ((zero_flow_no_closer hs _ hi hfp).2 hv).elim
    case alias n => exact (hnalias n he).elim
    case streamStart => have hz := filtered_unique_start hs _ hi hv; omega
    case placeholder => exact (no_filtered_placeholder hs _ hi hv).elim
    case comment str =>
      have hm : ts[pp.pos].val ∈ toks ts := List.mem_map.mpr ⟨ts[pp.pos], Array.mem_toList_iff.mpr (Array.getElem_mem hi),rfl⟩
      have hc' := L4YAML.Proofs.TagShape.scanFiltered_emitOk input ts hs _ hm
      rw [hv] at hc'; cases hc'
    case anchor n => cases hnp
    case tag hd suf => cases hnp
    case versionDirective a b => have hzero := boundary_block_zero hs (i:=pp.pos) (by rw [←hpk]; rfl); omega
    case tagDirective a b => have hzero := boundary_block_zero hs (i:=pp.pos) (by rw [←hpk]; rfl); omega
    all_goals first | (cases hEmpty; done) | (left; rw [←hpk]; simp [AtomDelimiter])

lemma last_two_from_property_separation
    (hSep : ∀ input ts, scanFiltered input = .ok ts → PropertySeparation ts) : ShapeAt 30 ∧ ShapeAt 36 :=
  ActualParserFrontier.last_two_from_empty_head (fun i t hs => empty_head_from_property_separation hs (hSep i t hs))

end L4YAML.Tests.Guards.ActualPropertyFrontier
