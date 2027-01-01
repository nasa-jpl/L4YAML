module
public import L4YAML.Proofs.GrammarEquivalence.FlowLoopNoSeparator
public import L4YAML.Proofs.GrammarEquivalence.FlowCloseReduction
public import L4YAML.Proofs.GrammarEquivalence.TypedStackSpan
public import L4YAML.Proofs.GrammarEquivalence.TypedDepthBridge

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowCloseReduction
open L4YAML.Tests.Guards.TypedDepthBridge
namespace L4YAML.Tests.Guards.FlowCloserType

/-- A span beginning just after a flow opener has not consumed that opener's
matching closer if no visited prefix ever dips below this starting floor. -/
def KeepsFloor (ts : Array (Positioned YamlToken)) (p q : ParseState) : Prop :=
  ∀ i, p.advance.pos ≤ i → i ≤ q.pos →
    flowNesting ts p.advance.pos ≤ flowNesting ts i

lemma seq_same_depth {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {k : Nat} {items : Array YamlValue}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .flowSequenceStart)
    (h : parseFlowSequenceLoop p.advance k #[] = .ok (items,q)) :
    flowNesting ts q.pos = flowNesting ts p.advance.pos := by
  have hpsv := scanFiltered_flow_aware_psv input ts hs
  have hmatched := scan_flow_brackets_matched input ts hs
  have hwb := parseNode_wb_all ts hpsv hmatched k
  exact (parseFlowSequenceLoop_wb ts k k (Nat.le_refl _) hpsv hwb p.advance #[] (items,q)
    ht (open_positive ht (.inl hp)) (by intro i; exact Fin.elim0 i) h).2.1

lemma map_same_depth {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {k : Nat} {items : Array (YamlValue × YamlValue)}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .flowMappingStart)
    (h : parseFlowMappingLoop p.advance k #[] = .ok (items,q)) :
    flowNesting ts q.pos = flowNesting ts p.advance.pos := by
  have hpsv := scanFiltered_flow_aware_psv input ts hs
  have hmatched := scan_flow_brackets_matched input ts hs
  have hwb := parseNode_wb_all ts hpsv hmatched k
  exact (parseFlowMappingLoop_wb ts k k (Nat.le_refl _) hwb p.advance #[] (items,q)
    ht (open_positive ht (.inr hp)) (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) h).2.2.1

lemma located_type {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} (hs : scanFiltered input = .ok ts)
    (ht : p.tokens = ts) (hq : q.tokens = ts) (hpos : p.pos < q.pos)
    (opener closer : Bool)
    (hp : p.peek? = some (if opener then .flowSequenceStart else .flowMappingStart))
    (hc : q.peek? = some (if closer then .flowSequenceEnd else .flowMappingEnd))
    (hd : flowNesting ts q.pos = flowNesting ts p.advance.pos)
    (hf : KeepsFloor ts p q) : opener = closer := by
  have hi := pos_lt_of_peek hp
  have hj := pos_lt_of_peek hc
  rw [ht] at hi
  rw [hq] at hj
  rw [peek_eq_tok,ht] at hp
  rw [peek_eq_tok,hq] at hc
  unfold tok at hp hc
  rw [Array.getElem?_eq_getElem hi] at hp
  rw [Array.getElem?_eq_getElem hj] at hc
  exact scanned_matching_of_floor hs p.pos q.pos hi hj hpos opener closer
    (Option.some.inj hp) (Option.some.inj hc) hd hf

/-- The wrong-type closing-token case reduces solely to no floor crossing;
we no longer need a separate scanner theorem about matching delimiters. -/
lemma seq_type {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {k : Nat} {items : Array YamlValue}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .flowSequenceStart)
    (h : parseFlowSequenceLoop p.advance k #[] = .ok (items,q))
    (hf : KeepsFloor ts p q)
    (hc : q.peek? = some .flowSequenceEnd ∨ q.peek? = some .flowMappingEnd) :
    q.peek? = some .flowSequenceEnd := by
  rcases hc with he | he
  · exact he
  · have hcf := parseFlowSequenceLoop_cf (parseNode_cf_all k) p.advance k #[] (by omega) items q h
    have hh := hcf.2.1
    have hq : q.tokens = ts := hcf.1.trans ht
    have hm := located_type hs ht hq (by change p.pos+1 ≤ q.pos at hh; omega) true false
      hp he (seq_same_depth hs ht hp h) hf
    cases hm

lemma map_type {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {k : Nat} {items : Array (YamlValue × YamlValue)}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .flowMappingStart)
    (h : parseFlowMappingLoop p.advance k #[] = .ok (items,q))
    (hf : KeepsFloor ts p q)
    (hc : q.peek? = some .flowSequenceEnd ∨ q.peek? = some .flowMappingEnd) :
    q.peek? = some .flowMappingEnd := by
  rcases hc with he | he
  · have hcf := parseFlowMappingLoop_cf (parseNode_cf_all k) p.advance k #[] (by omega) items q h
    have hh := hcf.2.1
    have hq : q.tokens = ts := hcf.1.trans ht
    have hm := located_type hs ht hq (by change p.pos+1 ≤ q.pos at hh; omega) false true
      hp he (map_same_depth hs ht hp h) hf
    cases hm
  · exact he

/-- The remaining common flow premise: every sufficient-fuel return of either
flow loop stays above its own opening floor and is at a closing token. -/
def FlowStops (ts : Array (Positioned YamlToken)) : Prop :=
  (∀ (p : ParseState) (k : Nat) (items : Array YamlValue) (q : ParseState),
    p.tokens = ts → p.peek? = some .flowSequenceStart → Bound p.advance k 6 →
    parseFlowSequenceLoop p.advance k #[] = .ok (items,q) →
    KeepsFloor ts p q ∧ (q.peek? = some .flowSequenceEnd ∨ q.peek? = some .flowMappingEnd)) ∧
  (∀ (p : ParseState) (k : Nat) (items : Array (YamlValue × YamlValue)) (q : ParseState),
    p.tokens = ts → p.peek? = some .flowMappingStart → Bound p.advance k 6 →
    parseFlowMappingLoop p.advance k #[] = .ok (items,q) →
    KeepsFloor ts p q ∧ (q.peek? = some .flowSequenceEnd ∨ q.peek? = some .flowMappingEnd))

lemma closers_of_stops {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (h : FlowStops ts) :
    FlowClosers ts := by
  constructor
  · intro p k items q ht hp hf hr
    obtain ⟨hfloor,hclose⟩ := h.1 p k items q ht hp hf hr
    exact seq_type hs ht hp hr hfloor hclose
  · intro p k items q ht hp hf hr
    obtain ⟨hfloor,hclose⟩ := h.2 p k items q ht hp hf hr
    exact map_type hs ht hp hr hfloor hclose

end L4YAML.Tests.Guards.FlowCloserType
