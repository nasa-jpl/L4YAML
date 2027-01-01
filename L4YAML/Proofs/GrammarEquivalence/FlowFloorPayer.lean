module
public import L4YAML.Proofs.GrammarEquivalence.ParserFloor
public import L4YAML.Proofs.GrammarEquivalence.FlowCloserType

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowCloserType
open L4YAML.Tests.Guards.FlowCloseReduction
namespace L4YAML.Tests.Guards.FlowFloorPayer

lemma seq_keeps_floor {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {fuel : Nat} {items : Array YamlValue}
    (ht : p.tokens = ts)
    (h : parseFlowSequenceLoop p.advance fuel #[] = .ok (items,q)) :
    KeepsFloor ts p q := by
  have hspan := parseFlowSequenceLoop_floor (parseNode_floor_all fuel) p.advance fuel #[] (by omega) items q h
  intro i h1 h2
  have hh := hspan.2.2.2 i h1 h2
  change flowNesting p.tokens p.advance.pos ≤ flowNesting p.tokens i at hh
  rwa [ht] at hh

lemma map_keeps_floor {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {fuel : Nat} {items : Array (YamlValue × YamlValue)}
    (ht : p.tokens = ts)
    (h : parseFlowMappingLoop p.advance fuel #[] = .ok (items,q)) :
    KeepsFloor ts p q := by
  have hspan := parseFlowMappingLoop_floor (parseNode_floor_all fuel) p.advance fuel #[] (by omega) items q h
  intro i h1 h2
  have hh := hspan.2.2.2 i h1 h2
  change flowNesting p.tokens p.advance.pos ≤ flowNesting p.tokens i at hh
  rwa [ht] at hh

/-- The only remaining flow-closer obligation is that both normal loop
returns at adequate fuel stop at SOME flow closer. Its type and the
floor condition have been fully derived. -/
def AnyCloser (ts : Array (Positioned YamlToken)) : Prop :=
  (∀ (p : ParseState) (k : Nat) (items : Array YamlValue) (q : ParseState),
    p.tokens = ts → p.peek? = some .flowSequenceStart → Bound p.advance k 6 →
    parseFlowSequenceLoop p.advance k #[] = .ok (items,q) →
    q.peek? = some .flowSequenceEnd ∨ q.peek? = some .flowMappingEnd) ∧
  (∀ (p : ParseState) (k : Nat) (items : Array (YamlValue × YamlValue)) (q : ParseState),
    p.tokens = ts → p.peek? = some .flowMappingStart → Bound p.advance k 6 →
    parseFlowMappingLoop p.advance k #[] = .ok (items,q) →
    q.peek? = some .flowSequenceEnd ∨ q.peek? = some .flowMappingEnd)

lemma closers_of_any {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (h : AnyCloser ts) : FlowClosers ts := by
  apply closers_of_stops hs
  constructor
  · intro p k items q ht hp hf hr
    exact ⟨seq_keeps_floor ht hr,h.1 p k items q ht hp hf hr⟩
  · intro p k items q ht hp hf hr
    exact ⟨map_keeps_floor ht hr,h.2 p k items q ht hp hf hr⟩

end L4YAML.Tests.Guards.FlowFloorPayer
