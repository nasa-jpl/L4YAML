module
public import L4YAML.Proofs.GrammarEquivalence.RootHeadDepth

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.RootPropertyRun
open L4YAML.Tests.Guards.PreRootBlockEnd
namespace L4YAML.Tests.Guards.RootPropertyParserDepth

lemma property_at {p : ParseState} (h : isProp p.peek? = true) :
    ∃ hi : p.pos < p.tokens.size, p.tokens[p.pos].val.isNodeProperty = true := by
  cases he : p.peek? with
  | none => simp [isProp,he] at h
  | some t =>
    exact ⟨pos_lt_of_peek he, by rw [peek_val he]; simpa [isProp,he] using h⟩

lemma property_flat {p : ParseState} (h : isProp p.peek? = true) :
    df p.tokens 0 p.advance.pos = df p.tokens 0 p.pos ∧
      flowNesting p.tokens p.advance.pos = flowNesting p.tokens p.pos := by
  obtain ⟨hi,hp⟩ := property_at h
  change df p.tokens 0 (p.pos+1) = df p.tokens 0 p.pos ∧
    flowNesting p.tokens (p.pos+1) = flowNesting p.tokens p.pos
  exact ⟨by rw [df_step_token _ _ hi,prop_weightless hp]; simp,
    prop_preserves_flow hi hp⟩

/-- The actual two-iteration properties parser preserves both root depths,
and cannot leave a third property unread. -/
lemma root_properties_endpoint {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {props : NodeProperties}
    (ht : p.tokens = ts) (hb : df ts 0 p.pos = 0) (hf : flowNesting ts p.pos = 0)
    (h : parseNodeProperties p = .ok (props,q)) :
    df ts 0 q.pos = 0 ∧ flowNesting ts q.pos = 0 ∧ isProp q.peek? = false := by
  obtain ⟨htq,hl⟩ := properties_layout p props q h
  have htok : q.tokens = ts := htq.trans ht
  rcases hl with ⟨hpos,hn⟩ | ⟨hpos,hp,hn⟩ | ⟨hpos,hp,hp2⟩
  · refine ⟨hpos ▸ hb,hpos ▸ hf,?_⟩
    rw [peek_eq_tok,htq,hpos,←peek_eq_tok]
    exact hn
  · have hflat := property_flat hp
    rw [ht] at hflat
    refine ⟨?_,?_,?_⟩
    · rw [hpos]; exact hflat.1.trans hb
    · rw [hpos]; exact hflat.2.trans hf
    · rw [peek_eq_tok,htq,hpos]
      change isProp (tok p.advance.tokens p.advance.pos) = false
      rwa [←peek_eq_tok]
  · have h1 := property_flat hp
    have h2 := property_flat hp2
    change df p.tokens 0 (p.pos+1) = df p.tokens 0 p.pos ∧
      flowNesting p.tokens (p.pos+1) = flowNesting p.tokens p.pos at h1
    change df p.tokens 0 (p.pos+1+1) = df p.tokens 0 (p.pos+1) ∧
      flowNesting p.tokens (p.pos+1+1) = flowNesting p.tokens (p.pos+1) at h2
    rw [ht] at h1 h2
    refine ⟨?_,?_,?_⟩
    · rw [hpos]; exact h2.1.trans (h1.1.trans hb)
    · rw [hpos]; exact h2.2.trans (h1.2.trans hf)
    · cases he : isProp q.peek? with
      | false => rfl
      | true =>
        obtain ⟨hi1,hp1⟩ := property_at hp
        obtain ⟨hi2,hp2'⟩ := property_at hp2
        obtain ⟨hi3,hp3⟩ := property_at he
        change p.pos+1 < p.tokens.size at hi2
        have hp1' : p.tokens[p.pos]!.val.isNodeProperty = true := by rwa [getElem!_pos p.tokens p.pos hi1]
        have hp2'' : p.tokens[p.pos+1]!.val.isNodeProperty = true := by rwa [getElem!_pos p.tokens (p.pos+1) hi2]
        have hp3' : q.tokens[q.pos]!.val.isNodeProperty = true := by rwa [getElem!_pos q.tokens q.pos hi3]
        rw [ht] at hi1 hi2 hp1' hp2''
        rw [htok,hpos] at hi3 hp3'
        rw [getElem!_pos ts p.pos hi1] at hp1'
        rw [getElem!_pos ts (p.pos+1) hi2] at hp2''
        rw [getElem!_pos ts (p.pos+2) hi3] at hp3'
        exact (root_no_three_properties hs hi3 hb hf hp1' hp2'' hp3').elim

end L4YAML.Tests.Guards.RootPropertyParserDepth
