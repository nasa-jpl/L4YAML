module
public import L4YAML.Proofs.GrammarEquivalence.FlowNodeEnd
public import L4YAML.Proofs.GrammarEquivalence.FlowAlphabet

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowNodeEnd
open L4YAML.Tests.Guards.FlowAlphabet
namespace L4YAML.Tests.Guards.FlowNodeFollower

lemma peek_allowed {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts)
    {p : ParseState} (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos) :
    ∃ t, p.peek? = some t ∧ Allowed t ∧ t ≠ .placeholder := by
  have hi : p.pos < ts.size := by have := inside_before_end hs ht hf; omega
  have ha := alphabet_filtered hs p.pos hi hf
  have hn : ts[p.pos].val ≠ .placeholder := by
    unfold scanFiltered at hs
    split at hs
    · rename_i raw hr
      cases hs
      have hm : (raw.filter (fun t => t.val != .placeholder))[p.pos] ∈ raw.filter (fun t => t.val != .placeholder) := Array.getElem_mem _
      have hph := (Array.mem_filter.mp hm).2
      simpa using hph
    · cases hs
  refine ⟨ts[p.pos].val,?_,ha,hn⟩
  rw [peek_eq_tok,ht]
  unfold tok
  rw [Array.getElem?_eq_getElem hi]
  rfl

def DeferredHead : YamlToken → Prop
  | .alias .. | .anchor .. | .tag .. => True
  | _ => False

lemma inert_allowed {t : YamlToken} (h : Allowed t) (hn : t ≠ .placeholder)
    (he : emptyFollowerTok (some t) = true) : Delim t ∨ DeferredHead t := by
  cases t <;> simp_all [Allowed,plainTok,isBracket,emptyFollowerTok,Delim,DeferredHead]

/-- Every successful actual parser node in flow stops at a delimiter or
an unconsumed alias/property token. No block, document, stream, placeholder
or scalar/collection opener can be its next token. -/
lemma node_follower {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNode p fuel = .ok (val,q)) :
    ∃ t, q.peek? = some t ∧ (Delim t ∨ DeferredHead t) := by
  have hspan := parseNode_floor p fuel val q h
  have hq := hspan.1.trans ht
  have he := hspan.2.2.1
  rw [ht] at he
  have hfq : 0 < flowNesting ts q.pos := by rwa [he]
  rcases node_end_reduced hs ht hf h with ⟨t,hpk,hd⟩ | he | ⟨r,hrt,hfr,hpk⟩
  · exact ⟨t,hpk,.inl hd⟩
  · obtain ⟨t,hpk,ha,hn⟩ := peek_allowed hs hq hfq
    rw [hpk] at he
    exact ⟨t,hpk,inert_allowed ha hn he⟩
  · obtain ⟨t,htp,ha,_⟩ := peek_allowed hs hrt hfr
    rw [hpk] at htp
    have he := Option.some.inj htp
    rw [←he] at ha
    simp [Allowed,plainTok,isBracket] at ha

end L4YAML.Tests.Guards.FlowNodeFollower
