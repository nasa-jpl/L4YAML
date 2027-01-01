module
public import L4YAML.Proofs.GrammarEquivalence.ActualMappingChild

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.ActualAtomFollower
open L4YAML.Tests.Guards.FuelClosure
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Proofs.ParserWellBehaved
namespace L4YAML.Tests.Guards.ActualContentBalance

/-- Actual content dispatch composes the smaller-fuel block receipts with
unconditionally balanced flow and scalar parses. The only scanner-side
premise here is that an empty-node fallback is at a genuine delimiter. -/
lemma content_receipt {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (he : EntryChild ts n) (hm : MappingStep ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue} {props : NodeProperties} {isSeqEntry : Bool}
    (hlen : fuel ≤ n+2) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 3)
    (hOther : emptyFollowerTok p.peek? = true → AtomDelimiter (tok ts p.pos) ∨ tok ts p.pos = none)
    (h : parseNodeContent p fuel props isSeqEntry = .ok (v,q)) : Receipt ts p q := by
  unfold parseNodeContent at h
  split at h
  · rename_i hp
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact body_receipt hs ht hp rfl hf
  · rename_i hp
    exact explicit_sequence_balance hs he hlen ht hf hb hp h
  · rename_i hp
    exact explicit_mapping_balance hs hm hlen ht hf hb hp h
  · rename_i hp
    split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have hp' := hp
      rw [peek_eq_tok p,ht] at hp'
      exact ⟨ht,rfl,hf,.inl (.inr (.inr (.inr (.inl hp'))))⟩
    · have hb' : Bound p fuel 2 := by unfold Bound at *; omega
      exact (implicit_sequence_balance he hlen ht hf hb' hp h).1
  · rename_i hp
    have hr := flow_sequence_balance hs ht hp h hf
    have hcf := parseFlowSequence_cf (parseNode_cf_all fuel) p fuel (by omega) hp v q h
    exact ⟨hcf.1.1.trans ht,hr.1,hr.2.1,.inl hr.2.2⟩
  · rename_i hp
    have hr := flow_mapping_balance hs ht hp h hf
    have hcf := parseFlowMapping_cf (parseNode_cf_all fuel) p fuel (by omega) hp v q h
    exact ⟨hcf.1.1.trans ht,hr.1,hr.2.1,.inl hr.2.2⟩
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨ht,rfl,hf,hOther ?_⟩
    unfold emptyFollowerTok
    cases hpk : p.peek? with
    | none => rfl
    | some t =>
      cases t
      all_goals first
        | rfl
        | exact absurd hpk ‹_›
        | exact absurd hpk (‹∀ c s, p.peek? = some (YamlToken.scalar c s) → False› _ _)

lemma prop_flat {p : ParseState} (hp : isProp p.peek? = true) :
    df p.tokens 0 (p.pos+1) = df p.tokens 0 p.pos ∧
      flowNesting p.tokens (p.pos+1) = flowNesting p.tokens p.pos := by
  cases he : p.peek? with
  | none => simp [isProp,he] at hp
  | some t =>
    have hv := ParserFloor.peek_val he
    have hi := pos_lt_of_peek he
    have hn : t.isNodeProperty = true := by simpa [isProp,he] using hp
    have hb := PreRootBlockEnd.df_step_token p.tokens p.pos hi
    have hf := TypedDepthBridge.depth_step p.pos hi
    rw [hv] at hb hf
    cases t <;> simp_all [YamlToken.isNodeProperty,wt,depthStep]

lemma props_flat {ts : Array PT} {p q : ParseState} {props : NodeProperties}
    (ht : p.tokens = ts) (h : parseNodeProperties p = .ok (props,q)) :
    df ts 0 q.pos = df ts 0 p.pos ∧ flowNesting ts q.pos = flowNesting ts p.pos := by
  obtain ⟨ht',hl⟩ := properties_layout p props q h
  rcases hl with ⟨he,_⟩ | ⟨he,hp,_⟩ | ⟨he,hp,hp2⟩
  · rw [he]; exact ⟨rfl,rfl⟩
  · have hf := prop_flat hp
    rw [ht] at hf
    rwa [he]
  · have h1 := prop_flat hp
    have h2 := prop_flat hp2
    change df p.tokens 0 (p.pos+1+1) = df p.tokens 0 (p.pos+1) ∧ flowNesting p.tokens (p.pos+1+1) = flowNesting p.tokens (p.pos+1) at h2
    rw [ht] at h1 h2
    rw [he]
    exact ⟨h2.1.trans h1.1,h2.2.trans h1.2⟩


end L4YAML.Tests.Guards.ActualContentBalance
