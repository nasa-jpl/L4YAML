module
public import L4YAML.Proofs.GrammarEquivalence.FlowKeyPrevious

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowNodeEnd
open L4YAML.Tests.Guards.FlowNodeFollower
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowKeyPrevious
namespace L4YAML.Tests.Guards.FlowNodeNoKey

lemma key_after_entry {input : String} {ts : Array PT} {q : ParseState}
    (hs : scanFiltered input = .ok ts) (ht : q.tokens = ts)
    (hf : 0 < flowNesting ts q.pos) (hk : q.peek? = some .key) :
    0 < q.pos ∧ ts[q.pos-1]!.val.opensFlowEntry = true := by
  have hi := pos_lt_of_peek hk
  have hi' : q.pos < ts.size := by rwa [←ht]
  have hv : ts[q.pos]!.val = .key := by
    rw [←ht,getElem!_pos q.tokens q.pos hi,peek_val hk]
  exact key_previous hs q.pos hi' hf hv

lemma completed_no_key {input : String} {ts : Array PT} {q : ParseState}
    (hs : scanFiltered input = .ok ts) (ht : q.tokens = ts)
    (hf : 0 < flowNesting ts q.pos) (hc : CompletedBefore q) :
    q.peek? ≠ some .key := by
  intro hk
  have he := (key_after_entry hs ht hf hk).2
  obtain ⟨i,hi,hpos,hcomp⟩ := hc
  rw [←ht,hpos,show i+1-1=i by omega,getElem!_pos q.tokens i hi] at he
  cases hval : q.tokens[i].val <;> simp_all [YamlToken.opensFlowEntry,YamlToken.completesFlowValue]

lemma prop_no_key {input : String} {ts : Array PT} {q : ParseState}
    (hs : scanFiltered input = .ok ts) (ht : q.tokens = ts)
    (hf : 0 < flowNesting ts q.pos) (hp : PropAt ts (q.pos-1)) :
    q.peek? ≠ some .key := by
  intro hk
  have he := (key_after_entry hs ht hf hk).2
  unfold PropAt at hp
  cases hval : ts[q.pos-1]!.val <;> simp_all [YamlToken.opensFlowEntry,YamlToken.isNodeProperty]

lemma node_no_key {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (hp : p.peek? ≠ some .key) (h : parseNode p fuel = .ok (val,q)) :
    q.peek? ≠ some .key := by
  have hspan := parseNode_floor p fuel val q h
  have hqt := hspan.1.trans ht
  have hqf : 0 < flowNesting ts q.pos := by
    have he := hspan.2.2.1; rw [ht] at he; rwa [he]
  intro hkey
  cases fuel with
  | zero => simp [parseNode] at h
  | succ k =>
    unfold parseNode at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · rename_i _ name hap
      split at h <;> first | contradiction | skip
      split at h <;> (
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h)
      · change p.advance.peek? = some .key at hkey
        exact completed_no_key (q := p.advance) hs ht hqf (CompletedBefore.advance hap rfl) hkey
      · exact completed_no_key (q := p.advance) hs ht hqf (CompletedBefore.advance hap rfl) hkey
    · split at h
      · simp at h
      · rename_i r hr
        obtain ⟨props,pp⟩ := r
        dsimp only [] at h
        have hprops := parseNodeProperties_floor p props pp hr
        have ht' := hprops.1.trans ht
        have hf' : 0 < flowNesting ts pp.pos := by
          have he := hprops.2.2.1; rw [ht] at he; rwa [he]
        split at h <;> first | contradiction | skip
        split at h
        · simp at h
        · rename_i cr hcr
          obtain ⟨v,pc⟩ := cr
          dsimp only [] at h
          have hc := content_end hs ht' hf' hcr
          have hsp := (parseNodeContent_floor (parseNode_floor_all k) pp k (by omega) props _ v pc hcr).1
          have htc := hsp.1.trans ht'
          have hfc : 0 < flowNesting ts pc.pos := by
            have he := hsp.2.2.1; rw [ht'] at he; rwa [he]
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          have hfinal := applyNodeFinalization_floor v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})
          have hpos : (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.pos = pc.pos := by
            unfold applyNodeFinalization; dsimp only []; split <;> split <;> rfl
          change (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.peek? = some .key at hkey
          rw [peek_same hfinal.1 hpos] at hkey
          rcases hc with hc | ⟨he,_⟩ | hb
          · exact completed_no_key hs htc hfc hc hkey
          · rw [peek_same hsp.1 he] at hkey
            obtain ⟨_,hl⟩ := properties_layout p props pp hr
            rcases hl with ⟨heq,_⟩ | ⟨heq,hp1,_⟩ | ⟨heq,_,hp2⟩
            · rw [peek_same hprops.1 heq] at hkey
              exact hp hkey
            · obtain ⟨_,hprop,_⟩ := prop_of_peek ht hp1
              apply prop_no_key hs ht' hf' _ hkey
              rw [heq,show p.pos+1-1=p.pos by omega]
              exact hprop
            · obtain ⟨_,hprop,_⟩ := prop_of_peek (p:=p.advance) (show p.advance.tokens=ts from ht) hp2
              apply prop_no_key hs ht' hf' _ hkey
              rw [heq,show p.pos+2-1=p.advance.pos by rfl]
              exact hprop
          · obtain ⟨u,hu,ha,_⟩ := peek_allowed hs ht' hf'
            rw [hb] at hu
            have he := Option.some.inj hu
            rw [←he] at ha
            simp [FlowAlphabet.Allowed,L4YAML.Proofs.FlowReplay.plainTok,L4YAML.Proofs.FlowReplay.isBracket] at ha

end L4YAML.Tests.Guards.FlowNodeNoKey
