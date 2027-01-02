module
public import L4YAML.Proofs.GrammarEquivalence.FlowFollowTransport
public import L4YAML.Proofs.GrammarEquivalence.FlowFloorPayer

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowFollowTransport

namespace L4YAML.Tests.Guards.FlowNodeEnd

/-- The preceding token is a completed node head or a flow closer.
This formulation does not depend on any range or fuel convention. -/
def CompletedBefore (q : ParseState) : Prop :=
  ∃ i, ∃ hi : i < q.tokens.size, q.pos = i + 1 ∧ q.tokens[i].val.completesFlowValue = true

lemma CompletedBefore.advance {p : ParseState} {t : YamlToken}
    (hp : p.peek? = some t) (hc : t.completesFlowValue = true) :
    CompletedBefore p.advance := by
  refine ⟨p.pos,pos_lt_of_peek hp,rfl,?_⟩
  change (p.tokens[p.pos]'(pos_lt_of_peek hp)).val.completesFlowValue = true
  rw [peek_val hp]; exact hc

lemma CompletedBefore.keep {p q : ParseState}
    (h : CompletedBefore p) (ht : q.tokens = p.tokens) (hp : q.pos = p.pos) :
    CompletedBefore q := by
  unfold CompletedBefore at *
  rw [ht,hp]
  exact h

lemma seq_completed {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (h : parseFlowSequence p fuel = .ok (val,q)) : CompletedBefore q := by
  unfold parseFlowSequence at h
  simp only [bind,Except.bind] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      split at h
      · rename_i he
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        exact CompletedBefore.advance he rfl
      · simp at h

lemma map_completed {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (h : parseFlowMapping p fuel = .ok (val,q)) : CompletedBefore q := by
  unfold parseFlowMapping at h
  simp only [bind,Except.bind] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i r hr
      obtain ⟨pairs,s⟩ := r
      dsimp only [] at h
      split at h
      · rename_i he
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        exact CompletedBefore.advance he rfl
      · simp at h

/-- A successful content dispatch inside a scanned flow either consumes a
completed value, or is stationary, or is the implicit-block-entry arm.
The block collection start arms cannot be reached. -/
lemma content_end {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {props : NodeProperties} {isSeq : Bool} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNodeContent p fuel props isSeq = .ok (val,q)) :
    CompletedBefore q ∨ (q.pos = p.pos ∧ emptyFollowerTok q.peek? = true) ∨ p.peek? = some .blockEntry := by
  have hi := inside_before_end hs ht hf
  unfold parseNodeContent at h
  split at h
  · rename_i hp
    simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact .inl (CompletedBefore.advance hp rfl)
  · rename_i hp
    exact (hi.2.1 hp).elim
  · rename_i hp
    exact (hi.2.2.1 hp).elim
  · rename_i hp
    exact .inr (.inr hp)
  · exact .inl (seq_completed h)
  · exact .inl (map_completed h)
  · simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    refine .inr (.inl ⟨rfl,?_⟩)
    unfold emptyFollowerTok
    cases hpk : p.peek? with
    | none => rfl
    | some t =>
      cases t
      all_goals first
        | rfl
        | exact absurd hpk ‹_›
        | exact absurd hpk (‹∀ c s, p.peek? = some (YamlToken.scalar c s) → False› _ _)

lemma completed_follow {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts) {q : ParseState}
    (ht : q.tokens = ts) (hf : 0 < flowNesting ts q.pos)
    (hc : CompletedBefore q) : ∃ t, q.peek? = some t ∧ Delim t := by
  obtain ⟨i,hi,hpos,hcomp⟩ := hc
  have hlt : q.pos < ts.size := by
    have h := inside_before_end hs ht hf
    omega
  have hi' : i+1 < ts.size := by omega
  have hcf : (ts[i]'(by omega)).val.completesFlowValue = true := by
    subst ts; exact hcomp
  have hf' : 0 < flowNesting ts (i+1) := by rwa [←hpos]
  have hdel := follow_filtered hs i hi' hf' hcf
  refine ⟨ts[i+1].val,?_,hdel⟩
  rw [peek_eq_tok,ht,hpos]
  unfold tok
  rw [Array.getElem?_eq_getElem hi']
  rfl

lemma positive_node_end {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNode p fuel = .ok (val,q)) :
    CompletedBefore q ∨ emptyFollowerTok q.peek? = true ∨
      ∃ r : ParseState, r.tokens = ts ∧ 0 < flowNesting ts r.pos ∧ r.peek? = some .blockEntry := by
  cases fuel with
  | zero => simp [parseNode] at h
  | succ k =>
    unfold parseNode at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · rename_i _ name hp
      split at h <;> first | contradiction | skip
      split at h <;> (
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h)
      · exact .inl (CompletedBefore.keep (CompletedBefore.advance hp rfl) rfl rfl)
      · exact .inl (CompletedBefore.advance hp rfl)
    · split at h
      · simp at h
      · rename_i r hr
        obtain ⟨props,pp⟩ := r
        dsimp only [] at h
        have hprops := parseNodeProperties_floor p props pp hr
        have ht' := hprops.1.trans ht
        have hf' : 0 < flowNesting ts pp.pos := by
          have he := hprops.2.2.1
          rw [ht] at he
          rwa [he]
        split at h <;> first | contradiction | skip
        split at h
        · simp at h
        · rename_i cr hcr
          obtain ⟨v,pc⟩ := cr
          dsimp only [] at h
          have hc := content_end hs ht' hf' hcr
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          have hfinal := applyNodeFinalization_floor v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})
          have he : (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.pos = pc.pos := by
            unfold applyNodeFinalization
            dsimp only []
            split <;> split <;> rfl
          rcases hc with hc | ⟨_,hc⟩ | hc
          · exact .inl (CompletedBefore.keep hc hfinal.1 he)
          · refine .inr (.inl ?_)
            change emptyFollowerTok (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.peek? = true
            rw [peek_eq_tok, hfinal.1,he,←peek_eq_tok]
            exact hc
          · exact .inr (.inr ⟨pp,ht',hf',hc⟩)

lemma node_end_reduced {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNode p fuel = .ok (val,q)) :
    (∃ t, q.peek? = some t ∧ Delim t) ∨ emptyFollowerTok q.peek? = true ∨
      ∃ r : ParseState, r.tokens = ts ∧ 0 < flowNesting ts r.pos ∧ r.peek? = some .blockEntry := by
  rcases positive_node_end hs ht hf h with hc | he
  · have hspan := parseNode_floor p fuel val q h
    have htq := hspan.1.trans ht
    have he := hspan.2.2.1
    rw [ht] at he
    exact .inl (completed_follow hs htq (by rwa [he]) hc)
  · exact .inr he


end L4YAML.Tests.Guards.FlowNodeEnd
