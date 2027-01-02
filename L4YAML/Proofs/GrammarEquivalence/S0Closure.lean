module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepAssembly
public import L4YAML.Proofs.Parser.StreamShapeScan

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.TokenParser L4YAML.Scanner
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.S0Closure
set_option maxHeartbeats 5000000


lemma token_some {ts : Toks} {k : Nat} {t : YamlToken}
    (h : tok ts k = some t) : ∃ x, ts[k]? = some x ∧ x.val = t := by
  unfold tok at h
  cases hx : ts[k]? with
  | none => simp [hx] at h
  | some x => exact ⟨x,rfl,by simpa [hx] using h⟩

lemma last_prop {ts : Toks} {i j : Nat} (h : TG ts .props i j) (hlt : i < j) :
    ∃ x, ts[j-1]? = some x ∧ x.val.isNodeProperty = true := by
  cases h
  case props_none => omega
  case props_anchor n h _ =>
    obtain ⟨x,hx,hv⟩ := token_some h
    exact ⟨x,by simpa using hx, by rw [hv]; rfl⟩
  case props_tag h s hp _ =>
    obtain ⟨x,hx,hv⟩ := token_some hp
    exact ⟨x,by simpa using hx, by rw [hv]; rfl⟩
  case props_anchorTag n h s _ hp =>
    obtain ⟨x,hx,hv⟩ := token_some hp
    exact ⟨x,by simpa [Nat.add_sub_assoc] using hx, by rw [hv]; rfl⟩
  case props_tagAnchor h s n _ hp =>
    obtain ⟨x,hx,hv⟩ := token_some hp
    exact ⟨x,by simpa [Nat.add_sub_assoc] using hx, by rw [hv]; rfl⟩

lemma prop_block_line {input : String} {ts : Toks} {p q : ParseState} {props : NodeProperties}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : parseNodeProperties p = .ok (props,q))
    (hlt : p.pos < q.pos) (htok : q.peek? = some .blockSequenceStart ∨ q.peek? = some .blockMappingStart) :
    q.tokens[q.pos-1]!.pos.line ≠
      (q.peekPos?.getD {offset := 0, line := 0, col := 0}).line := by
  have hprops := props_shape hp ht (scanFiltered_PropsShaped input ts hs)
  obtain ⟨x,hx,hprop⟩ := last_prop hprops hlt
  have hq : q.tokens = ts := (parseNodeProperties_tokens p props q hp).trans ht
  obtain ⟨y,hy,hv⟩ : ∃ y, q.tokens[q.pos]? = some y ∧
      (y.val = .blockSequenceStart ∨ y.val = .blockMappingStart) := by
    rcases htok with h | h
    · obtain ⟨y,hy,hv⟩ := L4YAML.Proofs.Serialization.ParseCheckFrom.peek_some h
      exact ⟨y,hy,.inl hv⟩
    · obtain ⟨y,hy,hv⟩ := L4YAML.Proofs.Serialization.ParseCheckFrom.peek_some h
      exact ⟨y,hy,.inr hv⟩
  have hyq := Array.getElem?_eq_some_iff.mp hy
  have hxq : q.tokens[q.pos-1]? = some x := by rwa [hq]
  have hxq' := Array.getElem?_eq_some_iff.mp hxq
  have hline := propLineFact input ts hs (q.pos-1) x y hx
    (by rw [←hq,show q.pos-1+1 = q.pos by omega]; exact hy) hprop hv
  unfold ParseState.peekPos?
  rw [if_pos hyq.1,getElem!_pos q.tokens q.pos hyq.1,hyq.2,
    getElem!_pos q.tokens (q.pos-1) hxq'.1,hxq'.2]
  exact hline

lemma validate_no30 {input : String} {ts : Toks} {p q : ParseState} {props : NodeProperties}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : parseNodeProperties p = .ok (props,q))
    (e : ScanError) (he : validateNodeProps q p.pos props = .error e) : e.ctorIdx ≠ 30 := by
  unfold validateNodeProps at he
  simp only [bind,Except.bind,pure,Except.pure] at he
  repeat' split at he
  all_goals first
    | cases he; exact Nat.ne_of_beq_eq_false rfl
    | contradiction
    | exfalso; have hh := prop_block_line hs ht hp (by assumption) (by first | exact .inl (by assumption) | exact .inr (by assumption)); simp_all

end L4YAML.Tests.Guards.S0Closure
