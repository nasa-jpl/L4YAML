module
public import L4YAML.Proofs.GrammarEquivalence.ActualMappingChild

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.RootDepthBasis
open L4YAML.Tests.Guards.FuelClosure
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.ActualMappingChild
namespace L4YAML.Tests.Guards.ActualMappingKey

lemma receipt_prepend {ts : Array PT} {p r q : ParseState}
    (hb : df ts 0 r.pos = df ts 0 p.pos) (h : MapReceipt ts r q) : MapReceipt ts p q :=
  ⟨h.1,h.2.1.trans hb,h.2.2⟩

lemma delim_of_peek {ts : Array PT} {p : ParseState} (ht : p.tokens = ts)
    (hp : p.peek? = some .key ∨ p.peek? = some .value ∨ p.peek? = some .blockEnd) :
    MapDelimiter ts p.pos := by
  simpa only [MapDelimiter,peek_eq_tok p,ht] using hp

lemma after_value_receipt {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (hc : MapChild ts n) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hlen : fuel ≤ n) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 0) (hp : p.peek? = some .value)
    (h : ((q = p.advance) ∧ (p.advance.peek? = some .key ∨ p.advance.peek? = some .blockEnd ∨ p.advance.peek? = none)) ∨
      parseNode p.advance fuel = .ok (v,q)) : MapReceipt ts p q := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = .value := by simpa [←ht] using ParserFloor.peek_val hp
  have ha := map_marker_advance ht hp (.inr rfl) hf
  obtain ⟨c,hown⟩ := filtered_value_owner hs hi hv hf
  have hdepth := positive_owner_depth hs (by omega) hown
  have hA : Bound p.advance fuel 4 := bound_adv hb (pos_lt_of_peek hp) (by decide)
  have hprev : tok ts (p.advance.pos-1) = some .value := by
    change tok ts (p.pos+1-1) = _
    rw [Nat.add_sub_cancel]; simpa [peek_eq_tok p,ht] using hp
  rcases h with ⟨rfl,hk|he|hn⟩ | hnode
  · exact ⟨ht,ha.1,ha.2.1,delim_of_peek ht (.inl hk)⟩
  · exact ⟨ht,ha.1,ha.2.1,delim_of_peek ht (.inr (.inr he))⟩
  · exfalso
    have he := hn
    rw [peek_eq_tok p.advance] at he
    change tok p.tokens (p.pos+1) = none at he
    rw [ht] at he
    have hz := boundary_block_zero hs (i:=p.pos+1) (by rw [he]; rfl)
    have hb0 := ha.1
    change df ts 0 (p.pos+1) = df ts 0 p.pos at hb0
    omega
  · exact receipt_prepend ha.1 (hc _ _ _ _ hlen ht ha.2.1 hA (by change 0 < p.pos+1; omega) (.inr hprev) hnode)

lemma entry_value_from_child {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (hc : MapChild ts n) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    {kh : Bool} {kl kc : Nat}
    (hlen : fuel ≤ n) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 0) (hd : MapDelimiter ts p.pos)
    (h : parseBlockMappingEntryValue p fuel kh kl kc = .ok (v,q)) : MapReceipt ts p q := by
  unfold parseBlockMappingEntryValue at h
  by_cases hv : p.peek? = some .value
  · rw [tryConsume_of_peek p _ hv] at h
    simp only [↓reduceIte,bind,Except.bind] at h
    -- The pre-value validation cannot change the parse cursor.
    split at h
    · contradiction
    · rename_i u hu
      try dsimp only [] at h
      apply after_value_receipt hs hc hlen ht hf hb hv (v:=v)
      split at h
      · exact .inl ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm,.inl ‹_›⟩
      · exact .inl ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm,.inr (.inl ‹_›)⟩
      · exact .inl ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm,.inr (.inr ‹_›)⟩
      · split at h
        · contradiction
        · exact .inr h
      · split at h
        · contradiction
        · exact .inr h
      · exact .inr h
  · have htc := tc_miss (ts := p.tokens) (ps := p) (t := .value) rfl (by rwa [← L4YAML.Proofs.StreamShape.peek_tok rfl])
    rw [htc] at h
    simp only [Bool.false_eq_true,↓reduceIte] at h
    split at h
    · rename_i hk hv2
      have hv' : p.advance.peek? = some .value := by
        rw [L4YAML.Proofs.StreamShape.peek_tok (ps := p.advance) (ts := p.tokens) rfl]; change Proofs.TokenGrammar.tok p.tokens (p.pos+1) = _; rw [← L4YAML.Proofs.StreamShape.peekNext_tok (ps := p) (ts := p.tokens) rfl]; exact hv2
      rw [tryConsume_of_peek p _ hk,tryConsume_of_peek p.advance _ hv'] at h
      dsimp only [] at h
      have ha := map_marker_advance ht hk (.inl rfl) hf
      have hA : Bound p.advance fuel 0 := bound_adv hb (pos_lt_of_peek hk) (by decide)
      apply receipt_prepend ha.1
      apply after_value_receipt hs hc hlen (p:=p.advance) ht ha.2.1 hA hv' (v:=v)
      split at h
      · exact .inl ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm,.inl ‹_›⟩
      · exact .inl ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm,.inr (.inl ‹_›)⟩
      · exact .inl ⟨(Prod.mk.inj (Except.ok.inj h)).2.symm,.inr (.inr ‹_›)⟩
      · exact .inr h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨ht,rfl,hf,hd⟩

lemma key_entry_from_child {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (hc : MapChild ts n) {p q : ParseState} {fuel idx : Nat} {key val : YamlValue}
    (hlen : fuel ≤ n) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 0) (hp : p.peek? = some .key)
    (h : handleBlockMappingKeyEntry p fuel idx = .ok (key,val,q)) : MapReceipt ts p q := by
  have ha := map_marker_advance ht hp (.inl rfl) hf
  have hA : Bound p.advance fuel 4 := bound_adv hb (pos_lt_of_peek hp) (by decide)
  have hA0 : Bound p.advance fuel 0 := by unfold Bound at *; omega
  have hprev : tok ts (p.advance.pos-1) = some .key := by
    change tok ts (p.pos+1-1) = _
    rw [Nat.add_sub_cancel]; simpa [peek_eq_tok p,ht] using hp
  unfold handleBlockMappingKeyEntry at h
  simp only [bind,Except.bind] at h
  split at h
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq,Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h)
  all_goals first
    | (have hd : MapDelimiter ts p.advance.pos := delim_of_peek ht (.inr (.inl ‹_›)); have hv := entry_value_from_child hs hc hlen (p:={p.advance with currentPath := p.advance.currentPath.push (.key (match emptyNode with | .scalar s => s.content | _ => s!"{idx}"))}) ht ha.2.1 hA0 hd ‹_›; exact receipt_prepend ha.1 hv)
    | (have hd : MapDelimiter ts p.advance.pos := delim_of_peek ht (.inr (.inr ‹_›)); have hv := entry_value_from_child hs hc hlen (p:={p.advance with currentPath := p.advance.currentPath.push (.key (match emptyNode with | .scalar s => s.content | _ => s!"{idx}"))}) ht ha.2.1 hA0 hd ‹_›; exact receipt_prepend ha.1 hv)
    | skip
  rename_i _ kr hk _ vr hv
  obtain ⟨k,r⟩ := kr
  obtain ⟨v,s⟩ := vr
  have hr := hc p.advance r fuel k hlen ht ha.2.1 hA (by change 0 < p.pos+1; omega) (.inl hprev) hk
  have hf' := hr.2.2.1
  have cf := parseNode_cf _ _ _ _ hk
  have hB := bound_mono hA0 cf.1 cf.2.1
  cases k <;> dsimp only [] at hv
  all_goals
    have hv' := entry_value_from_child hs hc hlen (p:={r with currentPath := r.currentPath.push (.key _)}) hr.1 hf' hB hr.2.2.2 hv
    exact ⟨hv'.1,hv'.2.1.trans (hr.2.1.trans ha.1),hv'.2.2⟩

lemma mapping_step_from_child {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (hc : MapChild ts n) : MappingStep ts n := by
  intro p q fuel j hlen ht hf hb h
  rcases h with ⟨hp,key,val,he⟩ | ⟨hp,val,he⟩
  · exact key_entry_from_child hs hc hlen ht hf hb hp he
  · exact value_entry_from_child hs hc hlen ht hf hb hp he


end L4YAML.Tests.Guards.ActualMappingKey
