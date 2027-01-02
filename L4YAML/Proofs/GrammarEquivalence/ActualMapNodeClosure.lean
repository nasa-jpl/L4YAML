module
public import L4YAML.Proofs.GrammarEquivalence.ActualClosedSpan
public import L4YAML.Proofs.GrammarEquivalence.ActualContentBalance

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.ActualIndentlessReceipt
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.ActualMapFlag
open L4YAML.Tests.Guards.ActualClosedSpan
open L4YAML.Tests.Guards.ActualContentBalance
open L4YAML.Tests.Guards.ActualAtomFollower
open L4YAML.Tests.Guards.ActualMappingChild
open L4YAML.Tests.Guards.ActualMappingKey
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.FuelClosure
namespace L4YAML.Tests.Guards.ActualMapNodeClosure

lemma prior_map_flag {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {i : Nat} (hi : 0 < i) (hf : flowNesting ts i = 0)
    (hprev : tok ts (i-1) = some .key ∨ tok ts (i-1) = some .value) :
    ∃ c : Nat, (R ts i).getLast? = some ((c : Int),false) ∧ ClosedFlag ts c i := by
  let j := i-1
  have he : i = j+1 := by dsimp [j]; omega
  have hlt : j < ts.size := by rcases hprev with h | h <;> exact tok_lt h
  have hv : ts[j].val = .key ∨ ts[j].val = .value := by
    rcases hprev with h | h
    · left; change tok ts j = some .key at h; simpa [tok,Array.getElem?_eq_getElem hlt] using h
    · right; change tok ts j = some .value at h; simpa [tok,Array.getElem?_eq_getElem hlt] using h
  have hf' : flowNesting ts j = 0 := by
    have h := TypedDepthBridge.depth_step j hlt
    rw [he] at hf
    rw [hf] at h
    rcases hv with hv | hv <;> rw [hv] at h <;> simpa [depthStep] using h.symm
  have hR : R ts i = R ts j := by rw [he,R_succ hlt,act]; rcases hv with hv | hv <;> simp [hv]
  rw [hR,he]
  rcases hv with hv | hv
  · exact filtered_key_flag_closed hs hlt hv hf'
  · exact filtered_value_flag_closed hs hlt hv hf'

lemma props_keep_flag {ts : Array PT} {p q : ParseState} {props : NodeProperties} {c : Nat}
    (ht : p.tokens = ts) (hflag : ClosedFlag ts c p.pos)
    (hp : p.pos ≤ ts.size) (h : parseNodeProperties p = .ok (props,q)) : ClosedFlag ts c q.pos := by
  obtain ⟨ht',hl⟩ := properties_layout p props q h
  rcases hl with ⟨he,_⟩ | ⟨he,hp1,_⟩ | ⟨he,hp1,hp2⟩
  · rwa [he]
  · have hpv : p.peek? ≠ none := by intro h; simp [h,isProp] at hp1
    cases hpk : p.peek? with
    | none => exact (hpv hpk).elim
    | some t =>
      have hi := pos_lt_of_peek hpk
      have hv := ParserFloor.peek_val hpk
      have hprop : t.isNodeProperty = true := by simpa [isProp,hpk] using hp1
      rw [he]
      apply flag_preserved (by omega) (by rw [←ht]; omega) hflag
      intro i hi' h1 h2
      left
      have he' : i=p.pos := by omega
      subst i
      have hvt : ts[p.pos].val = t := by simpa [ht] using hv
      rw [hvt]; intro h; rw [h] at hprop; cases hprop
  · cases hpk : p.peek? with
    | none => simp [hpk,isProp] at hp1
    | some t =>
      cases hpk2 : p.advance.peek? with
      | none => simp [hpk2,isProp] at hp2
      | some u =>
        have hi2 := pos_lt_of_peek hpk2
        change p.pos+1 < p.tokens.size at hi2
        have hv1 := ParserFloor.peek_val hpk
        have hv2 := ParserFloor.peek_val hpk2
        change p.tokens[p.pos+1].val = u at hv2
        have hprop1 : t.isNodeProperty = true := by simpa [isProp,hpk] using hp1
        have hprop2 : u.isNodeProperty = true := by simpa [isProp,hpk2] using hp2
        rw [he]
        apply flag_preserved (by omega) (by rw [←ht]; omega) hflag
        intro i hi' h1 h2
        left
        rcases (show i=p.pos ∨ i=p.pos+1 by omega) with rfl | rfl
        · have hvt : ts[p.pos].val = t := by simpa [ht] using hv1
          rw [hvt]; intro h; rw [h] at hprop1; cases hprop1
        · have hvt : ts[p.pos+1].val = u := by simpa [ht] using hv2
          rw [hvt]; intro h; rw [h] at hprop2; cases hprop2

lemma content_map_no_entry {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (he : EntryChild ts n) (hm : MappingStep ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue} {props : NodeProperties} {c : Nat}
    (hlen : fuel ≤ n+2) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 3) (hp : p.pos ≤ ts.size)
    (ho : (R ts p.pos).getLast? = some ((c : Int),false)) (hflag : ClosedFlag ts c p.pos)
    (hother : emptyFollowerTok p.peek? = true → AtomDelimiter (tok ts p.pos) ∨ tok ts p.pos = none)
    (h : parseNodeContent p fuel props false = .ok (v,q)) : q.peek? ≠ some .blockEntry := by
  have hr := content_receipt hs he hm hlen ht hf hb hother h
  have hspan := (BlockParserFloor.parseNodeContent_floor (BlockParserFloor.parseNode_floor_all fuel) p fuel (Nat.le_refl _) props false v q h).1
  have hc := (parseNodeContent_cf (parseNode_cf_all fuel) p fuel (Nat.le_refl _) props false v q h).1
  have hq : q.pos ≤ ts.size := by rw [←ht]; apply hc.2.2.2.1; rwa [ht]
  have hfinish : NestedDashes ts p.pos q.pos ∧ EndToken ts q.pos → q.peek? ≠ some .blockEntry :=
    fun hh => completed_span_no_entry hs ht hq ho hflag hh.1 hh.2 hspan hr
  unfold parseNodeContent at h
  split at h
  · rename_i hk
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact hfinish (body_completed ht hk rfl)
  · rename_i hk
    exact hfinish (explicit_sequence_completed ht hk hr.2.1 h)
  · rename_i hk
    exact hfinish (explicit_mapping_completed ht hk hr.2.1 h)
  · rename_i hk
    simp only [Bool.false_eq_true,↓reduceIte] at h
    have hb' : Bound p fuel 2 := by unfold Bound at *; omega
    exact (implicit_sequence_balance he hlen ht hf hb' hk h).2
  · rename_i hk
    exact hfinish (flow_sequence_completed hs ht hk hf h)
  · rename_i hk
    exact hfinish (flow_mapping_completed hs ht hk hf h)
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    assumption

/-- One shared scanner law: an empty-head fallback after the actual
property reader (outside flow and behind a real block marker) is a genuine
block delimiter. -/
def EmptyHeadSafe (ts : Array PT) : Prop :=
  ∀ p pp : ParseState, ∀ props : NodeProperties, p.tokens = ts → flowNesting ts p.pos = 0 →
    0 < p.pos → (tok ts (p.pos-1) = some .blockEntry ∨ tok ts (p.pos-1) = some .key ∨ tok ts (p.pos-1) = some .value) →
    (∀ name, p.peek? ≠ some (.alias name)) → parseNodeProperties p = .ok (props,pp) →
    emptyFollowerTok pp.peek? = true → AtomDelimiter (tok ts pp.pos) ∨ tok ts pp.pos = none

lemma node_receipt_guarded {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {n : Nat} (he : EntryChild ts n) (hm : MappingStep ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hlen : fuel ≤ n+3) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 4)
    (hOther : (∀ name, p.peek? ≠ some (.alias name)) → ∀ pp props, parseNodeProperties p = .ok (props,pp) →
      emptyFollowerTok pp.peek? = true → AtomDelimiter (tok ts pp.pos) ∨ tok ts pp.pos = none)
    (h : parseNode p fuel = .ok (v,q)) : Receipt ts p q := by
  cases fuel with
  | zero => simp [parseNode] at h
  | succ k =>
    unfold parseNode at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · rename_i _ name hp
      have hr := body_receipt hs ht hp rfl hf
      split at h <;> first | contradiction | skip
      split at h <;> (
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        exact hr)
    · rename_i hna
      split at h
      · contradiction
      · rename_i r hprop
        obtain ⟨props,pp⟩ := r
        dsimp only [] at h
        have cf := parseNodeProperties_cf p props pp hprop
        have ht' := cf.1.trans ht
        have hflat := props_flat ht hprop
        have hbudget : Bound p k 3 := by unfold Bound at *; omega
        have hbudget' := bound_mono hbudget cf.1 cf.2.1
        split at h <;> first | contradiction | skip
        split at h
        · contradiction
        · rename_i r hc
          obtain ⟨val,s⟩ := r
          dsimp only [] at h
          have hr := content_receipt hs he hm (by omega) ht' (hflat.2.trans hf) hbudget' (hOther hna pp props hprop) hc
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          change Receipt ts p (applyNodeFinalization val s props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2
          unfold Receipt
          rw [applyNodeFinalization_pos,applyNodeFinalization_tokens]
          exact ⟨hr.1,hr.2.1.trans hflat.1,hr.2.2⟩

lemma map_node_from_smaller {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hSafe : EmptyHeadSafe ts) {n : Nat} (he : EntryChild ts n) (hm : MappingStep ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hlen : fuel ≤ n+3) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 4) (hpos : 0 < p.pos)
    (hprev : tok ts (p.pos-1) = some .key ∨ tok ts (p.pos-1) = some .value)
    (h : parseNode p fuel = .ok (v,q)) : MapReceipt ts p q := by
  obtain ⟨c,ho,hflag⟩ := prior_map_flag hs hpos hf hprev
  have hp : p.pos ≤ ts.size := by rcases hprev with h | h <;> have := tok_lt h <;> omega
  have hr := node_receipt_guarded hs he hm hlen ht hf hb (fun hn pp props => hSafe p pp props ht hf hpos (.inr hprev) hn) h
  have hspan := BlockParserFloor.parseNode_floor p fuel v q h
  have hcf := parseNode_cf p fuel v q h
  have hq : q.pos ≤ ts.size := by rw [←ht]; apply hcf.2.2.2.1; rwa [ht]
  apply map_receipt_of_balanced_node hs ht hq ho hspan hr
  cases fuel with
  | zero => simp [parseNode] at h
  | succ k =>
    unfold parseNode at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · rename_i _ name hpk
      have hcomp := body_completed ht hpk rfl
      split at h <;> first | contradiction | skip
      split at h <;> (
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        exact completed_span_no_entry hs ht hq ho hflag hcomp.1 hcomp.2 hspan hr)
    · rename_i hna
      split at h
      · contradiction
      · rename_i r hprop
        obtain ⟨props,pp⟩ := r
        dsimp only [] at h
        have cf := parseNodeProperties_cf p props pp hprop
        have ht' := cf.1.trans ht
        have hflat := props_flat ht hprop
        have hbudget : Bound p k 3 := by unfold Bound at *; omega
        have hbudget' := bound_mono hbudget cf.1 cf.2.1
        have hpp : pp.pos ≤ ts.size := by rw [←ht]; exact cf.2.2.2.1 (by rwa [ht])
        have hspan' := BlockParserFloor.parseNodeProperties_floor p props pp hprop
        have hR := owner_of_balanced_span ht hpp hspan' hflat.1
        have hown' : (R ts pp.pos).getLast? = some ((c : Int),false) := by rwa [hR]
        have hflag' := props_keep_flag ht hflag hp hprop
        split at h <;> first | contradiction | skip
        split at h
        · contradiction
        · rename_i r hc
          obtain ⟨val,s⟩ := r
          dsimp only [] at h
          have hraw : p.tokens[p.pos-1]!.val = .key ∨ p.tokens[p.pos-1]!.val = .value := by
            have hi : p.pos-1 < ts.size := by omega
            have hi' : p.pos-1 < p.tokens.size := by rwa [ht]
            rw [getElem!_pos p.tokens (p.pos-1) hi']
            rcases hprev with hv | hv
            · left
              have hv' : ts[p.pos-1].val = .key := by simpa [tok,Array.getElem?_eq_getElem hi] using hv
              simpa [ht] using hv'
            · right
              have hv' : ts[p.pos-1].val = .value := by simpa [tok,Array.getElem?_eq_getElem hi] using hv
              simpa [ht] using hv'
          have hc' : parseNodeContent pp k props false = .ok (val,s) := by
            rcases hraw with heq | heq <;> simpa [hpos,heq] using hc
          have hn := content_map_no_entry hs he hm (by omega) ht' (hflat.2.trans hf) hbudget' hpp hown' hflag' (hSafe p pp props ht hf hpos (.inr hprev) hna hprop) hc'
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          change (applyNodeFinalization val s props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.peek? ≠ some .blockEntry
          rw [peek_eq_tok,applyNodeFinalization_pos,applyNodeFinalization_tokens,←peek_eq_tok]
          exact hn

/-- Both recursive child families are paid by the same single scanner
law, via strong fuel induction over the real parser. -/
lemma children_from_empty_head {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hSafe : EmptyHeadSafe ts) : ∀ n, EntryChild ts n ∧ MapChild ts n := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro p q fuel v hlen ht hf hb hpos hprev h
      have h0 : fuel = 0 := by omega
      subst fuel; simp [parseNode] at h
    · intro p q fuel v hlen ht hf hb hpos hprev h
      have h0 : fuel = 0 := by omega
      subst fuel; simp [parseNode] at h
  | succ n ih =>
    have hm := mapping_step_from_child hs ih.2
    constructor
    · intro p q fuel v hlen ht hf hb hpos hprev h
      exact node_receipt_guarded hs ih.1 hm (by omega) ht hf hb (fun hn pp props => hSafe p pp props ht hf hpos (.inl hprev) hn) h
    · intro p q fuel v hlen ht hf hb hpos hprev h
      exact map_node_from_smaller hs hSafe ih.1 hm (by omega) ht hf hb hpos hprev h

end L4YAML.Tests.Guards.ActualMapNodeClosure
