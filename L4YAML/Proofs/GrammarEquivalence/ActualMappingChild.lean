module
public import L4YAML.Proofs.GrammarEquivalence.ActualBalanceComposition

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
namespace L4YAML.Tests.Guards.ActualMappingChild

lemma map_marker_advance {ts : Array PT} {p : ParseState} {t : YamlToken}
    (ht : p.tokens = ts) (hp : p.peek? = some t) (hm : t = .key ∨ t = .value)
    (hf : flowNesting ts p.pos = 0) :
    df ts 0 p.advance.pos = df ts 0 p.pos ∧ flowNesting ts p.advance.pos = 0 ∧
      R ts p.advance.pos = R ts p.pos := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = t := by simpa [←ht] using ParserFloor.peek_val hp
  change df ts 0 (p.pos+1) = df ts 0 p.pos ∧ flowNesting ts (p.pos+1) = 0 ∧ R ts (p.pos+1) = R ts p.pos
  rcases hm with rfl | rfl <;> refine ⟨?_,?_,?_⟩
  all_goals first
    | (rw [PreRootBlockEnd.df_step_token _ _ hi,hv]; simp [wt])
    | (have he := TypedDepthBridge.depth_step p.pos hi; rw [hv,hf] at he; simpa [depthStep] using he)
    | (rw [R_succ hi,act,hv])

/-- The child node after a map's own marker must finish at that map's
next key/value/close, never an additional indentless entry. -/
def MapChild (ts : Array PT) (n : Nat) : Prop :=
  ∀ p q : ParseState, ∀ fuel : Nat, ∀ v : YamlValue,
    fuel ≤ n → p.tokens = ts → flowNesting ts p.pos = 0 → Bound p fuel 4 →
    0 < p.pos → (tok ts (p.pos-1) = some .key ∨ tok ts (p.pos-1) = some .value) →
    parseNode p fuel = .ok (v,q) → MapReceipt ts p q

/-- The actual value-only mapping branch reduces to a recursive child
receipt. Empty key/close branches are discharged directly; the physical
EOF branch is impossible at the active map frame. -/
lemma value_entry_from_child {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {n : Nat} (hc : MapChild ts n)
    {p q : ParseState} {fuel idx : Nat} {v : YamlValue}
    (hlen : fuel ≤ n) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 0) (hp : p.peek? = some .value)
    (h : handleBlockMappingValueEntry p fuel idx = .ok (v,q)) : MapReceipt ts p q := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = .value := by simpa [←ht] using ParserFloor.peek_val hp
  have ha := map_marker_advance ht hp (.inr rfl) hf
  obtain ⟨c,hown⟩ := filtered_value_owner hs hi hv hf
  have hdepth := positive_owner_depth hs (by omega) hown
  have hA : Bound p.advance fuel 4 := bound_adv hb (pos_lt_of_peek hp) (by decide)
  have hprev : tok ts (p.advance.pos-1) = some .value := by
    change tok ts (p.pos+1-1) = _
    rw [Nat.add_sub_cancel]; simpa [peek_eq_tok p,ht] using hp
  unfold handleBlockMappingValueEntry at h
  simp only [bind,Except.bind] at h
  split at h
  all_goals first | (split at h <;> first | contradiction | skip) | skip
  all_goals (simp only [Except.ok.injEq,Prod.mk.injEq] at h; obtain ⟨_,rfl⟩ := h)
  · refine ⟨ht,ha.1,ha.2.1,.inl ?_⟩
    change tok ts p.advance.pos = some .key
    rw [←ht]; exact (peek_eq_tok _).symm ▸ ‹_›
  · refine ⟨ht,ha.1,ha.2.1,.inr (.inr ?_)⟩
    change tok ts p.advance.pos = some .blockEnd
    rw [←ht]; exact (peek_eq_tok _).symm ▸ ‹_›
  · exfalso
    have hn : p.advance.peek? = none := by assumption
    have he := hn
    rw [peek_eq_tok p.advance] at he
    change tok p.tokens (p.pos+1) = none at he
    rw [ht] at he
    have hz := boundary_block_zero hs (i:=p.pos+1) (by rw [he]; rfl)
    have hb0 := ha.1
    change df ts 0 (p.pos+1) = df ts 0 p.pos at hb0
    omega
  · have hr := hc {p.advance with currentPath := p.advance.currentPath.push (.key s!"{idx}")} _ fuel _ hlen ht ha.2.1 hA (by change 0 < p.pos+1; omega) (.inr hprev) ‹_›
    exact ⟨hr.1,hr.2.1.trans ha.1,hr.2.2⟩

end L4YAML.Tests.Guards.ActualMappingChild
