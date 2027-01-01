module
public import L4YAML.Proofs.GrammarEquivalence.RootParserReduction

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.BlockParserFloor
open L4YAML.Tests.Guards.RootDepthBasis
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.FilteredRootBlockFollower
open L4YAML.Tests.Guards.RootParserReduction
open L4YAML.Tests.Guards.FuelClosure (Bound)
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.RootBlockBalanceReduction

/-- A successful root block loop has not popped its opener. -/
lemma loop_stays_inside {ts : Array PT} {p s : ParseState} {b : Bool}
    (ht : p.tokens = ts)
    (hp : p.peek? = some (if b then .blockSequenceStart else .blockMappingStart))
    (hb : df ts 0 p.pos = 0) (hspan : Span p.advance s) : 1 ≤ df ts 0 s.pos := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = (if b then .blockSequenceStart else .blockMappingStart) := by
    simpa [←ht] using peek_val hp
  have h1 : df ts 0 (p.pos+1) = 1 := by
    rw [df_step_token _ _ hi,hb,hv]
    cases b <;> rfl
  have hf := hspan.2.2 s.pos hspan.2.1 (Nat.le_refl _)
  change 0 ≤ df p.tokens (p.pos+1) s.pos at hf
  rw [ht] at hf
  have he := df_add ts (Nat.zero_le (p.pos+1)) hspan.2.1
  rw [h1] at he
  omega

lemma balanced_close_boundary {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p : ParseState}
    (ht : p.tokens = ts) (hp : p.peek? = some .blockEnd)
    (hz : df ts 0 p.advance.pos = 0) : isBoundary (tok ts p.advance.pos) = true := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = .blockEnd := by simpa [←ht] using peek_val hp
  exact filtered_root_block_follower hs hi hv hz

lemma root_seq_balance_endpoint {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .blockSequenceStart)
    (hb : df ts 0 p.pos = 0) (hz : df ts 0 q.pos = 0)
    (h : parseBlockSequence p fuel = .ok (v,q)) : isBoundary (tok ts q.pos) = true := by
  cases fuel with
  | zero => simp [parseBlockSequence] at h
  | succ k =>
    unfold parseBlockSequence at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hw := parseBlockSequenceLoop_floor (parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      have hinside := loop_stays_inside (b:=true) ht hp hb hw
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact balanced_close_boundary hs (hw.1.trans ht) he hz
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        omega

lemma root_map_balance_endpoint {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .blockMappingStart)
    (hb : df ts 0 p.pos = 0) (hz : df ts 0 q.pos = 0)
    (h : parseBlockMapping p fuel = .ok (v,q)) : isBoundary (tok ts q.pos) = true := by
  cases fuel with
  | zero => simp [parseBlockMapping] at h
  | succ k =>
    unfold parseBlockMapping at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hw := parseBlockMappingLoop_floor (parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      have hinside := loop_stays_inside (b:=false) ht hp hb hw
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact balanced_close_boundary hs (hw.1.trans ht) he hz
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        omega

/-- The final parser obligation is exactly net-zero block balance of
successful explicit root collections, with their real fuel allowance. -/
def RootBlockBalance (ts : Array PT) : Prop :=
  ∀ p q : ParseState, ∀ v : YamlValue, ∀ fuel : Nat,
    p.tokens = ts → df ts 0 p.pos = 0 → flowNesting ts p.pos = 0 → Bound p fuel 3 →
    ((p.peek? = some .blockSequenceStart ∧ parseBlockSequence p fuel = .ok (v,q)) ∨
     (p.peek? = some .blockMappingStart ∧ parseBlockMapping p fuel = .ok (v,q))) →
    df ts 0 q.pos = 0

lemma root_blocks_iff_balance {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) : RootBlockEnds ts ↔ RootBlockBalance ts := by
  constructor
  · intro he p q v f ht hb hf hfu h
    exact boundary_block_zero hs (he p q v f ht hb hf hfu h)
  · intro he p q v f ht hb hf hfu h
    have hz := he p q v f ht hb hf hfu h
    rcases h with ⟨hp,h⟩ | ⟨hp,h⟩
    · exact root_seq_balance_endpoint hs ht hp hb hz h
    · exact root_map_balance_endpoint hs ht hp hb hz h

lemma last_two_from_balance
    (hroot : ∀ input ts, scanFiltered input = .ok ts → RootBlockBalance ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  last_two_from_blocks (fun i t hs => (root_blocks_iff_balance hs).2 (hroot i t hs))

end L4YAML.Tests.Guards.RootBlockBalanceReduction
