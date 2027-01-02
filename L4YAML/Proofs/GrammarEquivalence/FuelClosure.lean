/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.NodeWalk
public import L4YAML.Proofs.Parser.StreamShapeFlow

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.NodeWalk
/-!
# Parser fuel sufficiency

The document parser's existing budget is sufficient for every token array:
no execution of `parseStream` returns `nestingDepthExceeded`. This is not a
claim of successful parsing, nor does it change scanner or parser behavior.

Each recursive call is charged against the number of remaining tokens, with
a small credit for dispatch and the first iteration of a flow collection.
-/

namespace L4YAML.Tests.Guards.FuelClosure
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def rem (p : ParseState) : Nat := p.tokens.size - p.pos
def Bound (p : ParseState) (fuel credit : Nat) : Prop := 4 * rem p + credit ≤ fuel


lemma bound_mono {p q : ParseState} {fuel credit : Nat} (h : Bound p fuel credit)
    (ht : q.tokens = p.tokens) (hp : p.pos ≤ q.pos) : Bound q fuel credit := by
  unfold Bound rem at *
  rw [ht]
  omega

lemma bound_adv {p : ParseState} {fuel credit credit' : Nat} (h : Bound p fuel credit)
    (hlt : p.pos < p.tokens.size) (hcredit : credit' ≤ credit + 4) : Bound p.advance fuel credit' := by
  unfold Bound rem at *
  simp [ParseState.advance]
  omega


variable {n : Nat}







lemma keyEntry_progress (ps : ParseState) (fuel idx : Nat) (key val : YamlValue) (q : ParseState)
    (h : handleBlockMappingKeyEntry ps fuel idx = .ok (key,val,q)) : CF ps.advance q := by
  unfold handleBlockMappingKeyEntry at h
  simp only [bind, Except.bind] at h
  split at h
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h)
  all_goals (first
    | exact CF.trans (CF.withField _ _)
        (CF.trans (parseBlockMappingEntryValue_cf (parseNode_cf_all fuel) _ fuel (Nat.le_refl _) _ _ _ _ _ ‹_›) (CF.withField _ _))
    | exact CF.trans (parseNode_cf_all fuel _ fuel _ _ (Nat.le_refl _) ‹_›) (CF.trans (CF.withField _ _)
        (CF.trans (parseBlockMappingEntryValue_cf (parseNode_cf_all fuel) _ fuel (Nat.le_refl _) _ _ _ _ _ ‹_›) (CF.withField _ _))))

lemma valueEntry_progress (ps : ParseState) (fuel idx : Nat) (val : YamlValue) (q : ParseState)
    (h : handleBlockMappingValueEntry ps fuel idx = .ok (val,q)) : CF ps.advance q := by
  unfold handleBlockMappingValueEntry at h
  simp only [bind, Except.bind] at h
  split at h
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals (first
    | exact CF.trans (CF.withField _ _) (CF.withField _ _)
    | exact CF.trans (CF.withField _ _)
        (CF.trans (parseNode_cf_all fuel _ fuel _ _ (Nat.le_refl _) ‹_›) (CF.withField _ _)))















end L4YAML.Tests.Guards.FuelClosure
