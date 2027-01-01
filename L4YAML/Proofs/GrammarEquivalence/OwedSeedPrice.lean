/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit

/-!
# Item 940 — `OwedSeed` from three goals

`SeedSurf`, `SeedMark` and `SeedHead` are stated here and `owedSeed_of` derives `OwedSeed` from them; item 942 proves the
three in `Tests/Guards/Proofs/OwedSeedProof.lean`.  The rows on each text are in `Tests/AdversarialInstantiation/OwedSeedPrice.lean`.

**Rule 8.**  `cs`, `s₀`, `f` are surface positions; `surf`, `parkOf`, `propsOf`, `levelsOf` and `flowLevel` project the
scanner state.  No goal ranges over the scan's history.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedSeedPrice
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit (LastPlain)

/-- The start of the text behind one leading byte order mark. -/
def behindMark : List Char → SurfPos
  | '\uFEFF' :: r => ⟨r, 0⟩
  | cs => ⟨cs, 0⟩

/-- The seed's cursor stands behind one leading mark, at column 0; every input. -/
def SeedSurf : Prop := ∀ i, surf i (scanSeed i) = behindMark i.toList

/-- Where a stream follows its prefix, comments alone lead from behind the mark to it (so a prefix that leaves a
mark in front of the stream is refused). -/
def SeedMark : Prop := ∀ (cs : List Char) (s₀ f : SurfPos) (ev : List Event), SLDocumentPrefix ⟨cs, 0⟩ s₀ →
  Chain true s₀ f ev → f.chars = [] → GStar SLComment (behindMark cs) s₀

/-- The seed is parked behind the stream's start, with no property, no level and no flow collection open; every input. -/
def SeedHead : Prop := ∀ i, parkOf (scanSeed i) = .streamStart ∧ propsOf (scanSeed i) = [] ∧
  levelsOf (scanSeed i) = [] ∧ (scanSeed i).flowLevel = 0

/-! ## The glue -/

/-- The `start` field is vacuous at the seed: its one token ends no node. -/
lemma seed_not_pending (i : String) : ¬ OwedStatement.Pending (scanSeed i) := by
  obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
  refine (LastPlain.of_last (l := []) (v := .streamStart) ?_ (by decide) (by rfl) (by rfl)).not_pending
  simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, ht, hv]

/-- The `here` field at the seed of a string of the language, from the three goals. -/
lemma seed_cursor (hS : SeedSurf) (hM : SeedMark) (hH : SeedHead) {i : String} (m : ∃ ev, TraceOf i ev) :
    Cursor i (scanSeed i) := by
  obtain ⟨ev, col, h⟩ := m
  obtain ⟨s₀, hpre, k⟩ := stream_chain h
  have hch := k (.nil false _)
  have hend : (⟨[], col⟩ : SurfPos).chars = [] := rfl
  obtain ⟨e, hr⟩ := (OwedHere.chain_rest (Chain.comments (hM _ _ _ _ hpre hch hend) hch)).2
  obtain ⟨hk, hp, hl, hf⟩ := hH i
  cases hr; rename_i hc hr
  cases hr; rename_i a e _ hd hr
  have hh : OwedStatement.Head i (scanSeed i) (behindMark i.toList) a e := by
    simpa [OwedStatement.Head, BlockHead, Node, hf, hp, hk] using
      TSeq.mk (P := Lift SLDocumentPrefix) _ _ _ _ _ ⟨.comments _ _ hc.1, rfl⟩ hd
  exact ⟨_, _, by rw [hS i, hl]; exact .mk _ _ _ _ _ hh (.mk _ _ _ _ _ ⟨rfl, rfl⟩ hr), hend⟩

/-- **`OwedSeed` from the three goals.** -/
lemma owedSeed_of (hS : SeedSurf) (hM : SeedMark) (hH : SeedHead) : OwedSeed := fun i m =>
  ⟨owed_indent .seed, owed_flow .seed, seed_cursor hS hM hH m, fun h => absurd h (seed_not_pending i)⟩

end L4YAML.Tests.Guards.OwedSeedPrice
