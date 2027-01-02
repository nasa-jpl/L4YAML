/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedSeedPrice

/-!
# Item 942 — `OwedSeed` proved

The three goals of `Tests/Guards/Proofs/OwedSeedPrice.lean`, each at its text, and `owedSeed` with no premise.  `SeedSurf` and
`SeedHead` hold of every input; `SeedMark` spends the stream its own premise reads.  `OwedSeed` says nothing about a step
of the scan: `OwedStepFree` stays open, and no declaration reads `owedSeed`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedSeedPrice
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf scanSeed_depth0)
open L4YAML.Tests.Guards.OwedStatement

/-- `SeedSurf`: the seed consumes the mark it peeks. -/
lemma seedSurf : SeedSurf := by
  intro i
  refine OwedHere.surf_of_corr (OwedHere.input_of_prefix .seed) ?_
  have h0 : ScannerSurfCorr ((ScannerState.mk' i).emit .streamStart) ⟨i.toList, 0⟩ := by
    have h := initial_corr i i.toList (chars_from_zero_toList i)
    exact ⟨h.chars_from, h.col_eq, h.end_eq, h.input_prefix, h.indent_cols_nonneg, h.line_col⟩
  unfold scanSeed
  split
  · rename_i hpk
    have hmore := peek_some_hasMore _ _ hpk
    obtain ⟨rest, hr⟩ := peek_some_chars _ _ '\uFEFF' h0 hpk
    simp only at hr
    rw [hr] at h0 ⊢
    obtain ⟨⟨cs, cl⟩, hc, hcol⟩ := consumeBOM_corr _ rest h0 hmore hr
    have ha := advance_non_newline_corr _ '\uFEFF' rest h0 hmore (by decide) (by decide)
    obtain rfl := CharsFromOffset_unique hc.chars_from ha.chars_from
    obtain rfl := hcol
    exact hc
  · rename_i hpk
    unfold behindMark
    split
    · rename_i h; rw [h] at h0; exact absurd (L4YAML.Proofs.Acceptance.peek_of_corr h0).1 hpk
    · exact h0

/-- `SeedHead`: the seed holds one token, the stream's start. -/
lemma seedHead : SeedHead := by
  intro i
  obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
  have hp : propsOf (scanSeed i) = [] := by simp [propsOf, ht, hv, YamlToken.isNodeProperty]
  refine ⟨by simp [parkOf, hp, ht, hv, YamlToken.isNodeProperty, isDirective], hp, ?_, (scanSeed_depth0 i).1⟩
  unfold levelsOf scanSeed
  split
  · simp only [ScannerState.consumeBOM, ScannerState.advance]
    repeat' split
    all_goals rfl
  · rfl

/-- `SeedMark`: a mark left in front of the stream is no head of one. -/
lemma seedMark : SeedMark := by
  intro cs s₀ f ev hpre hch hf
  cases hpre with
  | bom rest _ _ hg => exact hg
  | comments _ _ hg =>
    unfold behindMark
    split
    · rename_i r
      refine (chain_noBom docDet hch hf ?_).elim
      rw [← gstar_slComment_skip hg]; exact ⟨'\uFEFF', r, 0, by simp +decide [skipSep, skip], rfl⟩
    · exact hg

/-- **The forward `scans` relation holds at the seed of every string of the language.** -/
lemma owedSeed : OwedSeed := owedSeed_of seedSurf seedMark seedHead

end L4YAML.Tests.Guards.OwedSeedPrice
