module
public import L4YAML.Proofs.GrammarEquivalence.OwedSeedPrice
public import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCoupling
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedSeedPrice
namespace L4YAML.Tests.Guards.OwedSeedClosure


lemma seed_mark : SeedMark := by
  intro cs s f ev hp hc hf
  cases hp with
  | bom rest col s' g => exact g
  | comments _ _ g =>
    cases cs with
    | nil => exact g
    | cons c rest =>
      by_cases he : c = '\uFEFF'
      · subst c
        exfalso
        refine chain_noBom docDet hc hf ?_
        rw [← gstar_slComment_skip g]
        exact ⟨'\uFEFF',rest,0,by simp +decide [skipSep,skip],rfl⟩
      · simp [behindMark,he]
        exact g

lemma seed_surf : SeedSurf := by
  intro i
  have h_init := initial_corr i i.toList (chars_from_zero_toList i)
  have h_emit : ScannerSurfCorr ((ScannerState.mk' i).emit .streamStart) ⟨i.toList,0⟩ :=
    ⟨h_init.chars_from,h_init.col_eq,h_init.end_eq,h_init.input_prefix,h_init.indent_cols_nonneg,h_init.line_col⟩
  have hpk := peek_eq_head_of_corr h_emit
  change ((ScannerState.mk' i).emit .streamStart).peek? = i.toList.head? at hpk
  unfold scanSeed
  rw [hpk]
  cases he : i.toList with
  | nil => simp [he,surf,surfAt,behindMark,dropBytes,ScannerState.mk',ScannerState.emit]
  | cons c rest =>
    by_cases h : c = '\uFEFF'
    · subst c
      have hp : ((ScannerState.mk' i).emit .streamStart).peek? = some '\uFEFF' := by simp [hpk,he]
      have hmore := peek_some_hasMore _ _ hp
      have hlt : 0 < i.utf8ByteSize := by simpa [ScannerState.mk',ScannerState.emit] using hmore
      have hget : String.Pos.Raw.get i ⟨0⟩ = '\uFEFF' := by
        simpa [ScannerState.peek?,ScannerState.mk',ScannerState.emit,hlt] using hp
      change String.Pos.Raw.get i 0 = '\uFEFF' at hget
      simp [hp,surf,surfAt,behindMark,he,ScannerState.consumeBOM,ScannerState.advance,
        ScannerState.mk',ScannerState.emit,hlt,hget,String.Pos.Raw.next,dropBytes]
      have hB : '\uFEFF'.utf8Size ≠ 0 := by decide
      simp [hB]
      cases rest <;> rfl
    · simp [he,h,surf,surfAt,behindMark,dropBytes,ScannerState.mk',ScannerState.emit]


end L4YAML.Tests.Guards.OwedSeedClosure
