module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFollower
public import L4YAML.Proofs.GrammarEquivalence.GrammarOuterTrailing

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarPropertyLexical
namespace L4YAML.Tests.Guards.GrammarAliasTrailing

lemma alias_raw_trailing {p : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (h : SCNsAliasNode q r)
    (ht : TrailingEnd r) :
    ∃ t, scanAnchorOrAlias p false=.ok t ∧ ScannerSurfCorr t r ∧
      validateTrailingContent t t.inputEnd=.ok () ∧
      ∀ e, validateAliasClose t=.error e → e.ctorIdx≠30 := by
  have hpos := L4YAML.Proofs.StreamAccum.aliasNode_col_pos h
  cases h with
  | mk rest col f hname hmax =>
    obtain ⟨t,name,hr,htcorr,_⟩ := scanAnchorOrAlias_accepts p false hc
      (GLit.mk (ch:='*') rest col) hname (gnot_max hmax) (by decide) (by decide)
    have hv := validateTrailingContent_accepts t _ _ htcorr (ht hpos)
    refine ⟨t,hr,htcorr,hv,?_⟩
    intro e he
    unfold validateAliasClose at he
    split at he
    · cases he
    · simp only [hv,bind,Except.bind,pure,Except.pure] at he
      split at he
      · cases he; change 36≠30; decide
      · cases he

end L4YAML.Tests.Guards.GrammarAliasTrailing
