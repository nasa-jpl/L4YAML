module
public import L4YAML.Proofs.Serialization.TraceOf.LeafBridge
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
public import L4YAML.Proofs.Production.ScalarProduction

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.GrammarActualStops




lemma tagStop_of_property_follower {t : ScannerState} {r : SurfPos}
    (hc : ScannerSurfCorr t r) (h : propertyScanFollowerOk (.ok t) = true) : TagStop r := by
  unfold propertyScanFollowerOk at h
  simp only [Bool.or_eq_true] at h
  obtain ⟨cs,col⟩ := r
  cases cs with
  | nil => trivial
  | cons x rest =>
    have hp : t.peek? = some x := (peek_eq_head_of_corr hc).trans rfl
    refine ⟨?_,?_⟩ <;> intro he <;> subst x
    all_goals rcases h with h | h
    all_goals simp [propertyFollowerOk,verbatimKeyColonOk,hp,isWhiteSpaceBool,isLineBreakBool,
      isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at h

end L4YAML.Tests.Guards.GrammarActualStops
