module
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativePhaseStack

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape
open L4YAML.Tests.Guards.GrammarEntryPhaseGrammar
open L4YAML.Tests.Guards.GrammarEntryPhaseCut
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase



open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)



end L4YAML.Tests.Guards.GrammarAlignedEntryPhase

namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase
open L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)

def SourceColonFollower (r : SurfPos) : Prop :=
  r.chars[1]?.all (fun c => isBlankBool c || isFlowIndicatorBool c) = true


end L4YAML.Tests.Guards.GrammarAlignedEntryPhase

namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase

end L4YAML.Tests.Guards.GrammarAlignedEntryPhase

namespace L4YAML.Tests.Guards.GrammarAlignedEntryPhase
open L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (flow_agrees)

lemma adOf_flow_prep {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) : adOf p = p := by
  have ha : s.allowDirectives = false := by
    cases he : s.allowDirectives
    · rfl
    · have hn := ((L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).arm he).1
      rw [hf] at hn
      cases hn
  have hpa := L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp
  simp [adOf,hpa,ha]

lemma colon_adjacency {p : ScannerState} (hc : isValueCandidate p = true) :
    scanNextToken_checkFlowAdjacency p ':' = .ok () := by
  simp [scanNextToken_checkFlowAdjacency,hc]
  split <;> simp_all

lemma colon_dispatch_value {p t : ScannerState}
    (hsel : isValueCandidate p = true)
    (hd : scanNextToken_dispatchBlockIndicators p ':' = .ok (some t)) :
    scanValue p = .ok t := by
  simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,hsel] at hd
  split at hd <;> simp_all


end L4YAML.Tests.Guards.GrammarAlignedEntryPhase
