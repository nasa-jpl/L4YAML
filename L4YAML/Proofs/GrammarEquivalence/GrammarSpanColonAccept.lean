module
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryPhaseTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarKeyLineWitness
public import L4YAML.Proofs.GrammarEquivalence.GrammarPhaseFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower adOf_flow_prep colon_adjacency colon_dispatch_value)


open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSpanColonAccept




def LineGuard (s : ScannerState) : Prop :=
  s.simpleKey.possible = true → s.isInFlowSequence = true →
    s.explicitKeyLine = none → s.simpleKey.pos.line = s.line





end L4YAML.Tests.Guards.GrammarSpanColonAccept

namespace L4YAML.Tests.Guards.GrammarSpanColonAccept
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.FlowAdjacency



end L4YAML.Tests.Guards.GrammarSpanColonAccept
