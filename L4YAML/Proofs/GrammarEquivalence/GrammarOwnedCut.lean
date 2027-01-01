module
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOriginAlignment
namespace L4YAML.Tests.Guards.GrammarOwnedCut


/-- Exact source literal and the physical endpoint of a native indicator.
The scanner's indentation stack is retained, even across a nested flow
open or close. This is consumed by the continuing source layout scope. -/
def NativeLiteralReceipt (p t : ScannerState) (c : Char) : Prop :=
  ∃ q r, ScannerSurfCorr p q ∧ GLit c q r ∧ ScannerSurfCorr t r ∧ t.indents=p.indents





end L4YAML.Tests.Guards.GrammarOwnedCut
