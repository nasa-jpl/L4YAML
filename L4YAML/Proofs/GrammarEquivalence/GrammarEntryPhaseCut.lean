module
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryPhaseGrammar
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleCut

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
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarEntryPhaseCut






lemma flow_colon_phase {mode : Bool} {act : Action} {p q : Bool}
    (hm : mode = true) (ha : act = .colon ∨ act = .gluedColon)
    (h : PhaseAction mode act p q) : p = false ∧ q = true := by
  subst mode
  rcases ha with rfl | rfl <;> exact h


end L4YAML.Tests.Guards.GrammarEntryPhaseCut
