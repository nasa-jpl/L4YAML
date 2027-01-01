module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleNative

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarRoleGrammar
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarRoleCut

/-- Outside a flow collection, block token emissions can change the last
real token. Inside flow, the previous syntactic role must agree exactly. -/
def RoleRel (stack : List Bool) (r u : Role) : Prop := stack = [] ∨ r = u

lemma RoleRel.rfl' (stack : List Bool) (r : Role) : RoleRel stack r r := Or.inr rfl
lemma RoleRel.trans {stack : List Bool} {a b c : Role}
    (h : RoleRel stack a b) (h' : RoleRel stack b c) : RoleRel stack a c := by
  rcases h with h | rfl
  · exact Or.inl h
  · exact h'





open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)


end L4YAML.Tests.Guards.GrammarRoleCut
