module
public import L4YAML.Proofs.GrammarEquivalence.FlowValueWitness
public import L4YAML.Proofs.GrammarEquivalence.ShapeFrontierAll

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.ShapeFrontierAll
open L4YAML.Tests.Guards.FlowValueWitness
namespace L4YAML.Tests.Guards.UniversalShape27
/-- Section 7.7's parser shape.27 is unconditionally paid on actual scanner
output: the parser cannot raise the expected-token error. -/
lemma shape27 : ShapeAt 27 :=
  shape27_from_closers (fun _ _ hs => universal_flow_closers hs)
end L4YAML.Tests.Guards.UniversalShape27
