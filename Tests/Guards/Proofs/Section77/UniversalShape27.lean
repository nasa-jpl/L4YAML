import Tests.Guards.Proofs.Section77.FlowValueWitness
import Tests.Guards.Proofs.Section77.ShapeFrontierAll
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.ShapeFrontierAll
open L4YAML.Tests.Guards.FlowValueWitness
namespace L4YAML.Tests.Guards.UniversalShape27
/-- Section 7.7's parser shape.27 is unconditionally paid on actual scanner
output: the parser cannot raise the expected-token error. -/
theorem shape27 : ShapeAt 27 :=
  shape27_from_closers (fun _ _ hs => universal_flow_closers hs)
end L4YAML.Tests.Guards.UniversalShape27
