module
public import L4YAML.Proofs.GrammarEquivalence.TopBlockPayer
public import L4YAML.Proofs.GrammarEquivalence.FlowCloseReduction

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.DocumentProgress
open L4YAML.Tests.Guards.TopBlockPayer
open L4YAML.Tests.Guards.FlowCloseReduction
namespace L4YAML.Tests.Guards.ShapeFrontierAll

lemma shape27_from_closers
    (hclosers : ∀ input ts, scanFiltered input = .ok ts → FlowClosers ts) : ShapeAt 27 :=
  fun input ts e hs hp he => (expectedToken_unraised hs (hclosers input ts hs) false e hp he).elim


end L4YAML.Tests.Guards.ShapeFrontierAll
