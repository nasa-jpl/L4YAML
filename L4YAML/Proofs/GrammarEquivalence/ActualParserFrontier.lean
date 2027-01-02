module
public import L4YAML.Proofs.GrammarEquivalence.ActualMapNodeClosure
public import L4YAML.Proofs.GrammarEquivalence.RootBlockBalanceReduction

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.ActualMapNodeClosure
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.ActualMappingKey
open L4YAML.Tests.Guards.RootBlockBalanceReduction
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.ActualParserFrontier

/-- The root's original balance obligation follows from one shared
reachable scanner empty-head law. The actual recursive parser, including
its mapping and indentationless branches, is fully composed. -/
lemma root_balance_from_empty_head {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (hSafe : EmptyHeadSafe ts) : RootBlockBalance ts := by
  intro p q v fuel ht hb hf hfu h
  obtain ⟨he,hm⟩ := children_from_empty_head hs hSafe fuel
  exact root_balance_from_steps hs he (mapping_step_from_child hs hm) ht hb hf hfu h

/-- Exact remaining ShapeAt goals, not a surrogate theorem. -/
lemma last_two_from_empty_head
    (hSafe : ∀ input ts, scanFiltered input = .ok ts → EmptyHeadSafe ts) : ShapeAt 30 ∧ ShapeAt 36 :=
  last_two_from_balance (fun i t hs => root_balance_from_empty_head hs (hSafe i t hs))

end L4YAML.Tests.Guards.ActualParserFrontier
