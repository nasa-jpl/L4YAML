module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowCommon
public import L4YAML.Proofs.Scanner.DirectiveReplay

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarFlowCommon
namespace L4YAML.Tests.Guards.GrammarFlowDirective

/-- Pending directives are impossible at an actual reached flow state.
This composes the original token replay and its directive invariant. -/
lemma prefix_flow_no_directives {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow = true) : s.directivesPresent = false := by
  cases hd : s.directivesPresent
  · rfl
  · have ha := (dirInv_of_prefix path).2.dpAD hd
    have hn := (L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).arm ha
    simp [hf] at hn


end L4YAML.Tests.Guards.GrammarFlowDirective
