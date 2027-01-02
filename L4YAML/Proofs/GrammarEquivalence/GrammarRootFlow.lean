module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowDirective

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.ScannerWhitespace
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek
open L4YAML.Tests.Guards.GrammarRoleCut
namespace L4YAML.Tests.Guards.GrammarRootFlow




lemma prep_flow_indent {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    p.currentIndent = s.currentIndent := by
  have hf' : 0 < s.flowLevel := by unfold ScannerState.inFlow at hf; simp at hf; exact hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hf' hp
  unfold ScannerState.currentIndent
  rw [hp',saveSimpleKey_preserves_indents,skipToContent_preserves_indents _ _ hw]


end L4YAML.Tests.Guards.GrammarRootFlow
