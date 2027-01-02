module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleFlowSeek

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowSync
namespace L4YAML.Tests.Guards.GrammarFlowCommon

lemma inside_landing_guards (s p : ScannerState) (h : s.inFlow = true) :
    LandingGuards s p := by
  constructor
  · simp [scanNextToken_checkDanglingNode,danglingNodePos?,h]
  · simp [scanNextToken_checkFlowValueIndent,underIndentedFlowValuePos?,h]

lemma inside_content_guards (p : ScannerState) (h : p.inFlow = true)
    (hd : p.directivesPresent = false) : ContentGuards p := by
  constructor
  · simp [scanNextToken_checkNoPendingDirectives,hd]
  · simp [scanNextToken_checkBareDocument,h]

lemma inside_structural_none {p : ScannerState} {c : Char}
    (hf : p.inFlow = true) (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hmark : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false)
    (hdir : c ≠ '%') : scanNextToken_dispatchStructural p c = .ok none := by
  unfold scanNextToken_dispatchStructural
  simp only [bind,Except.bind,pure,Except.pure,hf]
  by_cases hz : p.col = 0
  · obtain ⟨hs,he⟩ := hmark hz
    simp [hz,hs,he,hdir,hfloor]; omega
  · simp [hz,hdir,hfloor]


end L4YAML.Tests.Guards.GrammarFlowCommon
