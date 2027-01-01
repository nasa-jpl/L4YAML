module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowLayout
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedDispatch

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFlowLayoutNative

/-- The source floor is scoped to one complete outer flow span. A saved
native outer block owner is strictly below the source floor; both stay fixed
while inside the span. The cut tolerates scanner-borrowed separator bytes. -/
def LayoutCut (i : String) (s : ScannerState) : Prop :=
  ∃ (n : Nat) (q f : SurfPos), (s.currentIndent : Int) < (n : Int) ∧ n ≤ q.col ∧
    Path n q f ∧ skipSep q=skipSep (surf i s) ∧ skipSep q ≠ skipSep f

/-- A prepared native noncomment landing inherits the exact source floor,
with no externally provided physical column inequality. -/
lemma prepared_floor {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : LayoutCut i s)
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hhash : c ≠ '#') : (p.currentIndent : Int) < (p.col : Int) := by
  obtain ⟨n,q,f,hi,hq,hPath,hs,hne⟩ := h
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨landing,hc,hskip⟩ := land_skip hsp hp
  have hland : skipSep q=landing := by
    rw [hs,surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hc hhash]
  have hcol := flow_landing_ge hPath hq hne
  rw [hland] at hcol
  have hpc := hc.2
  have hpi := L4YAML.Tests.Guards.GrammarRootFlow.prep_flow_indent hf hp
  rw [hpi]
  omega



open L4YAML.Proofs.Serialization.TraceOf (TFlowSequence TFlowMapping)
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)



end L4YAML.Tests.Guards.GrammarFlowLayoutNative
