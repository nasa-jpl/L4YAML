module
public import L4YAML.Proofs.GrammarEquivalence.GrammarAtomicBoundary
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowSuccessfulPart
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockSuccessfulPart

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness


open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart

open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Need)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockScalarSuccess

def ScalarHeader (c : Char) := c='|' ∨ c='>'


/-- For scalar replay the consequential distinction is not all block history,
nor even the exact numeric floor: it is the source stop computed at the
native minimum. A different floor is harmless only when this stop agrees. -/
def FloorStopReceipt (p : ScannerState) (q r : SurfPos) : Prop :=
  ∃ m, blockScalarStop (max 0 ((adOf p).currentIndent+1)).toNat q=some m ∧ skipSep m=skipSep r

lemma receipt_from_source_floor {p : ScannerState} {q r : SurfPos} {n : Nat} {P : SurfPos → SurfPos → Prop}
    (h : BlockScalarEnd P n q r) (hmin : n=(max 0 ((adOf p).currentIndent+1)).toNat) :
    FloorStopReceipt p q r := by
  obtain ⟨m,hstop,_,hc⟩ := h
  exact ⟨m,by rwa [←hmin],sslComments_skip hc⟩






end L4YAML.Tests.Guards.GrammarBlockScalarSuccess
