module
public import L4YAML.Proofs.GrammarEquivalence.StreamQuoteFloor
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutPlainFloor

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutPlainFloor
namespace L4YAML.Tests.Guards.StreamPlainFloor
/-- Use the unified source/layout cursor for the native plain content arm. -/
lemma flow_plain {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hf : (adOf p).inFlow=true)
    (hb : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none)
    (hc : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) :
    ∃ t, scanNextToken_dispatchContent (adOf p) c=.ok t := by
  have hs : s.inFlow=true := by
    simpa [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp] using hf
  exact member_flow_plain_accept hm path hs hp hb hc
end L4YAML.Tests.Guards.StreamPlainFloor
