module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutQuoteFloor
public import L4YAML.Proofs.GrammarEquivalence.StreamFusion

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutQuoteFloor
namespace L4YAML.Tests.Guards.StreamQuoteFloor
/-- Both branches use the exact common grammar source + native quote walk. -/
lemma quotes {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    (c='"' → ∀ e, scanDoubleQuoted (adOf p)=.error e → e.ctorIdx≠20) ∧
    (c='\'' → ∀ e, scanSingleQuoted (adOf p)=.error e → e.ctorIdx≠20) := by
  constructor
  · intro h e he
    subst c
    have h' : scanNextToken_dispatchContent (adOf p) '"'=.error e := by
      simp [scanNextToken_dispatchContent,he,bind,Except.bind,pure,Except.pure]
    exact (member_quote_safe hm path hp (.inl rfl) e h').1
  · intro h e he
    subst c
    have h' : scanNextToken_dispatchContent (adOf p) '\''=.error e := by
      simp [scanNextToken_dispatchContent,he,bind,Except.bind,pure,Except.pure]
    exact (member_quote_safe hm path hp (.inr rfl) e h').1
end L4YAML.Tests.Guards.StreamQuoteFloor
