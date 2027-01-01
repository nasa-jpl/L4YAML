module
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedQuoteSeek
public import L4YAML.Proofs.GrammarEquivalence.DoubleQuotedWalk

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Demand Need)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction)
open L4YAML.Tests.Guards.GrammarSignificant

open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex read_seek)



open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSourceQuote

/-- A significant original flow fragment at a quote is exactly the grammar
quote production. This consumes the single common source-step zipper. -/
lemma sig_quote {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hf : a ≠ [])
    (hq : skipSep q=q) (hc : q.chars.head?=some c) (hchar : QuoteChar c) :
    a=b ∧ ps=rs ∧ v=.json ∧ Can true .starter u ∧ QuoteLex c q r := by
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp hne _ =>
    rw [hflow] at h hn hp
    rcases read_seek h hn hq hc hchar with ⟨_,he⟩ | ⟨rfl,hl⟩
    · exact False.elim (hne he)
    · cases hp; exact ⟨rfl,rfl,rfl,hn,hl⟩
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hchar with rfl|rfl <;> simp at hc



end L4YAML.Tests.Guards.GrammarSourceQuote
