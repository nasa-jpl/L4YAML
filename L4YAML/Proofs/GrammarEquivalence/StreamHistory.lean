module
public import L4YAML.Proofs.GrammarEquivalence.StreamStamp
public import L4YAML.Proofs.GrammarEquivalence.StreamFresh
public import L4YAML.Proofs.GrammarEquivalence.StreamLanding
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardSource
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus
public import L4YAML.Proofs.GrammarEquivalence.UniversalShape27
public import L4YAML.Proofs.GrammarEquivalence.FuelClosure
public import L4YAML.Proofs.GrammarEquivalence.ActualTripleSeparation
public import L4YAML.Proofs.GrammarEquivalence.KeyContentComplete

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.StreamGuardWalk L4YAML.Tests.Guards.StreamGuardSource
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
namespace L4YAML.Tests.Guards.StreamSites


open L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarStreamClosure

def LineHistory : Prop :=
  ∀ i s p c, Member i → ScanPrefix i s → Reach s p c →
    let a := adOf p
    a.inFlow=false →
    ((((c='-' ∧ isBlockEntryCandidate a=true) ∨
       (c='?' ∧ isKeyCandidate a=true ∧ flowKeyPredecessorOk a=true ∧ flowKeyFollowerOk a=true)) →
       ¬Clash a) ∧
     (c=':' → isValueCandidate a=true → a.implicitValueLine≠some a.line))


lemma supports (h : LineHistory) (k : Nat) (hk : k=25 ∨ k=26) : ScansAt k := by
  intro i e herr he hm
  obtain ⟨s,path,hx⟩ := refusal_local herr
  rcases hx with hx|⟨hn,hx⟩
  · have hi : IndicatorError e := by unfold IndicatorError; omega
    obtain ⟨p,c,hr,hb⟩ := (step_split hm path hx).2.2 hi
    have hz := block_depth hm path hx hr hb
    have hh := h i s p c hm path hr hz
    rcases site hi hb hz with ⟨_,hg,_,hc⟩|⟨hc,hv,⟨_,_,hl⟩|⟨h42,hs⟩⟩
    · exact hh.1 hg hc
    · exact hh.2 hc hv hl
    · omega
  · have := end_support hm path (stream_eof hm path hn) hn hx
    omega


end L4YAML.Tests.Guards.StreamSites
