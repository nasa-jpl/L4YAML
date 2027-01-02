module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalFlowHead
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedQuoteSeek
public import L4YAML.Proofs.GrammarEquivalence.DoubleQuotedWalk
public import L4YAML.Proofs.GrammarEquivalence.ScanRaised
public import L4YAML.Proofs.GrammarEquivalence.OwedHere
public import L4YAML.Proofs.GrammarEquivalence.RefusalLocal
public import L4YAML.Proofs.GrammarEquivalence.DoubleQuotedWalk
public import L4YAML.Proofs.Production.Acceptance.Quoted
public import L4YAML.Proofs.GrammarEquivalence.GrammarSourceQuote

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarRenewalStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex read_seek)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal

open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.GrammarRenewalQuote


lemma prepared_corr {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (halign : skipSep q=skipSep (surf i s)) (hstop : skipSep q=q) (hhash : c≠'#') :
    ScannerSurfCorr p q := by
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨a,hcorr,hskip⟩ := land_skip hsp hp
  have he : skipSep (surf i s)=a := by
    rw [surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hcorr hhash]
  have hq : q=a := hstop.symm.trans (halign.trans he)
  subst q; exact hcorr














end L4YAML.Tests.Guards.GrammarRenewalQuote
