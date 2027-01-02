module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalStreamRun

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarRenewalStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarAcceptancePlan
namespace L4YAML.Tests.Guards.GrammarRenewalBlockHead








lemma scheduled_productive {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive A B m n q r) : Productive A B q r := by
  cases h with
  | ordinary h => exact .ordinary h
  | nodePlain ha hc hg hcom hf => exact .nodePlain ha hc hg hcom hf
  | literal ha hc hg he => exact .literal ha hc hg he
  | folded ha hc hg he => exact .folded ha hc hg he
  | dash _ hl hf => exact .dash hl hf
  | question _ hl hf => exact .question hl hf
  | explicitColon _ hl hf => exact .explicitColon hl hf
  | emptyColon _ hl hf => exact .emptyColon hl hf
  | implicitPair _ hk hc hp hl => exact .implicitPair hk hc hp hl

lemma prepared_head {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (halign : skipSep q=skipSep (surf i s)) (hstop : skipSep q=q) (hhash : c≠'#') :
    q.chars.head?=some c := by
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨a,hcorr,hskip⟩ := land_skip hsp hp
  have he : skipSep (surf i s)=a := by
    rw [surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hcorr hhash]
  have hq : q=a := hstop.symm.trans (halign.trans he)
  subst q
  exact (peek_eq_head_of_corr hcorr).symm.trans (preprocess_peek_eq s p c hp)






end L4YAML.Tests.Guards.GrammarRenewalBlockHead
