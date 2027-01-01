module
public import L4YAML.Proofs.GrammarEquivalence.QuotedMarkerWalk
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowValueReady

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarRenewalStreamPlan
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarLicensedKeyExec L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarOuterTrailing L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarFlowValueReady
namespace L4YAML.Tests.Guards.GrammarBlockColonLine

lemma plain_no_candidate {n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos}
    (h : SNsPlain n ctx q r) (hh : q.chars.head?=some ':') (hc : ScannerSurfCorr p q) (hf : p.inFlow=false)
    (hsel : isValueCandidate (adOf p)=true) : False := by
  obtain ⟨c,rest,hq,hf'⟩ := plain_facts h
  rw [hq] at hh
  simp at hh; subst c
  have hcand := (block_candidate (ad_corr hc) hq (ad_noflow hf)).2.2
  rw [hcand,hf'.attached (.inr (.inr rfl))] at hsel
  cases hsel

lemma ordinary_no_colon {q r : SurfPos} (h : Ordinary q r) (hh : q.chars.head?=some ':') : False := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh
    | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; simp at hh
  · rcases h.head_strict.1 with he|he <;> rw [he] at hh <;> contradiction








lemma floor_colon_ready {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh (by decide)
    cases kind <;> cases hl <;> simp at hhead
  · have hdep := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    exact floor_value_ready path h hf hend hp hsel

lemma collection_colon_ready {i : String} {s p : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  cases h with
  | seq hl ht => exact floor_colon_ready path (kind:=true) ht hl hp hsel
  | map hl ht => exact floor_colon_ready path (kind:=false) ht hl hp hsel

lemma native_flow_colon_ready {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel≠0)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hsel : isValueCandidate (adOf p)=true) :
    scanValueValidate (scanValueClearKey (adOf p))=.ok () := by
  cases stream_cursor hm path with
  | boundary hb _ _ => exact (hz hb.depth).elim
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ => exact (hz hb.depth).elim
    | flow ht _ _ => exact collection_colon_ready path ht hp hsel
    | key _ _ _ hb _ _ _ _ => exact (hz hb.depth).elim
    | keyFlow _ _ _ ht _ _ _ _ _ => exact collection_colon_ready path ht hp hsel

end L4YAML.Tests.Guards.GrammarBlockColonLine
