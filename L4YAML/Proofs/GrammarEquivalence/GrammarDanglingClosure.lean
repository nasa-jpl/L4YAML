module
public import L4YAML.Proofs.GrammarEquivalence.GrammarDanglingStream
public import L4YAML.Proofs.GrammarEquivalence.GrammarBareOwnerTail

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarPropertyStreamRun
open L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedKeyExec L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram (HeldLine reservation_line_of_oneLine)
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarMapSibling L4YAML.Tests.Guards.GrammarSequenceSibling
open L4YAML.Tests.Guards.GrammarCollectionLanding L4YAML.Tests.Guards.GrammarFrameRetention
open L4YAML.Tests.Guards.GrammarBareOwnerTail
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarLayoutStreamRun (member_preprocess_nonhash)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.GrammarDanglingBody (DCursor BlockGood)
open L4YAML.Tests.Guards.GrammarDanglingStream (DStreamCursor)
namespace L4YAML.Tests.Guards.GrammarDanglingClosure
open BareDocumentAtStep
open GrammarBareClosure (held_flag)

lemma mid_clean {s p : ScannerState} (h : danglingNodePos? s=none) :
    Ok false (scanNextToken_checkDanglingNode s p) := by
  unfold scanNextToken_checkDanglingNode
  rw [h]
  split <;> exact ok_ok ()

lemma mid_flow {s p : ScannerState} (h : s.inFlow=true) :
    Ok false (scanNextToken_checkDanglingNode s p) :=
  mid_clean (by simp [danglingNodePos?,h])

lemma body_mid {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hcur : DCursor i s b e) :
    Ok false (scanNextToken_checkDanglingNode s p) := by
  cases hcur with
  | block _ _ _ _ _ _ hg => exact mid_clean hg.2
  | flow hcut _ _ _ _ _ => exact mid_flow (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega)
  | key hk hcolon hl hb hheld hline hprog ht hh hkeysrc henv hor hfloor hhist hmap =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := GrammarLicensedExecution.lit_sepStop hl (by decide)
      have hcorr := prepared_corr path hp hbc.aligned (skipSep_stop hstop) (member_preprocess_nonhash hm path hp)
      simp [scanNextToken_checkDanglingNode,held_flag hheld hlin hp hcorr]
      exact ok_ok ()
    · have hstop := productive_sepStop (KeyProductive.source (A:=fun _ => True) hprod)
      have hcorr := prepared_corr path hp hba.aligned (skipSep_stop hstop) (member_preprocess_nonhash hm path hp)
      simp [scanNextToken_checkDanglingNode,held_flag hheld hlin hp hcorr]
      exact ok_ok ()
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact mid_flow (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega)

lemma member_mid {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    Ok false (scanNextToken_checkDanglingNode s p) := by
  cases GrammarDanglingStream.stream_cursor hm path with
  | boundary hb _ _ => exact mid_clean hb.good.2
  | body _ _ _ hcur _ _ _ _ => exact body_mid hm path hp hcur

lemma key_not_eof {i : String} {s : ScannerState} {q key colon after : SurfPos} {A : Warrant}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok none)
    (hb : AtBoundary i s A q) (hline : LineSpan key q)
    (hprog : KeyProgram key q colon) (hl : GLit ':' colon after) : False := by
  have hex := RefusalEndReceipt.exhausted_of_scan_none path hs
  unfold RefusalFlowEnd.Exhausted at hex
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
    rw [←hbc.aligned,hstop] at hex
    cases hl
    simp at hex
  · have hstop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=fun _ => True) hprod))
    rw [←hba.aligned,hstop] at hex
    have hsub := (key_suffix hrest).trans hprod.line.suffix
    have hle := hsub.length_le
    rw [hex] at hle
    cases hl
    simp at hle

lemma eof_clean {s : ScannerState} (h : danglingNodePos? s=none) :
    Ok false (scanLoop_checkDanglingNode s) := by
  simp [scanLoop_checkDanglingNode,h]
  exact ok_ok ()

lemma member_end {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hs : scanNextToken s=.ok none) :
    Ok false (scanLoop_checkDanglingNode s) := by
  cases GrammarDanglingStream.stream_cursor hm path with
  | boundary hb _ _ => exact eof_clean hb.good.2
  | body _ _ _ hcur _ _ _ _ =>
    cases hcur with
    | block _ _ _ _ _ _ hg => exact eof_clean hg.2
    | flow hcut _ _ _ _ _ => exact (collection_eof_impossible path hcut hs).elim
    | key _ _ hl hb _ hline hprog _ _ _ _ _ _ _ _ =>
      exact (key_not_eof path hs hb hline hprog hl).elim
    | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact (collection_eof_impossible path hcut hs).elim

lemma leaf36_universal : ScansAt 36 :=
  leaf36_reduces GrammarBareClosure.member_bare member_mid GrammarFirstDash.member_dash member_end

end L4YAML.Tests.Guards.GrammarDanglingClosure
