module
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardSource
public import L4YAML.Proofs.GrammarEquivalence.StreamTail

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarOuterTrailing L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarDocumentEndCut

open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutEntry
open L4YAML.Tests.Guards.GrammarLayoutRoleNext L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram (HeldLine)
open L4YAML.Tests.Guards.GrammarKeyLineWitness L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.StreamGuardSource L4YAML.Tests.Guards.StreamFusion
namespace L4YAML.Tests.Guards.StreamLanding

/-- Only a completed flow node can still matter, at precisely these two observation points. -/
def Observe (s : ScannerState) : Prop :=
  (∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
      scanNextToken_checkDanglingNode s p=.ok () ∧ p.simpleKeyAllowed=true) ∨
  (scanNextToken s=.ok none ∧ s.directivesPresent=false ∧ scanLoop_checkDanglingNode s=.ok ())

def ClosedValue : Prop :=
  ∀ i s, Member i → Joint i s → s.flowLevel=0 → Observe s → underIndentedFlowValuePos? s=none

lemma exact22 : ScansAt 22 ↔ ClosedValue := by
  constructor
  · intro h i s hm j hz ho
    cases hv : underIndentedFlowValuePos? s with
    | none => rfl
    | some v =>
      exfalso
      apply h i (.underIndentedFlowContent v.line v.col) _ rfl hm
      apply site_implies_refusal
      refine ⟨s,j.reached,?_⟩
      rcases ho with ⟨p,c,hp,hd,ha⟩|⟨hn,hd,hg⟩
      · left
        simp only [scanNextToken,hp,bind,Except.bind,hd,scanNextToken_checkFlowValueIndent,ha,hv,ite_true]
      · exact .inr ⟨hn,.inr (.inr (.inr ⟨hz,hd,hg,by simp [scanLoop_checkFlowValueIndent,hv]⟩))⟩
  · intro h i e hr he hm
    obtain ⟨s,path,hx⟩ := refusal_local hr
    have j := joint hm path
    rcases hx with hx|⟨hn,hx⟩
    · obtain ⟨p,c,hp,hd,ha,hv⟩ := (step_split hm path hx).2.1 he
      by_cases hz : s.flowLevel=0
      · rw [h i s hm j hz (.inl ⟨p,c,hp,hd,ha⟩)] at hv; cases hv
      · have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
        simp [underIndentedFlowValuePos?,hf] at hv
    · rcases hx with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hd⟩|⟨hz,hd,hg,hv⟩
      · cases he
      · cases he
      · unfold scanLoop_checkDanglingNode at hd; split at hd <;> cases hd; cases he
      · simp [scanLoop_checkFlowValueIndent,h i s hm j hz (.inr ⟨hn,hd,hg⟩)] at hv


lemma still_held {sc p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c))) (h_line : p.line = sc.line) (ha : sc.simpleKeyAllowed=false) :
    p.simpleKeyAllowed=false := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hl_u : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  have hl : s_skip.line = sc.line := by
    rw [← hl_u, ← h_line, h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have h_ind : s_skip.indents = sc.indents :=
    L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents _ _ h_skip
  have h_col : sc.col ≤ s_skip.col := L4YAML.Proofs.StaleCursorFloor.skipToContent_col_ge_of_line_eq h_skip hl
  have h_ska : s_skip.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at h_skip
    exact skipToContentLoop_allowed_of_line_eq _ h_skip hl
  have hu : s_u.simpleKeyAllowed=false := by
    rcases h_u with rfl|rfl
    · exact h_ska.trans ha
    · exact (L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed _ _).trans (h_ska.trans ha)
  rw [h_save,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
    L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed hu]
  exact hu

lemma unobserved {i : String} {s : ScannerState} {key q : SurfPos} {A : Warrant}
    (hm : Member i) (path : ScanPrefix i s) (hh : HeldLine s key)
    (hb : AtBoundary i s A q) (hl : LineSpan key q) (hstop : skipSep q=q)
    (hne : 0<q.chars.length) : ¬Observe s := by
  rintro (⟨p,c,hp,_,ha⟩|⟨hn,_⟩)
  · have hc := prepared_corr path hp hb.aligned hstop (StreamHash.no_hash_all hm path hp)
    have hat : KeyAt p.input s.simpleKey key := by
      rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
      exact hh.1.1.line
    have hline : s.simpleKey.pos.line=p.line :=
      GrammarLicensedKeyProgram.reservation_line_of_oneLine hat hc hl.suffix.length_le hl.keyLine
    rw [still_held hp (hline.symm.trans hh.2) hh.1.2] at ha
    cases ha
  · have hx := RefusalEndReceipt.exhausted_of_scan_none path hn
    unfold RefusalFlowEnd.Exhausted at hx
    rw [← hb.aligned,hstop] at hx
    simp [hx] at hne

lemma scansAt22 : ScansAt 22 := by
  apply exact22.mpr
  intro i t hm j hz obs
  cases j.reached with
  | seed => exact StreamTail.allowed .seed (by
      unfold scanSeed
      split
      · have adv (s : ScannerState) : s.advance.allowDirectives=s.allowDirectives := by
          unfold ScannerState.advance
          split
          · dsimp only; split <;> first | rfl | split <;> rfl
          · rfl
        exact adv ((ScannerState.mk' i).emit .streamStart)
      · rfl)
  | @step s t path hs =>
    by_cases hz0 : s.flowLevel=0
    · exact StreamTail.outside path hz0 hs
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    cases (joint hm path).layout with
    | boundary hb _ _ => exact (hz0 hb.depth).elim
    | body hd hpos hinside hcur ht he hsub =>
      cases hcur with
      | block hb _ _ _ _ _ => exact (hz0 hb.depth).elim
      | key _ _ _ hb _ _ _ _ _ _ _ _ => exact (hz0 hb.depth).elim
      | flow _ _ hLayout _ _ _ => exact StreamShield.protected_close path (by omega) hz hLayout.2 hs
      | @keyFlow A n key r colon after ev hk hc hl hcut henv hLayout hp hline hprog ht _ _ _ _ =>
        have he := Nat.le_trans (Nat.le_trans (schedule_suffix ht).length_le (glit_suffix hl).length_le)
          (key_suffix hprog).length_le
        rcases step_key_collection path hcut henv hp hline hd (hinside hf) he hs with ⟨hb,hh⟩|⟨hc',_,_⟩
        · have hn : 0<colon.chars.length := by cases hl; simp
          rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
          · exact (unobserved hm (.step path hs) hh hbc hlin (skipSep_stop (lit_sepStop hl (by decide))) hn obs).elim
          · have ha := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
            exact (unobserved hm (.step path hs) hh hba hlin ha
              (Nat.lt_of_lt_of_le hn ((key_suffix hrest).trans hprod.line.suffix).length_le) obs).elim
        · have := collection_depth (.step path hs) hc'
          omega

end L4YAML.Tests.Guards.StreamLanding
