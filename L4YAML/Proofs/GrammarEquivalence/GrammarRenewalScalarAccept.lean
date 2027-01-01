module
public import L4YAML.Proofs.GrammarEquivalence.BlockScalarSourceAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalScalarHeader

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
open L4YAML.Tests.Guards.GrammarRenewalFlowHead (collection_no_block_scalar)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote
open L4YAML.Tests.Guards.GrammarScalarHeader
open L4YAML.Tests.Guards.GrammarRenewalScalarHeader
open L4YAML.Tests.Guards.BlockScalarSourceAccept
namespace L4YAML.Tests.Guards.GrammarRenewalScalarAccept

def NativeStop (p : ScannerState) (c : Char) : Prop :=
  ∃ q z, ScannerSurfCorr (adOf p) q ∧ blockScalarStop (max 0 ((adOf p).currentIndent+1)).toNat q=some z

lemma productive_native_stop {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive A B m n q r) (hc : HeaderChar c) :
    NativeStop p c := by
  have hsource := scheduled_productive hprod
  have hstop := skipSep_stop (productive_sepStop hsource)
  have hh := prepared_head path hp hb.aligned hstop (nonhash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (nonhash hc)
  cases hprod with
  | ordinary ho => exact (ordinary_not_header ho hh hc).elim
  | nodePlain _ _ hg _ _ => exact (plain_not_header (ctx:=.flowOut) hg hh hc).elim
  | literal ha hcu h hEnd =>
    have hf := (prepared_floor_at_custody (hb.env _ ha) hcu hb.aligned hcorr hp).1
    obtain ⟨z,hz,_,_⟩ := hEnd
    exact ⟨q,z,ad_corr hcorr,by rw [←hf] at hz; exact hz⟩
  | folded ha hcu h hEnd =>
    have hf := (prepared_floor_at_custody (hb.env _ ha) hcu hb.aligned hcorr hp).1
    obtain ⟨z,hz,_,_⟩ := hEnd
    exact ⟨q,z,ad_corr hcorr,by rw [←hf] at hz; exact hz⟩
  | dash _ h _ | question _ h _ | explicitColon _ h _ | emptyColon _ h _ => cases h; simp at hh; subst c; simp [HeaderChar] at hc
  | implicitPair _ hk hcol hplan hl =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (nonhash hc)
      cases hl; simp at hhead; subst c; simp [HeaderChar] at hc
    · exact (key_productive_not_header path hp hba hkey hc).elim

lemma body_next_stop {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : HeaderChar c) :
    AtBoundary i s (RootEnv b) e ∨ NativeStop p c := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_native_stop path hp hba hprod hc)
  | flow ht _ _ => exact (collection_no_block_scalar path ht hp hc).elim
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop (nonhash hc)
      cases hl; simp at hh; subst c; simp [HeaderChar] at hc
    · exact (key_productive_not_header path hp hba hprod hc).elim
  | keyFlow _ _ _ ht _ _ _ _ _ => exact (collection_no_block_scalar path ht hp hc).elim

lemma boundary_stop {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : HeaderChar c) : NativeStop p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (nonhash hc)
    rw [hend] at hh; cases hh
  | trivia hsub he _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix⟩
  | directive hm _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (nonhash hc)
    simp at hh; subst c; simp [HeaderChar] at hc
  | start hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (nonhash hc)
    simp at hh; subst c; simp [HeaderChar] at hc
  | finish hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (nonhash hc)
    simp at hh; subst c; simp [HeaderChar] at hc
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin
    rcases body_next_stop path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

lemma native_stop_at_member {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : HeaderChar c) : NativeStop p c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_stop path hp ht he hb hc
  | body _ _ _ hcur ht he hsub =>
    rcases body_next_stop path hcur hp hc with hd|hn
    · exact boundary_stop path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩ hc
    · exact hn

lemma native_scalar_accept {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : HeaderChar c) :
    ∃ t, scanBlockScalar (adOf p)=.ok t := by
  obtain ⟨q,z,hcorr,hstop⟩ := native_stop_at_member hm path hp hc
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base
  have hb' : L4YAML.Proofs.IndentStackBase.SentinelBase (adOf p) := by unfold adOf; split <;> exact hb
  have hlo := currentIndent_ge_of_base hb' hcorr
  exact block_scalar_accept hcorr hc hpk hlo hstop (native_header_consumes hm path hp hc)

end L4YAML.Tests.Guards.GrammarRenewalScalarAccept
