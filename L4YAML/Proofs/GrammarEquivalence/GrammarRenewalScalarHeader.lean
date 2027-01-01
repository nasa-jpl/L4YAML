module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalQuote
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyLexical
public import L4YAML.Proofs.GrammarEquivalence.GrammarScalarHeader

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
namespace L4YAML.Tests.Guards.GrammarRenewalScalarHeader

abbrev HeaderChar (c : Char) : Prop := c='|' ∨ c='>'
def NativeHeader (p : ScannerState) (c : Char) : Prop :=
  ∃ q a r, ScannerSurfCorr p q ∧ GLit c q a ∧ SCBBlockHeader a r

lemma nonhash {c : Char} (hc : HeaderChar c) : c≠'#' := by rcases hc with rfl|rfl <;> decide

lemma plain_not_header {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlain n ctx q r) (hh : q.chars.head?=some c) (hc : HeaderChar c) : False := by
  obtain ⟨d,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh; simp at hh; subst c
  exact hf.noScalar hc

lemma ordinary_not_header {q r : SurfPos} {c : Char} (h : Ordinary q r)
    (hh : q.chars.head?=some c) (hc : HeaderChar c) : False := by
  rcases ordinary_cases h with h|h
  · cases h with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; simp [HeaderChar] at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; simp [HeaderChar] at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; simp [HeaderChar] at hc
    | singleQuote h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; cases hh; simp [HeaderChar] at hc
    | doubleQuote h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; cases hh; simp [HeaderChar] at hc
  · rcases h.head_strict.1 with he|he <;> rw [he] at hh <;> cases hh <;> simp [HeaderChar] at hc

lemma key_productive_not_header {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : HeaderChar c) : False := by
  have hsrc := L4YAML.Tests.Guards.GrammarLicensedBodyCursor.KeyProductive.source (A:=A) hprod
  have hh := prepared_head path hp hb.aligned (skipSep_stop (productive_sepStop hsrc)) (nonhash hc)
  cases hprod with
  | ordinary ho _ => exact ordinary_not_header ho hh hc
  | plain hg _ => exact plain_not_header (n:=0) (ctx:=.blockKey) hg hh hc

lemma productive_native_header {i : String} {s p : ScannerState} {A B : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : Productive A B q r) (hc : HeaderChar c) :
    NativeHeader p c := by
  have hstop := skipSep_stop (productive_sepStop hprod)
  have hh := prepared_head path hp hb.aligned hstop (nonhash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (nonhash hc)
  cases hprod with
  | ordinary ho => exact (ordinary_not_header ho hh hc).elim
  | keyPlain hg _ => exact (plain_not_header (n:=0) (ctx:=.blockKey) hg hh hc).elim
  | nodePlain _ _ hg _ _ => exact (plain_not_header (ctx:=.flowOut) hg hh hc).elim
  | literal _ _ h _ =>
    cases h with | mk _ _ rest col h1 =>
      rename_i hh' hbody
      simp at hh; subst c
      exact ⟨_,_,_,hcorr,.mk _ _,‹SCBBlockHeader _ _›⟩
  | folded _ _ h _ =>
    cases h with | mk _ _ rest col h1 =>
      rename_i hh' hbody
      simp at hh; subst c
      exact ⟨_,_,_,hcorr,.mk _ _,‹SCBBlockHeader _ _›⟩
  | dash h _ | question h _ | explicitColon h _ | emptyColon h _ => cases h; simp at hh; subst c; simp [HeaderChar] at hc
  | implicitPair hk hcol hplan hl =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (nonhash hc)
      cases hl; simp at hhead; subst c; simp [HeaderChar] at hc
    · exact (key_productive_not_header path hp hba hkey hc).elim

lemma body_next_header {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : HeaderChar c) :
    AtBoundary i s (RootEnv b) e ∨ NativeHeader p c := by
  cases hcur with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_⟩
    · exact .inl hd
    · exact .inr (productive_native_header path hp hba (scheduled_productive hprod) hc)
  | flow ht _ _ => exact (collection_no_block_scalar path ht hp hc).elim
  | key hk hcolon hl hb hm hline hprog ht =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (productive_native_header path hp hbc (.explicitColon hl hcolon) hc)
    · exact (key_productive_not_header path hp hba hprod hc).elim
  | keyFlow _ _ _ ht _ _ _ _ _ => exact (collection_no_block_scalar path ht hp hc).elim

lemma boundary_header {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : HeaderChar c) : NativeHeader p c := by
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
    rcases body_next_header path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix⟩

lemma native_header_at_member {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : HeaderChar c) : NativeHeader p c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_header path hp ht he hb hc
  | body _ _ _ hcur ht he hsub =>
    rcases body_next_header path hcur hp hc with hd|hn
    · exact boundary_header path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub⟩ hc
    · exact hn

lemma native_header_consumes {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : HeaderChar c) :
    ∃ t, scanBlockScalarConsumeNewline
      (scanBlockScalarSkipComment (skipWhitespace (parseBlockHeaderLoop (adOf p).advance .clip none 2).2.2))=.ok t := by
  obtain ⟨q,a,r,hcorr,hl,hheader⟩ := native_header_at_member hm path hp hc
  exact native_header_ok (ad_corr hcorr) hl hc hheader

end L4YAML.Tests.Guards.GrammarRenewalScalarHeader
