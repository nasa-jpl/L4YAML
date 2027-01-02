module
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
namespace L4YAML.Tests.Guards.GrammarBareClosure
open BareDocumentAtStep

lemma in_flow_bare {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (h : s.inFlow=true) :
    Ok false (scanNextToken_checkBareDocument p) := by
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  simp [scanNextToken_checkBareDocument,hpf]
  exact ok_ok _

lemma bare_frame_from_source {s p : ScannerState} {q : SurfPos} {c : Char} {f : IndentEntry}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hm : f∈s.indents) (hcol : f.column=(q.col:Int)) : Ok false (scanNextToken_checkBareDocument p) := by
  have he : f.column=(p.col:Int) := by rw [hcol,←hc.col_eq]
  exact bare_of_frame (preprocess_keeps_frame hp hm (by omega)) he

lemma map_bare {i : String} {s p : ScannerState} {A : Warrant} {q b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length) (hstop : SepStop q)
    (hsrc : MapOrigin A q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    Ok false (scanNextToken_checkBareDocument p) := by
  cases hsrc with
  | first ha hcu => exact bare_owner_tail hp (custody_tail hb henv ha hcu)
  | later _ _ _ _ hi _ hprev =>
    exact bare_frame_from_source hp hc (previous_map_frame hm hdoc hb henv hend hstop hi hprev) rfl

lemma seq_bare {i : String} {s p : ScannerState} {A : Warrant} {q r b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length)
    (hcur : GLit '-' q r) (hsrc : SeqOrigin A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    Ok false (scanNextToken_checkBareDocument p) := by
  cases hsrc with
  | first ha hs ht _ _ => exact bare_owner_tail hp (owner_prep_tail hb henv ha hs ht)
  | later _ _ _ _ _ _ hi hprev =>
    obtain ⟨f,hf,hcol,_⟩ := previous_sibling_frame hm hdoc hb henv hend hi hcur hprev
    exact bare_frame_from_source hp hc hf hcol

lemma explicit_bare {i : String} {s p : ScannerState} {A : Warrant} {q r b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length)
    (hlink : ExplicitColonLink A q) (hl : GLit ':' q r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    Ok false (scanNextToken_checkBareDocument p) := by
  obtain ⟨key,a,e,ev,ha,hq,hblank,hbody,hi,hcol⟩ := hlink
  have hprev : PreviousMap A q.col e := ⟨_,a,ha,.question hcol hq hblank (by rwa [←hcol])⟩
  exact bare_frame_from_source hp hc (previous_map_frame hm hdoc hb henv hend
    (GrammarLicensedExecution.lit_sepStop hl (by decide)) (by rwa [←hcol]) hprev) rfl

lemma held_flag {s p : ScannerState} {key q : SurfPos} {c : Char}
    (h : HeldLine s key) (hl : LineSpan key q) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) : p.simpleKeyAllowed=false := by
  have hk : L4YAML.Proofs.StreamAccum.KeyAt p.input s.simpleKey key := by
    rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
    exact h.1.1.line
  have he := reservation_line_of_oneLine hk hc hl.suffix.length_le hl.keyLine
  exact L4YAML.Tests.Guards.StreamLanding.still_held hp (he.symm.trans h.2) h.1.2

lemma block_key_bare {i : String} {s p : ScannerState} {A : Warrant} {key q b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length) (hstop : SepStop q)
    (hmode : KeyMode s key q) (hmap : MapKeyReceipt i s A key) (hl : LineSpan key q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    Ok false (scanNextToken_checkBareDocument p) := by
  cases hmode with
  | fresh he _ =>
    subst q
    obtain ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,_⟩ := hmap
    exact map_bare hm hdoc hb henv hend hstop ho hp hc
  | held h =>
    simp [scanNextToken_checkBareDocument,held_flag h hl hp hc]
    exact ok_ok _

lemma source_bare {i : String} {s p : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hend : docEnd.chars.length≤q.chars.length) (hprod : SProductive i A B m n q r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    Ok false (scanNextToken_checkBareDocument p) := by
  have hstop := productive_sepStop hprod.source
  have hcorr := prepared_corr path hp hb.aligned (skipSep_stop hstop) (member_preprocess_nonhash hm path hp)
  cases hprod with
  | ordinary ho _ _ =>
    cases ho <;> exact bare_owner_tail hp (custody_tail hb henv (by assumption) (by assumption))
  | nodePlain ha hcu _ _ _ _ _ | literal ha hcu _ _ _ _ | folded ha hcu _ _ _ _ =>
    exact bare_owner_tail hp (custody_tail hb henv ha hcu)
  | dash _ _ hl _ hor _ => exact seq_bare hm hdoc hb henv hend hl hor hp hcorr
  | question _ _ _ _ hor _ | emptyColon _ _ _ _ hor _ | implicitPair _ _ _ _ _ _ hor _ =>
    exact map_bare hm hdoc hb henv hend hstop hor hp hcorr
  | explicitColon _ _ hl _ _ hlink _ => exact explicit_bare hm hdoc hb henv hend hlink hl hp hcorr

lemma body_bare {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b e) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hcur : RCursor i s b e) :
    AtBoundary i s (RootEnv b) e ∨ Ok false (scanNextToken_checkBareDocument p) := by
  cases hcur with
  | block hb hphase hlin hh hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,hw,htail⟩
    · exact .inl hd
    · exact .inr (source_bare hm hdoc path hba hw
        (Nat.le_trans (schedule_suffix htail).length_le hprod.suffix.length_le) hprod hp)
  | flow hcut _ _ _ _ _ => exact .inr (in_flow_bare hp (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))
  | key hk hcolon hl hb hmode hline hprog ht hh hkeysrc henv hor hfloor hhist hmap =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := GrammarLicensedExecution.lit_sepStop hl (by decide)
      have hcorr := prepared_corr path hp hbc.aligned (skipSep_stop hstop) (member_preprocess_nonhash hm path hp)
      have hmode' := mode_trivia hmode (boundary_same_skip hb hbc) (key_start_stop hk) (skipSep_stop hstop)
      exact .inr (block_key_bare hm hdoc hbc henv
        (Nat.le_trans (schedule_suffix ht).length_le (glit_suffix hl).length_le)
        hstop hmode' hmap hlin hp hcorr)
    · have hstop := productive_sepStop (KeyProductive.source (A:=fun _ => True) hprod)
      have hcorr := prepared_corr path hp hba.aligned (skipSep_stop hstop) (member_preprocess_nonhash hm path hp)
      have hmode' := mode_trivia hmode (boundary_same_skip hb hba) (key_start_stop hk) (skipSep_stop hstop)
      exact .inr (block_key_bare hm hdoc hba henv
        (Nat.le_trans (Nat.le_trans (schedule_suffix ht).length_le (glit_suffix hl).length_le)
          (Nat.le_trans (key_suffix hrest).length_le hprod.line.suffix.length_le))
        hstop hmode' hmap hlin hp hcorr)
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact .inr (in_flow_bare hp (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))

lemma structural_marker_not_none {p : ScannerState} {c : Char}
    (hz : p.col=0) (hm : atDocumentBoundary p=true) :
    scanNextToken_dispatchStructural p c≠.ok none := by
  unfold atDocumentBoundary at hm
  simp at hm
  rcases hm with h|h
  · intro hn
    unfold scanNextToken_dispatchStructural at hn
    simp [hz,h,bind,Except.bind,pure,Except.pure] at hn
    split at hn <;> try cases hn
    split at hn <;> cases hn
  · intro hn
    unfold scanNextToken_dispatchStructural at hn
    simp [hz,h,bind,Except.bind,pure,Except.pure] at hn
    split at hn <;> try cases hn
    split at hn <;> try cases hn
    split at hn <;> try cases hn
    split at hn <;> cases hn

lemma doc_boundary_bare {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hal : skipSep q=skipSep (surf i s)) (hf : DocFollow (skipSep q))
    (hstr : scanNextToken_dispatchStructural p c=.ok none) :
    Ok false (scanNextToken_checkBareDocument p) := by
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨w,hw,he⟩ := land_skip ha hp
  have hstop := prep_noncomment_stop hp hw (member_preprocess_nonhash hm path hp)
  have he' : skipSep q=w := by rw [hal,surf_of_corr (prefix_input path) ha,he,hstop]
  rw [he'] at hf
  have hh : w.chars.head?=some c := (peek_eq_head_of_corr hw).symm.trans (preprocess_peek_eq _ _ _ hp)
  have hne : w.chars≠[] := by intro he; rw [he] at hh; cases hh
  obtain ⟨hz,hmark⟩ := marker_from_follow hf hne
  exact (structural_marker_not_none (hw.col_eq.symm.trans hz)
    (L4YAML.Proofs.Acceptance.atDocumentBoundary_true_of_marker hw hmark hz) hstr).elim

lemma boundary_bare {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hstr : scanNextToken_dispatchStructural p c=.ok none) : Ok false (scanNextToken_checkBareDocument p) := by
  have hhash := member_preprocess_nonhash hm path hp
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs hhash
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing⟩
  | directive h hz _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head h
    subst d
    have hc := prepared_head path hp hb.aligned (by rfl) hhash
    have hcorr := prepared_corr path hp hb.aligned (by rfl) hhash
    simp at hc; subst c
    have hzero : p.col=0 := hcorr.col_eq.symm.trans hz
    unfold scanNextToken_dispatchStructural at hstr
    have hf := native_outside hb.depth hp
    simp [hzero,hf,bind,Except.bind,pure,Except.pure] at hstr
    split at hstr <;> try cases hstr
    split at hstr <;> split at hstr <;> cases hstr
  | start h hblank _ _ =>
    cases h
    have hc := prepared_head path hp hb.aligned (by rfl) hhash
    have hcorr := prepared_corr path hp hb.aligned (by rfl) hhash
    have hh := marker_start_test hcorr hblank
    exact (structural_marker_not_none hcorr.col_eq.symm (by simp [atDocumentBoundary,hh]) hstr).elim
  | finish h hblank _ _ =>
    cases h
    have hcorr := prepared_corr path hp hb.aligned (by rfl) hhash
    have hh := marker_finish_test hcorr hblank
    exact (structural_marker_not_none hcorr.col_eq.symm (by simp [atDocumentBoundary,hh]) hstr).elim
  | @body q r f ev hbody hcompleted hfollow ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev,hbody⟩⟩
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r :=
      .block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (behindMark_suffix i.toList))
        (WindowEnv.root (hb.suffix.trans (behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2)
    rcases body_bare hm hdoc path hp hcur with hd|hn
    · exact doc_boundary_bare hm path hp hd.aligned hfollow hstr
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing⟩

lemma member_bare {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstr : scanNextToken_dispatchStructural p c=.ok none) : Ok false (scanNextToken_checkBareDocument p) := by
  cases stream_cursor hm path with
  | boundary hb ht hn => exact boundary_bare hm path hp ht hn hb hstr
  | body hdoc _ _ hcur _ _ _ hfollow =>
    rcases body_bare hm hdoc path hp hcur with hd|h
    · exact doc_boundary_bare hm path hp hd.aligned hfollow hstr
    · exact h

end L4YAML.Tests.Guards.GrammarBareClosure
