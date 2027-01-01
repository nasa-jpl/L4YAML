module
public import L4YAML.Proofs.GrammarEquivalence.GrammarMapSibling
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyStreamRun

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackMono L4YAML.Proofs.IndentStackBase
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarPropertyStreamRun
open L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarHashReady L4YAML.Tests.Guards.GrammarUnwindTrailing
open L4YAML.Tests.Guards.GrammarMapSibling L4YAML.Tests.Guards.GrammarSequenceSibling
open L4YAML.Tests.Guards.GrammarCollectionLanding L4YAML.Tests.Guards.GrammarMapFrameGuard
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase phase_ready)
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarDispatchChoice L4YAML.Tests.Guards.GrammarIndicatorTab
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarDocumentEndCut L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.GrammarTrailingClosure
open TrailingAtStep

lemma flow_preprocess {s : ScannerState} (hf : s.inFlow=true) :
    Ok false (scanNextToken_preprocess s) := by
  constructor
  intro e he
  unfold scanNextToken_preprocess at he
  simp only [bind,Except.bind,pure,Except.pure] at he
  split at he
  · rename_i err hskip
    have h := skipToContent_ok (tc:=false) s
    have he' : err=e := by simpa using he
    exact he' ▸ h.ok err hskip
  · rename_i t hskip
    have hft : t.inFlow=true := by
      unfold ScannerState.inFlow at *
      rwa [skipToContent_preserves_flowLevel _ _ hskip]
    simp [hft] at he
    split at he <;> try cases he
    split at he <;> cases he

lemma boundary_preprocess {i : String} {s : ScannerState} {q : SurfPos}
    (path : ScanPrefix i s) (hal : skipSep q=skipSep (surf i s)) (hh : HashReady s)
    (hland : NativeFloor s=0 ∨ DocFollow (skipSep q)) :
    Ok false (scanNextToken_preprocess s) := by
  apply prep_safe_of_frame (bundle_of_prefix path).mono (bundle_of_prefix path).base
  intro t hskip hmore
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  have hc := raw_landing hsp hh hskip hmore
  rw [←surf_of_corr (prefix_input path) hsp,←hal] at hc
  rcases hland with hf|hfollow
  · left
    have hi := skipToContent_preserves_indents s t hskip
    have he : t.currentIndent=s.currentIndent := by simp [ScannerState.currentIndent,hi]
    rw [he]
    unfold NativeFloor at hf
    omega
  · have hne : (skipSep q).chars≠[] := by
      intro hnil
      obtain ⟨d,rest,hchars,_⟩ := peek_corr t (skipSep q) hc (by simpa [ScannerState.hasMore] using hmore)
      rw [hnil] at hchars; cases hchars
    obtain ⟨hcol,hmark⟩ := marker_from_follow hfollow hne
    exact .inr (.inr (L4YAML.Proofs.Acceptance.atDocumentBoundary_true_of_marker hc hmark hcol))

lemma productive_preprocess {i : String} {s : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (hh : HashReady s)
    (hend : docEnd.chars.length≤q.chars.length) (h : SProductive i A B m n q r) :
    Ok false (scanNextToken_preprocess s) := by
  have hstop := productive_sepStop h.source
  cases h with
  | ordinary ho _ _ =>
    cases ho <;> exact custody_preprocess_safe path hb hh (by assumption) (by assumption) hstop
  | nodePlain ha hcu _ _ _ _ _ | literal ha hcu _ _ _ _ | folded ha hcu _ _ _ _ =>
    exact custody_preprocess_safe path hb hh ha hcu hstop
  | dash _ _ hl _ hor _ => exact sequence_preprocess hm hdoc path hb henv hh hend hl hor
  | question _ _ _ _ hor _ | emptyColon _ _ _ _ hor _ | implicitPair _ _ _ _ _ _ hor _ =>
    exact source_map_preprocess hm hdoc path hb henv hh hend hstop hor
  | explicitColon _ _ hl _ _ hlink _ => exact explicit_map_preprocess hm hdoc path hb henv hh hend hlink hl

lemma body_preprocess {i : String} {s : ScannerState} {b e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b e) (path : ScanPrefix i s)
    (hcur : RCursor i s b e) :
    AtBoundary i s (RootEnv b) e ∨ Ok false (scanNextToken_preprocess s) := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,hw,htail⟩
    · exact .inl hd
    · exact .inr (productive_preprocess hm hdoc path hba hw hhash
        (Nat.le_trans (schedule_suffix htail).length_le hprod.suffix.length_le) hprod)
  | flow hcut _ _ _ _ _ =>
    exact .inr (flow_preprocess (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))
  | key hk hc hl hb hmode hline hprog ht hh hkeysrc henv hor hfloor hhist hmap =>
    have htail := (schedule_suffix ht).length_le
    have hcolon := (glit_suffix hl).length_le
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · exact .inr (implicit_key_preprocess hm hdoc path hbc henv hh (Nat.le_trans htail hcolon)
        (nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))) (GrammarLicensedExecution.lit_sepStop hl (by decide)) hmap hlin)
    · exact .inr (implicit_key_preprocess hm hdoc path hba henv hh
        (Nat.le_trans (Nat.le_trans htail hcolon) (Nat.le_trans (key_suffix hrest).length_le hprod.line.suffix.length_le))
        (nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))) (productive_sepStop (KeyProductive.source (A:=fun _ => True) hprod)) hmap hlin)
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact .inr (flow_preprocess (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))

lemma member_preprocess {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : Ok false (scanNextToken_preprocess s) := by
  cases stream_cursor hm path with
  | boundary hb _ _ => exact boundary_preprocess path hb.aligned hb.hash hb.landing
  | body hdoc _ _ hcur _ _ _ hfollow =>
    rcases body_preprocess hm hdoc path hcur with hd|h
    · exact boundary_preprocess path hd.aligned (cursor_hash path hcur hd.depth) (.inr hfollow)
    · exact h

def BlockKeyChar (c : Char) : Prop := c='?' ∨ c=':'
lemma block_not_hash {c : Char} (h : BlockKeyChar c) : c≠'#' := by rcases h with rfl|rfl <;> decide

lemma flow_block_safe {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hf : s.inFlow=true) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  have hpf : (adOf p).inFlow=true := by
    unfold ScannerState.inFlow at hf ⊢
    rw [adOf_flowLevel,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
    exact hf
  apply block_dispatch_safe
  · intro _ hn; rw [hpf] at hn; cases hn
  · intro _ hn; rw [hpf] at hn; cases hn

lemma plain_key_char_safe {p : ScannerState} {q r : SurfPos} {c : Char} {n : Nat} {ctx : YamlContext}
    (hc : ScannerSurfCorr (adOf p) q) (hf : (adOf p).inFlow=false) (hhead : q.chars.head?=some c)
    (hctx : GrammarBlockPlainSource.BlockCtx ctx) (hg : SNsPlain n ctx q r) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  obtain ⟨a,hp1,_⟩ := plain_steps hg
  have hcan := plain_first_can hc hf hhead (block_first_ok hctx hp1)
  rw [plain_dispatch_none _ _ hf hcan]
  exact ok_ok _

lemma key_fragment_safe {i : String} {s p : ScannerState} {A : Warrant}
    {key q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive key q r)
    (hc : BlockKeyChar c) : Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  have hstop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hh := prepared_head path hp hb.aligned hstop (block_not_hash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (block_not_hash hc)
  have hpf := ad_noflow (native_outside hb.depth hp)
  cases hprod with
  | plain hg _ => exact plain_key_char_safe (n:=0) (ctx:=.blockKey) (ad_corr hcorr) hpf hh rfl hg
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; cases hc <;> contradiction
    | anchor h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; cases hc <;> contradiction
    | alias h _ _ _ _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; cases hc <;> contradiction
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; cases hc <;> contradiction
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; cases hc <;> contradiction
    | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; cases hc <;> contradiction
    | double h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; cases hc <;> contradiction

lemma source_block_safe {i : String} {s p : ScannerState}
    {A B : Warrant} {m n : Option SurfPos} {q r b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (hphase : NativePhase i s m)
    (hend : docEnd.chars.length≤q.chars.length)
    (hprod : SProductive i A B m n q r) (hc : BlockKeyChar c) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  have hstop := productive_sepStop hprod.source
  have hh := prepared_head path hp hb.aligned (skipSep_stop hstop) (block_not_hash hc)
  have hcorr := prepared_corr path hp hb.aligned (skipSep_stop hstop) (block_not_hash hc)
  have hpf := ad_noflow (native_outside hb.depth hp)
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; cases hc <;> contradiction
    | anchor _ _ h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; cases hc <;> contradiction
    | alias _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; cases hc <;> contradiction
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; cases hc <;> contradiction
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; cases hc <;> contradiction
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; cases hc <;> contradiction
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; cases hc <;> contradiction
  | nodePlain _ _ h _ _ _ _ => exact plain_key_char_safe (ctx:=.flowOut) (ad_corr hcorr) hpf hh rfl h
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; cases hc <;> contradiction
  | dash _ _ h _ _ _ => cases h; simp at hh; subst c; cases hc <;> contradiction
  | question _ _ hl _ hmap _ =>
    have he : q.chars.head?=some '?' := by cases hl; rfl
    rw [he] at hh; cases hh
    have hland := source_map_landing hm hdoc hb henv hend hstop hmap hp hcorr
    have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp (bundle_of_prefix path).mono
    have hadmono : Mono (adOf p) := by unfold adOf; split <;> exact hm
    apply block_dispatch_safe
    · intro _ _; exact at_sequence_indent_false hadmono hland
    · intro he; cases he
  | explicitColon _ hr hl _ _ hlink _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact direct_colon_safe path hb hphase hr hl hp hcorr (explicit_map_landing hm hdoc hb henv hend hlink hl hp hcorr)
  | emptyColon _ hr hl _ hmap _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact direct_colon_safe path hb hphase hr hl hp hcorr (source_map_landing hm hdoc hb henv hend hstop hmap hp hcorr)
  | implicitPair _ _ hk hcol _ hl _ _ =>
    rcases key_next (original_key_program hk hcol) hb (.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have he := boundary_same_skip hb hbc
      rw [key_start_stop hk,skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))] at he
      have hlt := (implicit_key_requirements hk).2.2
      rw [he] at hlt
      omega
    · exact key_fragment_safe path hp hba hkey hc

lemma body_block_safe {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b e) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hcur : RCursor i s b e) (hc : BlockKeyChar c) :
    AtBoundary i s (RootEnv b) e ∨ Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,hpa,hprod,_,hw,htail⟩
    · exact .inl hd
    · exact .inr (source_block_safe hm hdoc path hp hba hw hpa
        (Nat.le_trans (schedule_suffix htail).length_le hprod.suffix.length_le) hprod hc)
  | flow hcut _ _ _ _ _ =>
    exact .inr (flow_block_safe hp (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))
  | key hk hcolon hl hb hmode hline hprog ht hh hkeysrc henv hor hfloor hhist hmap =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop (block_not_hash hc)
      have hcorr := prepared_corr path hp hbc.aligned hstop (block_not_hash hc)
      have he : c=':' := by cases hl; simpa using hh.symm
      subst c
      have hmode' := mode_trivia hmode (boundary_same_skip hb hbc) (key_start_stop hk) hstop
      exact .inr (implicit_colon_safe hm hdoc path hbc henv
        (Nat.le_trans (schedule_suffix ht).length_le (glit_suffix hl).length_le)
        (nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))) hmap hlin hmode' hp hcorr)
    · exact .inr (key_fragment_safe path hp hba hprod hc)
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact .inr (flow_block_safe hp (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))

lemma doc_follow_block_impossible {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hal : skipSep q=skipSep (surf i s)) (hf : DocFollow (skipSep q))
    (hc : BlockKeyChar c) : False := by
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨w,hw,he⟩ := land_skip ha hp
  have hstop := prep_noncomment_stop hp hw (block_not_hash hc)
  have he' : skipSep q=w := by rw [hal,surf_of_corr (prefix_input path) ha,he,hstop]
  rw [he'] at hf
  have hh : w.chars.head?=some c := (peek_eq_head_of_corr hw).symm.trans (preprocess_peek_eq _ _ _ hp)
  rcases hf with h|⟨hcol,hmarker⟩
  · rw [h] at hh; cases hh
  · obtain ⟨cs,col⟩ := w
    simp at hcol; subst col
    cases hmarker <;> simp at hh <;> subst c <;> cases hc <;> contradiction

lemma boundary_block_safe {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : BlockKeyChar c) : Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (block_not_hash hc)
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing⟩
  | directive h _ _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head h
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (block_not_hash hc)
    simp at hh; subst c; cases hc <;> contradiction
  | start h _ _ _ =>
    cases h
    have hh := prepared_head path hp hb.aligned (by rfl) (block_not_hash hc)
    simp at hh; subst c; cases hc <;> contradiction
  | finish h _ _ _ =>
    cases h
    have hh := prepared_head path hp hb.aligned (by rfl) (block_not_hash hc)
    simp at hh; subst c; cases hc <;> contradiction
  | @body q r f ev hbody hcompleted hfollow ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev,hbody⟩⟩
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r :=
      .block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (behindMark_suffix i.toList))
        (WindowEnv.root (hb.suffix.trans (behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2)
    rcases body_block_safe hm hdoc path hp hcur hc with hd|hn
    · exact (doc_follow_block_impossible path hp hd.aligned hfollow hc).elim
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing⟩

lemma member_block_safe {i : String} {s : ScannerState} (p : ScannerState) (c : Char)
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : BlockKeyChar c) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  cases stream_cursor hm path with
  | boundary hb ht hn => exact boundary_block_safe hm path hp ht hn hb hc
  | body hdoc _ _ hcur _ _ _ hfollow =>
    rcases body_block_safe hm hdoc path hp hcur hc with hd|h
    · exact (doc_follow_block_impossible path hp hd.aligned hfollow hc).elim
    · exact h

lemma leaf30_universal : ScansAt 30 := leaf30_reduces member_preprocess member_block_safe
end L4YAML.Tests.Guards.GrammarTrailingClosure
