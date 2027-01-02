module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertyHistory
public import L4YAML.Proofs.GrammarEquivalence.QuotedFloorWalk
public import L4YAML.Proofs.GrammarEquivalence.QuotedTabWalk
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyStreamRun
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalScalarAccept

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan
open L4YAML.Tests.Guards.GrammarPropertyStreamRun L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor (RootEnv)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarQuoteAcceptance
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarPropertyFollower L4YAML.Tests.Guards.GrammarFlowPropertyGuard
open L4YAML.Tests.Guards.GrammarBlockPropertyHistory L4YAML.Tests.Guards.GrammarKeyStampReplay
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor (key_start_stop)
namespace L4YAML.Tests.Guards.GrammarPropertyGuardAll

def Safe (p : ScannerState) (c : Char) : Prop :=
  (c='&' → propertyRunHasAnchor p=false ∧ propertyRunFull p=false) ∧
  (c='!' → propertyRunHasTag p=false ∧ propertyRunFull p=false) ∧
  (c='*' → lastTokenIsNodeProperty p=false)

lemma not_hash {c : Char} (h : PropertyChar c) : c≠'#' := by rcases h with rfl|rfl|rfl <;> decide
lemma plain_not_property {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlain n ctx q r) (hh : q.chars.head?=some c) (hc : PropertyChar c) : False := by
  obtain ⟨d,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh; simp at hh; subst d
  exact hc.elim hf.noAnchor (fun h => h.elim hf.noTag hf.noAlias)

lemma clear_safe {p : ScannerState} {c : Char} (hf : p.inFlow=false) (h : LineClear p) : Safe p c := by
  have hc := clear_from_line hf h
  exact ⟨fun _ => ⟨hc.1,hc.2.2.1⟩,fun _ => ⟨hc.2.1,hc.2.2.1⟩,fun _ => hc.2.2.2⟩

lemma key_safe {i : String} {s p : ScannerState} {A : Warrant} {key q r colon : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive key q r) (hkey : TImplicitKey key colon ev)
    (hor : EntryOriginIn i A key) (hhist : KeyHistory i s A key) (hc : PropertyChar c) : Safe p c := by
  have hsrc := KeyProductive.source (A:=A) hprod
  have hstop := skipSep_stop (productive_sepStop hsrc)
  have hh := prepared_head path hp hb.aligned hstop (not_hash hc)
  have hcorr := ad_corr (prepared_corr path hp hb.aligned hstop (not_hash hc))
  have hpf := native_outside hb.depth hp
  cases hprod with
  | plain hg _ => exact (plain_not_property (n:=0) (ctx:=.blockKey) hg hh hc).elim
  | ordinary ho _ _ =>
    cases ho with
    | tag h ht hEnd hlead =>
      have he : q.chars.head?=some '!' := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      rw [he] at hh; cases hh
      cases hlead with
      | first hfirst => exact clear_safe hpf (key_first_clear path hp hb hkey hor hhist hfirst)
      | afterAnchor hg he => exact ⟨by simp,fun _ => key_second_anchor path hp hb hkey hor hhist hg he,by simp⟩
    | anchor h hEnd hlead =>
      have he : q.chars.head?=some '&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      rw [he] at hh; cases hh
      cases hlead with
      | first hfirst => exact clear_safe hpf (key_first_clear path hp hb hkey hor hhist hfirst)
      | afterTag hg ht he => exact ⟨fun _ => key_second_tag path hp hb hkey hor hhist hg ht he,by simp,by simp⟩
    | alias h _ hEnd hfirst _ =>
      have he : q.chars.head?=some '*' := by obtain ⟨_,_,rfl⟩ := alias_head h; rfl
      rw [he] at hh; cases hh; exact clear_safe hpf (key_first_clear path hp hb hkey hor hhist hfirst)
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; simp at hh; subst c; simp [PropertyChar] at hc
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; simp at hh; subst c; simp [PropertyChar] at hc
    | single h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; simp at hh; subst c; simp [PropertyChar] at hc
    | double h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; simp at hh; subst c; simp [PropertyChar] at hc

lemma productive_safe {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {b q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r) (henv : WindowEnv i b A) (hc : PropertyChar c) : Safe p c := by
  have hstop := skipSep_stop (productive_sepStop hprod.source)
  have hh := prepared_head path hp hb.aligned hstop (not_hash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (not_hash hc)
  have hpf := native_outside hb.depth hp
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag ha _ h ht hEnd hlead =>
      have he : q.chars.head?=some '!' := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      rw [he] at hh; cases hh
      cases hlead with
      | first hfirst => exact clear_safe hpf (armed_prepared_clear path hp (owner_start_armed hb ha henv hfirst))
      | afterAnchor hfirst hg he _ => exact ⟨by simp,fun _ => owner_second_anchor path hp hb ha henv hfirst hg he,by simp⟩
    | anchor ha _ h hEnd hlead =>
      have he : q.chars.head?=some '&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      rw [he] at hh; cases hh
      cases hlead with
      | first hfirst => exact clear_safe hpf (armed_prepared_clear path hp (owner_start_armed hb ha henv hfirst))
      | afterTag hfirst hg ht he _ => exact ⟨fun _ => owner_second_tag path hp hb ha henv hfirst hg ht he,by simp,by simp⟩
    | alias ha _ h _ hEnd hfirst =>
      have he : q.chars.head?=some '*' := by obtain ⟨_,_,rfl⟩ := alias_head h; rfl
      rw [he] at hh; cases hh; exact clear_safe hpf (armed_prepared_clear path hp (owner_start_armed hb ha henv hfirst))
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; simp at hh; subst c; simp [PropertyChar] at hc
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; simp at hh; subst c; simp [PropertyChar] at hc
    | single _ _ h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; simp at hh; subst c; simp [PropertyChar] at hc
    | double _ _ h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; simp at hh; subst c; simp [PropertyChar] at hc
  | nodePlain _ _ h _ _ _ _ => exact (plain_not_property (ctx:=.flowOut) h hh hc).elim
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; simp [PropertyChar] at hc
  | dash _ _ h _ _ _ | question _ _ h _ _ _ | explicitColon _ _ h _ _ _ _ | emptyColon _ _ h _ _ _ => cases h; simp at hh; subst c; simp [PropertyChar] at hc
  | implicitPair hor _ hk hcol hplan hl _ _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (not_hash hc)
      cases hl; simp at hhead; subst c; simp [PropertyChar] at hc
    · exact key_safe path hp hba hkey hk hor ⟨s,p,c,path,hp,hcorr,hb,rfl⟩ hc



lemma body_next_safe {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e) (hfl : s.inFlow=false)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyChar c) :
    AtBoundary i s (RootEnv b) e ∨ Safe p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,henv',_⟩
    · exact .inl hd
    · exact .inr (productive_safe path hp hba hprod henv' hc)
  | flow ht _ hl _ _ _ =>
    have hdep := collection_depth path ht; simp [ScannerState.inFlow] at hfl; omega
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv hor hfloor hhist =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop (not_hash hc)
      cases hl; simp at hh; subst c; simp [PropertyChar] at hc
    · exact .inr (key_safe path hp hba hprod hk hor hhist hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    have hdep := collection_depth path ht; simp [ScannerState.inFlow] at hfl; omega

lemma boundary_safe {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : PropertyChar c) : Safe p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (not_hash hc)
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing⟩
  | directive hm _ _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; subst c; simp [PropertyChar] at hc
  | start hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; subst c; simp [PropertyChar] at hc
  | finish hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; subst c; simp [PropertyChar] at hc
  | @body q r f ev hbody hcompleted hfollow ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2)
    rcases body_next_safe path hcur (by simp [ScannerState.inFlow,hb.depth]) hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody,.inr hfollow⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing⟩

lemma block_back_ready {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : PropertyChar c) (hnf : s.inFlow=false) : Safe p c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_safe path hp ht he hb hc
  | body hdoc _ _ hcur ht he hsub hfollow =>
    rcases body_next_safe path hcur hnf hp hc with hd|hn
    · exact boundary_safe path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc,.inr hfollow⟩ hc
    · exact hn

lemma member_property_ready {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : Ready (adOf p) c := by
  by_cases hc : PropertyChar c
  · by_cases hf : s.inFlow=true
    · rw [adOf_flow_prep path hf hp]; exact member_flow_property_ready hm path hf hp
    · have hnf : s.inFlow=false := by cases h : s.inFlow <;> simp_all
      have hb := block_back_ready hm path hp hc hnf
      have hb' : Safe (adOf p) c := by unfold adOf; split <;> exact hb
      have hfront := GrammarBlockPropertyGuard.member_property_follower_ready hm path hp hc
      exact ⟨fun h => ⟨(hb'.1 h).1,(hb'.1 h).2,hfront.1 h⟩,
        fun h => ⟨(hb'.2.1 h).1,(hb'.2.1 h).2,hfront.2.1 h⟩,
        fun h => ⟨hb'.2.2 h,hfront.2.2 h⟩⟩
  · exact triv_ready hc

end L4YAML.Tests.Guards.GrammarPropertyGuardAll
