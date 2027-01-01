module
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalStreamPlan
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutStreamRun

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarJournalStreamPlan L4YAML.Tests.Guards.GrammarJournalBodyRun
open L4YAML.Tests.Guards.GrammarJournalSchedule L4YAML.Tests.Guards.GrammarJournalScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative (WindowEnv)
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarJournalNativeFlow
open L4YAML.Tests.Guards.GrammarLayoutStreamRun (RStreamBoundary atLine_anchor bare_end_anchor doc_window_end_anchor start_marker_anchor finish_marker_anchor start_ready finish_root)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarHashReady L4YAML.Tests.Guards.GrammarHashReceipts
open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarJournalStreamRun

/-- The whole original source trace stays aligned with its native cursor.
The virtual reset before a directive run is retained until the physical
document-start marker; no anchor may be introduced in that interval. -/
inductive RStreamCursor (i : String) (s : ScannerState) (env : Env) : List Event → Prop where
  | boundary {ready pending q f ev} : RStreamBoundary i s ready q → RStreamPlan ready pending q f ev →
      f.chars=[] → (pending=true → env.anchors=[]) → RStreamCursor i s env ev
  | body {b e f ev1 ev2} : DocumentWindow i b e → InBody i s b →
      (s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length) →
      RCursor i s b e 0 (RootEnv b) ev1 → RStreamPlan false false e f ev2 → f.chars=[] →
      e.chars <:+ (behindMark i.toList).chars → RStreamCursor i s env (ev1++ev2)

def Certified (i : String) (s : ScannerState) : Prop :=
  ∃ env ev, RStreamCursor i s env ev ∧ WellFormedFrom env ev ∧ AnchorsCovered env s

lemma covered_empty {env : Env} {s : ScannerState} (he : env.anchors=[]) :
    AnchorsCovered env s := by
  intro a ha
  rw [he] at ha
  exact (List.not_mem_nil ha).elim

lemma directive_fold_anchors {env : Env} {q r : SurfPos} {ev : List Event}
    (h : TLDirective q r ev) : (ev.foldl advanceEnv env).anchors=env.anchors := by
  rw [h.2]
  cases L4YAML.Proofs.Serialization.EventsOf.declaredHandle (span q r) <;> rfl

/-- Consume a source boundary or enter the real source body using only
    successful native transitions. A zero-width source operation consumes
    no native token, and the induction continues on the source tail. -/
lemma step_boundary {i : String} {s t : ScannerState} {ready pending : Bool} {q f : SurfPos} {env : Env} {ev : List Event}
    (hm : Member i) (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hp : RStreamPlan ready pending q f ev) (hend : f.chars=[])
    (hb : RStreamBoundary i s ready q) (hwf : WellFormedFrom env ev)
    (ha : AnchorsCovered env s) (hpend : pending=true → env.anchors=[]) : Certified i t := by
  induction hp generalizing env with
  | @nil ready q =>
    have he : (skipSep (surf i s)).chars=[] := by
      rw [←hb.aligned]
      simp [skipSep, hend, skip]
    exact (exhausted_no_success path he hs).elim
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩ hwf ha hpend
  | begin ht ih =>
    exact ih (env:=env.reset) hend hb hwf (covered_reset env s) (by simp [Env.reset])
  | directive hm _ ht _ =>
    obtain ⟨hz,he⟩ := directive_receipt path hb.depth hs hb.aligned hm.1
    have hzero : (List.foldl advanceEnv env _).anchors=[] := (directive_fold_anchors hm).trans (hpend rfl)
    refine ⟨_,_,.boundary ⟨hz,he.symm,by simp,
      (slDirective_suffix hm.1).trans hb.suffix,hash_directive path hb.depth hs hb.aligned hm.1,atLine_anchor (directive_end hm.1)⟩ ht hend (fun _ => hzero),wf_tail hwf,covered_empty hzero⟩
  | start hm hblank ht _ =>
    obtain ⟨hz,he⟩ := start_receipt path hb.depth hs hb.aligned hm hblank
    have hw := document_root_grant path hb.depth hs hb.aligned hm hblank rfl
    have hfloor := (warrant_floor_at_custody hw (custody_start (.root _)) he.symm).1
    exact ⟨env.reset,_,.boundary ⟨hz,he.symm,fun _ => ⟨hfloor,start_ready path hb.depth hs hb.aligned hm hblank⟩,(scDirectivesEnd_suffix hm).trans hb.suffix,hash_start path hb.depth hs hb.aligned hm hblank,start_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList))⟩ ht hend (by simp),hwf,covered_reset env t⟩
  | startSilent hm hblank ht _ =>
    obtain ⟨hz,he⟩ := start_receipt path hb.depth hs hb.aligned hm hblank
    have hw := document_root_grant path hb.depth hs hb.aligned hm hblank rfl
    have hfloor := (warrant_floor_at_custody hw (custody_start (.root _)) he.symm).1
    exact ⟨env,_,.boundary ⟨hz,he.symm,fun _ => ⟨hfloor,start_ready path hb.depth hs hb.aligned hm hblank⟩,(scDirectivesEnd_suffix hm).trans hb.suffix,hash_start path hb.depth hs hb.aligned hm hblank,start_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList))⟩ ht hend (by simp),hwf,covered_empty (hpend rfl)⟩
  | finish hm hblank ht _ =>
    obtain ⟨hz,he⟩ := finish_receipt path hb.depth hs hb.aligned hm hblank
    exact ⟨env.reset,_,.boundary ⟨hz,he.symm,fun _ => finish_root path hb.depth hs hb.aligned hm hblank,
      (scDocumentEnd_suffix hm).trans hb.suffix,hash_finish path hb.depth hs hb.aligned hm hblank,finish_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList))⟩ ht hend (by simp),hwf,covered_reset env t⟩
  | @body q r f ev1 ev2 hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev1,hbody⟩⟩
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hpos := initial_body hb.aligned
    have hzero : s.inFlow=true → (skipSep (surf i s)).chars.length < q.chars.length := by
      simp [ScannerState.inFlow,hb.depth]
    have hsub := (schedule_suffix hlin).trans hb.suffix
    rcases step_scheduled_body_at hm path hdoc (Nat.le_refl _) hpos hzero (RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)) hs with ⟨hd,hev⟩|⟨now,later,hev,hcur,hdelta⟩
    · rw [hev] at hwf
      exact ih hend ⟨hd.depth,hd.aligned,by simp,hsub,hb.hash,bare_end_anchor hbody⟩ hwf ha (by simp)
    · rw [hev,List.append_assoc] at hwf
      exact ⟨_,_,.body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hcur ht hend hsub,wf_tail hwf,hdelta env ha⟩
  | forget _ ih =>
    exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩ hwf ha hpend

lemma stream_step {i : String} {s t : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (h : Certified i s)
    (hs : scanNextToken s=.ok (some t)) : Certified i t := by
  obtain ⟨env,ev,hc,hwf,ha⟩ := h
  cases hc with
  | boundary hb hp he hpend => exact step_boundary hm path hs hp he hb hwf ha hpend
  | body hdoc hpos hinside hcur ht he hsub =>
    rcases step_scheduled_body_at hm path hdoc (Nat.le_refl _) hpos hinside hcur hs with ⟨hd,hev⟩|⟨now,later,hev,hnext,hdelta⟩
    · rw [hev] at hwf
      exact step_boundary hm path hs ht he ⟨hd.depth,hd.aligned,by simp,hsub,GrammarLayoutBodyRun.cursor_hash path (cursor_erase hcur) hd.depth,doc_window_end_anchor hdoc⟩ hwf ha (by simp)
    · rw [hev,List.append_assoc] at hwf
      exact ⟨_,_,.body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hnext ht he hsub,wf_tail hwf,hdelta env ha⟩

lemma stream_seed {i : String} (hm : Member i) : Certified i (scanSeed i) := by
  obtain ⟨ev,hev⟩ := hm.1
  obtain ⟨col,hp⟩ := original_scheduled_stream hev
  have he : skipSep (behindMark i.toList)=skipSep (surf i (scanSeed i)) := by
    rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  have hw := seed_root_grant he
  have hf := (warrant_floor_at_custody hw (custody_start (.root _)) he).1
  have ha : (scanSeed i).simpleKeyAllowed=true := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM,ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  exact ⟨{},ev,.boundary ⟨(scanSeed_depth0 i).1,he,fun _ => ⟨hf,ha⟩,List.suffix_refl _,hash_seed i,.inl (by unfold behindMark; split <;> rfl)⟩ hp rfl (by simp),hm.2 ev hev,covered_seed _⟩

lemma stream_cursor {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : Certified i s := by
  induction path with
  | seed => exact stream_seed hm
  | step hpath hs ih => exact stream_step hm hpath ih hs

end L4YAML.Tests.Guards.GrammarJournalStreamRun
