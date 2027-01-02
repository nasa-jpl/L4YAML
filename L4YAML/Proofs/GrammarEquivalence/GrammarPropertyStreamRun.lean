module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertyStreamPlan
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyBodyRun

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan L4YAML.Tests.Guards.GrammarPropertyBodyRun
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarHashReady L4YAML.Tests.Guards.GrammarHashReceipts
open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarPropertyStreamRun

structure RStreamBoundary (i : String) (s : ScannerState) (ready : Bool) (q : SurfPos) : Prop where
  depth : s.flowLevel=0
  aligned : skipSep q=skipSep (surf i s)
  root : ready=true → NativeFloor s=0 ∧ s.simpleKeyAllowed=true ∧ RootTail s
  suffix : q.chars <:+ (behindMark i.toList).chars
  hash : HashReady s
  anchor : SourceAnchor i q
  landing : NativeFloor s=0 ∨ DocFollow (skipSep q)

lemma atLine_anchor {i : String} {q : SurfPos} (h : AtLine q) : SourceAnchor i q :=
  h.imp id (fun e => .inl e)

lemma bare_end_anchor {i : String} {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) : SourceAnchor i r := by
  cases h
  exact atLine_anchor (end_node (by assumption))

lemma doc_window_end_anchor {i : String} {b e : SurfPos}
    (h : DocumentWindow i b e) : SourceAnchor i e := by
  obtain ⟨ev,hdoc⟩ := h.body
  exact bare_end_anchor hdoc

lemma start_marker_anchor {i : String} {q r : SurfPos}
    (h : SCDirectivesEnd q r) (hs : q.chars<:+i.toList) : SourceAnchor i r := by
  cases h
  obtain ⟨pre,hpre⟩ := hs
  right; right
  exact ⟨pre++['-','-'],'-',by simpa [List.append_assoc] using hpre.symm,by decide⟩

lemma finish_marker_anchor {i : String} {q r : SurfPos}
    (h : SCDocumentEnd q r) (hs : q.chars<:+i.toList) : SourceAnchor i r := by
  cases h
  obtain ⟨pre,hpre⟩ := hs
  right; right
  exact ⟨pre++['.','.'],'.',by simpa [List.append_assoc] using hpre.symm,by decide⟩

inductive RStreamCursor (i : String) (s : ScannerState) : Prop where
  | boundary {ready q f} : RStreamBoundary i s ready q → RStreamPlan ready q f → f.chars=[] →
      RStreamCursor i s
  | body {b e f} : DocumentWindow i b e → InBody i s b →
      (s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length) →
      RCursor i s b e → RStreamPlan false e f → f.chars=[] →
      e.chars <:+ (behindMark i.toList).chars → DocFollow (skipSep e) → RStreamCursor i s

lemma start_ready {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SCDirectivesEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : t.simpleKeyAllowed=true := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_start_test hcorr hb
    have hstr : scanNextToken_dispatchStructural p '-'=.ok (some (scanDocumentStart p)) := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,pure,Except.pure]
    have hr := actual_structural hp hs (by rw [hstr]; simp)
    rw [hstr] at hr
    cases hr
    exact L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed _

lemma finish_root {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SCDocumentEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : NativeFloor t=0 ∧ t.simpleKeyAllowed=true := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_finish_test hcorr hb
    have hnot : atDocumentStart p=false := by simp [atDocumentStart,peekAt_of_corr hcorr]
    have hstr : scanNextToken_dispatchStructural p '.'≠.ok none := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure]
      split <;> simp
    have hr := actual_structural hp hs hstr
    have hd : scanDocumentEnd p=.ok t := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure] at hr
      split at hr <;> simp_all
    have hn := L4YAML.Proofs.ColFloor.scanDocumentEnd_currentIndent_neg hd
      (L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base)
    constructor
    · unfold NativeFloor
      omega
    · exact L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hd

lemma root_tail_start {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SCDirectivesEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : RootTail t := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,hz]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_start_test hcorr hb
    have hstr : scanNextToken_dispatchStructural p '-'=.ok (some (scanDocumentStart p)) := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,pure,Except.pure,bind,Except.bind]
    have hr := actual_structural hp hs (by rw [hstr]; simp)
    rw [hstr] at hr; cases hr
    obtain ⟨ends,ds,ht,_,hds⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
    have he : (scanDocumentStart p).tokens=(p.tokens.toList++ends).toArray.push ds := by
      apply Array.toList_inj.mp
      simpa [Array.toList_push,List.append_assoc] using ht
    exact ⟨ds,by rw [he,Array.back?_push],.inr (.inl hds)⟩

lemma root_tail_finish {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SCDocumentEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : RootTail t := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,hz]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hm := marker_finish_test hcorr hb
    have hnot : atDocumentStart p=false := by simp [atDocumentStart,peekAt_of_corr hcorr]
    have hstr : scanNextToken_dispatchStructural p '.'≠.ok none := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure]
      split <;> simp
    have hr := actual_structural hp hs hstr
    have hd : scanDocumentEnd p=.ok t := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure] at hr
      split at hr <;> simp_all
    obtain ⟨ends,de,ht,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p t hd
    have he : t.tokens=(p.tokens.toList++ends).toArray.push de := by
      apply Array.toList_inj.mp
      simpa [Array.toList_push,List.append_assoc] using ht
    exact ⟨de,by rw [he,Array.back?_push],.inr (.inr hde)⟩

/-- Consume a source boundary or enter the real source body using only
    successful native transitions. A zero-width source operation consumes
    no native token, and the induction continues on the source tail. -/
lemma step_boundary {i : String} {s t : ScannerState} {ready : Bool} {q f : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hp : RStreamPlan ready q f) (hend : f.chars=[])
    (hb : RStreamBoundary i s ready q) : RStreamCursor i t := by
  induction hp with
  | @nil ready q =>
    have he : (skipSep (surf i s)).chars=[] := by
      rw [←hb.aligned]
      simp [skipSep, hend, skip]
    exact (exhausted_no_success path he hs).elim
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing⟩
  | directive hm _ ht _ =>
    have hroot : NativeFloor s=0 := by
      rcases hb.landing with hf|hfollow
      · exact hf
      · obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
        subst d
        have hstop : skipSep ⟨'%'::cs,col⟩=⟨'%'::cs,col⟩ := rfl
        rw [hstop] at hfollow
        rcases hfollow with h|⟨hcol,hforbid⟩
        · cases h
        · cases hforbid
    have hfloor := L4YAML.Tests.Guards.GrammarLicensedStreamRun.directive_root path hb.depth hs hb.aligned hm hroot
    obtain ⟨hz,he⟩ := directive_receipt path hb.depth hs hb.aligned hm
    exact .boundary ⟨hz,he.symm,by simp,
      (slDirective_suffix hm).trans hb.suffix,hash_directive path hb.depth hs hb.aligned hm,atLine_anchor (directive_end hm),.inl hfloor⟩ ht hend
  | start hm hblank ht _ =>
    obtain ⟨hz,he⟩ := start_receipt path hb.depth hs hb.aligned hm hblank
    have hw := document_root_grant path hb.depth hs hb.aligned hm hblank rfl
    have hfloor := (warrant_floor_at_custody hw (custody_start (.root _)) he.symm).1
    exact .boundary ⟨hz,he.symm,fun _ => ⟨hfloor,start_ready path hb.depth hs hb.aligned hm hblank,root_tail_start path hb.depth hs hb.aligned hm hblank⟩,(scDirectivesEnd_suffix hm).trans hb.suffix,hash_start path hb.depth hs hb.aligned hm hblank,start_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList)),.inl hfloor⟩ ht hend
  | finish hm hblank ht _ =>
    obtain ⟨hz,he⟩ := finish_receipt path hb.depth hs hb.aligned hm hblank
    exact .boundary ⟨hz,he.symm,fun _ => ⟨(finish_root path hb.depth hs hb.aligned hm hblank).1,(finish_root path hb.depth hs hb.aligned hm hblank).2,root_tail_finish path hb.depth hs hb.aligned hm hblank⟩,
      (scDocumentEnd_suffix hm).trans hb.suffix,hash_finish path hb.depth hs hb.aligned hm hblank,finish_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList)),.inl (finish_root path hb.depth hs hb.aligned hm hblank).1⟩ ht hend
  | @body q r f ev hbody hcompleted hfollow ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev,hbody⟩⟩
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hpos := initial_body hb.aligned
    have hzero : s.inFlow=true → (skipSep (surf i s)).chars.length < q.chars.length := by
      simp [ScannerState.inFlow,hb.depth]
    have hsub := (schedule_suffix hlin).trans hb.suffix
    rcases step_scheduled_body hm path hdoc hpos hzero (RCursor.block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2)) hs with hd|hcur
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,hsub,hb.hash,bare_end_anchor hbody,.inr hfollow⟩
    · exact .body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hcur ht hend hsub hfollow
  | forget _ ih =>
    exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing⟩

lemma stream_step {i : String} {s t : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (h : RStreamCursor i s)
    (hs : scanNextToken s=.ok (some t)) : RStreamCursor i t := by
  cases h with
  | boundary hb hp he => exact step_boundary hm path hs hp he hb
  | body hdoc hpos hinside hcur ht he hsub hfollow =>
    rcases step_scheduled_body hm path hdoc hpos hinside hcur hs with hd|hnext
    · exact step_boundary hm path hs ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc,.inr hfollow⟩
    · exact .body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hnext ht he hsub hfollow

lemma stream_seed {i : String} (hm : Member i) : RStreamCursor i (scanSeed i) := by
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
  have htail : RootTail (scanSeed i) := by
    have he : (scanSeed i).tokens = ((ScannerState.mk' i).emit .streamStart).tokens := by
      unfold scanSeed; split
      · exact consumeBOM_preserves_tokens _
      · rfl
    unfold RootTail
    rw [he]
    exact ⟨_,rfl,.inl rfl⟩
  exact .boundary ⟨(scanSeed_depth0 i).1,he,fun _ => ⟨hf,ha,htail⟩,List.suffix_refl _,hash_seed i,.inl (by unfold behindMark; split <;> rfl),.inl hf⟩ hp rfl

lemma stream_cursor {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : RStreamCursor i s := by
  induction path with
  | seed => exact stream_seed hm
  | step hpath hs ih => exact stream_step hm hpath ih hs


/-- The actual reached active flow span always carries the original source
role/layout tape with its physical owner floor, even before dispatch. -/
lemma native_layout {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s)
    (hf : s.inFlow=true) : ∃ r, FlowReceipt i s r := by
  cases stream_cursor hm path with
  | boundary hb _ _ => simp [ScannerState.inFlow,hb.depth] at hf
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ _ _ _ => simp [ScannerState.inFlow,hb.depth] at hf
    | flow _ _ hLayout _ _ _ => exact ⟨_,hLayout.1⟩
    | key _ _ _ hb _ _ _ _ _ _ _ _ _ => simp [ScannerState.inFlow,hb.depth] at hf
    | keyFlow _ _ _ _ _ hLayout _ _ _ _ _ _ _ _ _ => exact ⟨_,hLayout⟩

end L4YAML.Tests.Guards.GrammarPropertyStreamRun
