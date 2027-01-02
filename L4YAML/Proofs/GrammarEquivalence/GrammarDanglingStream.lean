module
public import L4YAML.Proofs.GrammarEquivalence.GrammarDanglingBody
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
open L4YAML.Tests.Guards.GrammarPropertyStreamRun (atLine_anchor bare_end_anchor doc_window_end_anchor start_marker_anchor finish_marker_anchor start_ready finish_root root_tail_start root_tail_finish)
open L4YAML.Tests.Guards.GrammarDanglingBody
open L4YAML.Tests.Guards.GrammarDanglingTail
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Tests.Guards.GrammarFirstDash (kept_preprocess)
namespace L4YAML.Tests.Guards.GrammarDanglingStream

def StructuralTail (ts : Array GrammarDanglingTail.PT) : Prop :=
  ∀ j, prevRealIdx? ts ts.size=some j →
    ts[j]!.val.isNodeBody=false ∧ ts[j]!.val.isNodeProperty=false ∧ ts[j]!.val.isFlowClose=false

lemma StructuralTail.good {s : ScannerState} (h : StructuralTail s.tokens) : BlockGood s :=
  ⟨good_of_clear (fun j hj => (h j hj).2.1),structural_clean h⟩

lemma structural_push {ts : Array GrammarDanglingTail.PT} {v : GrammarDanglingTail.PT}
    (hn : v.val≠.placeholder) (hb : v.val.isNodeBody=false)
    (hp : v.val.isNodeProperty=false) (hf : v.val.isFlowClose=false) :
    StructuralTail (ts.push v) := by
  intro j hj
  rw [Array.size_push,prevRealIdx?_push_top hn] at hj
  have he := Option.some.inj hj; subst j
  rw [push_getElem!_top]
  exact ⟨hb,hp,hf⟩

lemma structural_placeholder {ts : Array GrammarDanglingTail.PT} {v : GrammarDanglingTail.PT}
    (h : StructuralTail ts) (hv : v.val=.placeholder) : StructuralTail (ts.push v) := by
  intro j hj
  rw [prevRealIdx?_push_placeholder_top hv] at hj
  rw [push_getElem!_below _ (prevRealIdx?_lt hj)]
  exact h j hj

lemma structural_root {s : ScannerState} (h : RootTail s) : StructuralTail s.tokens := by
  obtain ⟨v,hv,ht⟩ := h
  have hne : s.tokens.size≠0 := by intro h; have he := Array.size_eq_zero_iff.mp h; simp [he] at hv
  obtain ⟨a,b,he⟩ := Array.eq_push_of_size_ne_zero hne
  rw [he,Array.back?_push] at hv
  have hb := Option.some.inj hv; subst b
  rw [he]
  rcases ht with ht|ht|ht <;> exact structural_push (by simp [ht]) (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht];rfl)

lemma directive_tail {s t : ScannerState} (hd : scanDirective s=.ok t) (h : StructuralTail s.tokens) :
    StructuralTail t.tokens := by
  unfold scanDirective at hd
  split at hd
  · contradiction
  · simp only [] at hd
    split at hd
    · split at hd
      · rename_i s_inner h_inner
        have h_eq := Except.ok.inj hd; subst h_eq
        simp only [skipToEndOfLine_preserves_tokens]
        unfold scanYamlDirective at h_inner
        simp only [bind, Except.bind] at h_inner
        split at h_inner <;> try contradiction
        repeat (any_goals (split at h_inner))
        all_goals (try contradiction)
        all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
        all_goals
          simp only [ScannerState.emitAt, skipWhitespace_preserves_tokens,
            collectVersionMinorLoop_preserves_tokens, collectVersionMajorLoop_preserves_tokens,
            collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]
          exact structural_push (by simp) rfl rfl rfl
      · contradiction
    · split at hd
      · split at hd
        · rename_i s_inner h_inner
          have h_eq := Except.ok.inj hd; subst h_eq
          simp only [skipToEndOfLine_preserves_tokens]
          unfold scanTagDirective at h_inner
          dsimp only [] at h_inner
          simp only [bind, Except.bind] at h_inner
          split at h_inner
          · contradiction
          split at h_inner
          · contradiction
          split at h_inner <;> try (split at h_inner <;> try contradiction)
          all_goals (try contradiction)
          all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
          all_goals
            simp only [ScannerState.emitAt, collectTagPrefixLoop_preserves_tokens,
              skipWhitespace_preserves_tokens, collectTagHandleDirectiveLoop_preserves_tokens,
              collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]
            exact structural_push (by simp) rfl rfl rfl
        · contradiction
      · simp only [Except.ok.injEq] at hd; subst hd
        simpa [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
          collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens] using h

lemma directive_structural {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (ha : skipSep q=skipSep (surf i s)) (hm : SLDirective q r)
    (hf : NativeFloor s=0) (ht : StructuralTail s.tokens) : StructuralTail t.tokens := by
  obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
  subst d
  obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs ha (by rfl)
  simp at hch; subst c
  have hpz : p.flowLevel=0 := by rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  have hi := kept_preprocess path hp hcorr hf (by omega)
  have hpt : StructuralTail p.tokens := by
    rcases preprocess_tokens_of_indents_eq hp hi with he|⟨v,hv,he⟩
    · rwa [he]
    · rw [he]; exact structural_placeholder (structural_placeholder ht hv) hv
  exact directive_tail (directive_step hp hs hpz) hpt

structure DStreamBoundary (i : String) (s : ScannerState) (ready : Bool) (q : SurfPos) : Prop where
  depth : s.flowLevel=0
  aligned : skipSep q=skipSep (surf i s)
  root : ready=true → NativeFloor s=0 ∧ s.simpleKeyAllowed=true ∧ RootTail s
  suffix : q.chars <:+ (behindMark i.toList).chars
  hash : HashReady s
  anchor : SourceAnchor i q
  landing : NativeFloor s=0 ∨ DocFollow (skipSep q)
  good : BlockGood s
  tail : StructuralTail s.tokens ∨ DocFollow (skipSep q)

inductive DStreamCursor (i : String) (s : ScannerState) : Prop where
  | boundary {ready q f} : DStreamBoundary i s ready q → RStreamPlan ready q f → f.chars=[] →
      DStreamCursor i s
  | body {b e f} : DocumentWindow i b e → InBody i s b →
      (s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length) →
      DCursor i s b e → RStreamPlan false e f → f.chars=[] →
      e.chars <:+ (behindMark i.toList).chars → DocFollow (skipSep e) → DStreamCursor i s

lemma step_boundary {i : String} {s t : ScannerState} {ready : Bool} {q f : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hp : RStreamPlan ready q f) (hend : f.chars=[])
    (hb : DStreamBoundary i s ready q) : DStreamCursor i t := by
  induction hp with
  | @nil ready q =>
    have he : (skipSep (surf i s)).chars=[] := by
      rw [←hb.aligned]
      simp [skipSep, hend, skip]
    exact (exhausted_no_success path he hs).elim
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing,hb.good,by rw [←he]; exact hb.tail⟩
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
    have htail : StructuralTail s.tokens := by
      rcases hb.tail with ht|hfollow
      · exact ht
      · obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
        subst d
        have hstop : skipSep ⟨'%'::cs,col⟩=⟨'%'::cs,col⟩ := rfl
        rw [hstop] at hfollow
        rcases hfollow with h|⟨hcol,hforbid⟩
        · cases h
        · cases hforbid
    have hst := directive_structural path hb.depth hs hb.aligned hm hroot htail
    obtain ⟨hz,he⟩ := directive_receipt path hb.depth hs hb.aligned hm
    exact .boundary ⟨hz,he.symm,by simp,
      (slDirective_suffix hm).trans hb.suffix,hash_directive path hb.depth hs hb.aligned hm,atLine_anchor (directive_end hm),.inl hfloor,hst.good,.inl hst⟩ ht hend
  | start hm hblank ht _ =>
    obtain ⟨hz,he⟩ := start_receipt path hb.depth hs hb.aligned hm hblank
    have hw := document_root_grant path hb.depth hs hb.aligned hm hblank rfl
    have hfloor := (warrant_floor_at_custody hw (custody_start (.root _)) he.symm).1
    have hst := structural_root (root_tail_start path hb.depth hs hb.aligned hm hblank)
    exact .boundary ⟨hz,he.symm,fun _ => ⟨hfloor,start_ready path hb.depth hs hb.aligned hm hblank,root_tail_start path hb.depth hs hb.aligned hm hblank⟩,(scDirectivesEnd_suffix hm).trans hb.suffix,hash_start path hb.depth hs hb.aligned hm hblank,start_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList)),.inl hfloor,hst.good,.inl hst⟩ ht hend
  | finish hm hblank ht _ =>
    obtain ⟨hz,he⟩ := finish_receipt path hb.depth hs hb.aligned hm hblank
    have hst := structural_root (root_tail_finish path hb.depth hs hb.aligned hm hblank)
    exact .boundary ⟨hz,he.symm,fun _ => ⟨(finish_root path hb.depth hs hb.aligned hm hblank).1,(finish_root path hb.depth hs hb.aligned hm hblank).2,root_tail_finish path hb.depth hs hb.aligned hm hblank⟩,
      (scDocumentEnd_suffix hm).trans hb.suffix,hash_finish path hb.depth hs hb.aligned hm hblank,finish_marker_anchor hm (hb.suffix.trans (behindMark_suffix i.toList)),.inl (finish_root path hb.depth hs hb.aligned hm hblank).1,hst.good,.inl hst⟩ ht hend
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
    rcases GrammarDanglingBody.step_scheduled_body hm path hdoc hpos hzero (DCursor.block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2) hb.good) hs with ⟨hd,hgood⟩|hcur
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,hsub,hb.hash,bare_end_anchor hbody,.inr hfollow,hgood,.inr hfollow⟩
    · exact .body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hcur ht hend hsub hfollow
  | forget _ ih =>
    exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing,hb.good,hb.tail⟩

lemma stream_step {i : String} {s t : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (h : DStreamCursor i s)
    (hs : scanNextToken s=.ok (some t)) : DStreamCursor i t := by
  cases h with
  | boundary hb hp he => exact step_boundary hm path hs hp he hb
  | body hdoc hpos hinside hcur ht he hsub hfollow =>
    rcases GrammarDanglingBody.step_scheduled_body hm path hdoc hpos hinside hcur hs with ⟨hd,hgood⟩|hnext
    · exact step_boundary hm path hs ht he ⟨hd.depth,hd.aligned,by simp,hsub,GrammarDanglingBody.cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc,.inr hfollow,hgood,.inr hfollow⟩
    · exact .body hdoc (advance_body path hpos hs) (fun _ => advance_body_inside path hpos hs) hnext ht he hsub hfollow

lemma stream_seed {i : String} (hm : Member i) : DStreamCursor i (scanSeed i) := by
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
  have hst := structural_root htail
  exact .boundary ⟨(scanSeed_depth0 i).1,he,fun _ => ⟨hf,ha,htail⟩,List.suffix_refl _,hash_seed i,.inl (by unfold behindMark; split <;> rfl),.inl hf,hst.good,.inl hst⟩ hp rfl

lemma stream_cursor {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : DStreamCursor i s := by
  induction path with
  | seed => exact stream_seed hm
  | step hpath hs ih => exact stream_step hm hpath ih hs


end L4YAML.Tests.Guards.GrammarDanglingStream
