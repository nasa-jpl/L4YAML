module
public import L4YAML.Proofs.Scanner.DirectiveRuns
public import L4YAML.Proofs.GrammarEquivalence.GrammarRouteSource

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicPlan L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarRoute
open L4YAML.Proofs.PreprocessProduction
namespace L4YAML.Tests.Guards.GrammarStreamClosure
open L4YAML.Tests.Guards.StreamMarker
def Percent (q : SurfPos) := q.chars.head?=some '%' → q.col=0
lemma percent {q : SurfPos} (h : q.col=0 ∨ q.chars=[]) : Percent q := by
  intro he
  rcases h with h|h
  · exact h
  · simp [h] at he


/-- The stream retains the original document readiness flag. A body can
    start only at the fresh native root; after a completed body a real
    document separator must reset that root before another bare body. -/
inductive StreamPlan : Bool → Bool → SurfPos → SurfPos → Prop where
  | nil {ready allow q} : StreamPlan ready allow q q
  | trivia {ready allow q r f} : r.chars <:+ q.chars → skipSep q=skipSep r → (q=r ∨ SepHead q) → Percent r → Base r → StreamPlan ready allow r f → StreamPlan ready allow q f
  | directive {q r f} : SLDirective q r → StreamPlan false true r f → StreamPlan false true q f
  | start {ready allow q r f} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → StreamPlan true false r f → StreamPlan ready allow q f
  | finish {ready allow q r f} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → StreamPlan true true r f → StreamPlan ready allow q f
  | body {allow q r f ev} : TLBareDocument q r ev → GrammarRoute.StartPlan (RootEnv q) q r → StreamPlan false false r f → StreamPlan true allow q f
  | forget {allow q f} : StreamPlan false allow q f → StreamPlan true allow q f

lemma add_directives_tail {q r f : SurfPos} {ev : List Event}
    (h : TStar TLOtherDirective q r ev) (ht : StreamPlan false true r f) : StreamPlan false true q f := by
  induction h with
  | nil => exact ht
  | cons _ _ _ _ _ hd _ ih => exact .directive hd.1.1 (ih ht)

lemma add_directives {q r f : SurfPos} {ev : List Event}
    (h : TLDirectiveRun q r ev) (ht : StreamPlan false true r f) : StreamPlan false true q f := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with | mk _ _ _ _ _ hd hr => exact .directive hd.1.1 (add_directives_tail hr ht)
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact add_directives_tail h1 (.directive h2.1.1 (add_directives_tail h3 ht))

lemma add_explicit_body {q r f : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev)
    (hf : DocFollow (skipSep r)) (ht : StreamPlan false false r f) : StreamPlan true false q f := by
  rcases body_cases h with hb|⟨hc,_⟩
  · exact .body hb (bare_document_run hb hf) ht
  · exact .trivia (sslComments_suffix hc) (sslComments_skip hc) (sslComments_shape hc) (percent (SSLComments_end_col0_or_eof hc)) (by intro h; rcases SSLComments_end_col0_or_eof hc with hh|hh; exact hh; simp [hh] at h) (.forget ht)

lemma add_explicit_doc {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLExplicitDocument q r ev) (hf : DocFollow (skipSep r))
    (ht : StreamPlan false false r f) : StreamPlan ready ready q f := by
  cases h with
  | withContent _ m _ _ hm hb =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht)

lemma add_any_doc {q r f : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev)
    (hf : DocFollow (skipSep r)) (ht : StreamPlan false false r f) : StreamPlan true true q f := by
  cases h with
  | bare _ _ _ hb => exact .body hb (bare_document_run hb hf) ht
  | explicit _ _ _ he => exact add_explicit_doc he hf ht
  | directive _ _ _ hd =>
    cases hd with
    | mk _ _ s₂ _ _ _ hr hm hb =>
      have hcol : s₂.col≠0 := by cases hm; simp
      exact .forget (add_directives hr (.start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht)))

lemma add_suffix {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLDocumentSuffix q r ev) (ht : StreamPlan true true r f) : StreamPlan ready ready q f := by
  cases h with
  | mk _ m _ hm hc =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .finish hm (comments_blank hc hcol) (.trivia (sslComments_suffix hc) (sslComments_skip hc) (sslComments_shape hc) (percent (SSLComments_end_col0_or_eof hc)) (by intro h; rcases SSLComments_end_col0_or_eof hc with hh|hh; exact hh; simp [hh] at h) ht)

lemma chain_stream {ready : Bool} {q r : SurfPos} {ev : List Event} (h : Chain ready q r ev)
    (hf : r.chars=[]) : StreamPlan ready ready q r := by
  induction h with
  | nil => exact .nil
  | skip _ _ _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (.inr (slComment_head hc)) (percent (SLComment_end_col0_or_eof hc)) (by intro h; rcases SLComment_end_col0_or_eof hc with hh|hh; exact hh; simp [hh] at h) (ih hf)
  | suffix _ _ _ _ _ _ hs _ ih => exact add_suffix hs (ih hf)
  | explicit _ _ _ _ _ _ hx ht ih => exact add_explicit_doc hx (chain_follow ht rfl hf) (ih hf)
  | doc _ _ _ _ _ hd ht ih => exact add_any_doc hd (chain_follow ht rfl hf) (ih hf)

lemma prepend_comments {ready : Bool} {q r f : SurfPos} (h : GStar SLComment q r)
    (ht : StreamPlan ready ready r f) : StreamPlan ready ready q f := by
  induction h with
  | nil => exact ht
  | cons _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (.inr (slComment_head hc)) (percent (SLComment_end_col0_or_eof hc)) (by intro h; rcases SLComment_end_col0_or_eof hc with hh|hh; exact hh; simp [hh] at h) (ih ht)

lemma original_ready_stream {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, StreamPlan true true (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  -- Chain begins with its real first document readiness.
  exact ⟨col,prepend_comments hm (chain_stream hch rfl)⟩

lemma finish_root {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDocumentEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) :
    NativeFloor t=0 ∧ t.simpleKeyAllowed=true ∧ t.allowDirectives=true ∧ Clean t r := by
  cases hm with
  | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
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
    have hlevel := (dispatchStructural_preserves_flowLevel _ _ _ hr).trans hpz
    have hd : scanDocumentEnd p=.ok t := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hm,hnot,bind,Except.bind,pure,Except.pure] at hr
      split at hr <;> simp_all
    have hn := L4YAML.Proofs.ColFloor.scanDocumentEnd_currentIndent_neg hd
      (L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base)
    obtain ⟨_,hmark,hf'⟩ := L4YAML.Proofs.StructureProduction.scanDocumentEnd_prod p _ hcorr rest rfl rfl t hd
    cases hmark
    exact ⟨by unfold NativeFloor; omega,L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hd,(L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields _ _ hd).2.2.1,clean_corr hf'⟩

lemma start_root {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDirectivesEnd q r)
    (hb : r.chars.head?.all L4YAML.CharPredicates.isBlankBool=true)
    : NativeFloor t=0 ∧ t.simpleKeyAllowed=true ∧ Clean t r := by
  cases hm with
    | mk rest =>
      obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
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
      have hn := L4YAML.Proofs.ColFloor.scanDocumentStart_currentIndent_neg
        (L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base)
      obtain ⟨_,hmark,hf'⟩ := L4YAML.Proofs.StructureProduction.scanDocumentStart_prod p _ hcorr rest rfl rfl
      cases hmark
      exact ⟨by unfold NativeFloor; omega,rfl,clean_corr hf'⟩

lemma directive_gate {p t : ScannerState} (h : scanDirective p=.ok t) : Gate t := by
  have stop (u : ScannerState) : (skipToEndOfLine u).peek?≠some '#' := by
    intro hp
    rcases L4YAML.Proofs.StructureProduction.skipToEndOfLine_at_break_or_eof u with hn|⟨c,he,hc⟩
    · simp_all
    · rw [hp] at he; cases he; contradiction
  unfold scanDirective at h
  simp only at h
  repeat' split at h
  all_goals cases h
  all_goals intro hp; exact (stop _ hp).elim

/-- An unclassified prefix gives a finite route. Execute the source program
along that route, releasing local owners at every document boundary. -/
lemma no_route {i : String} {s z : ScannerState} {q f : SurfPos} {ready allow : Bool}
    (plan : StreamPlan ready allow q f) (route : Route i s z) (hz : s.flowLevel=0)
    (ha : skipSep q=skipSep (surf i s)) (hp : q.chars <:+ (behindMark i.toList).chars)
    (gate : Clean s q) (hr : ready=true → NativeFloor s=0 ∧ s.simpleKeyAllowed=true ∧ Base q) (had : allow=true → s.allowDirectives=true ∧ Percent q) (hend : f.chars=[]) : False := by
  induction plan generalizing s with
  | nil =>
    obtain ⟨_,hs,_⟩ := route.next hz (.done (by rw [←ha]; simp [skipSep,skip,hend])) (gate.gate (by simp [SepStop,hend]))
    exact exhausted_no_success route.path (by rw [←ha]; simp [skipSep,skip,hend]) hs
  | forget _ ih => exact ih route hz ha hp gate (by simp) had hend
  | trivia hs he shape hper hbase _ ih => exact ih route hz (he.symm.trans ha) (hs.trans hp) (gate.step shape) (fun h => ⟨(hr h).1,(hr h).2.1,hbase⟩) (fun h => ⟨(had h).1,hper⟩) hend
  | directive hd _ ih =>
    have hgate := gate.gate (by obtain ⟨d,cs,col,rfl,he⟩ := directive_head hd; subst d; simp [SepStop])
    obtain ⟨_,hs,ht⟩ := route.next hz (.directive ha hd (had rfl).1 ((had rfl).2 (by cases hd <;> rfl))) hgate
    obtain ⟨hz',ha'⟩ := directive_receipt route.path hz hs ha hd
    obtain ⟨d,cs,col,rfl,he⟩ := directive_head hd
    subst d
    obtain ⟨p,c,hp0,_,hch⟩ := prepared_boundary route.path hs ha (by rfl)
    simp at hch; subst c
    have hstep := directive_step hp0 hs (by rwa [preprocess_preserves_flowLevel _ _ _ hp0])
    refine ih ht hz' ha'.symm ((slDirective_suffix hd).trans hp) ((directive_gate hstep).clean _) (by simp) (fun _ => ⟨?_,by cases hd <;> exact percent (SSLComments_end_col0_or_eof ‹SSLComments _ _›)⟩) hend
    exact (L4YAML.Proofs.DirectiveRuns.scanDirective_fields _ _ hstep).2.2.trans
      (L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hstep)
  | start hm hb _ ih =>
    obtain ⟨_,hs,ht⟩ := route.next hz (.start ha hm) (gate.gate (by cases hm; simp [SepStop]))
    obtain ⟨hz',ha'⟩ := start_receipt route.path hz hs ha hm hb
    exact ih ht hz' ha'.symm ((scDirectivesEnd_suffix hm).trans hp)
      (start_root route.path hz hs ha hm hb).2.2
      (fun _ => ⟨(start_root route.path hz hs ha hm hb).1,(start_root route.path hz hs ha hm hb).2.1,by intro h; rw [h] at hb; contradiction⟩) (by simp) hend
  | finish hm hb _ ih =>
    obtain ⟨_,hs,ht⟩ := route.next hz (.finish ha hm) (gate.gate (by cases hm; simp [SepStop]))
    obtain ⟨hz',ha'⟩ := finish_receipt route.path hz hs ha hm hb
    exact ih ht hz' ha'.symm ((scDocumentEnd_suffix hm).trans hp)
      (finish_root route.path hz hs ha hm hb).2.2.2
      (fun _ => ⟨(finish_root route.path hz hs ha hm hb).1,(finish_root route.path hz hs ha hm hb).2.1,by intro h; rw [h] at hb; contradiction⟩)
      (fun _ => ⟨(finish_root route.path hz hs ha hm hb).2.2.1,by
        intro h; rw [h] at hb; contradiction⟩) hend
  | @body _ q r f ev hd run _ ih =>
    obtain ⟨hf,hk,hbase⟩ := hr rfl
    have hw := warrant_at_marker (.root q) route.path hz hf ha
    have hb : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,ha,hz⟩
    have doc : DocumentWindow i q r := ⟨hp,ev,hd⟩
    obtain ⟨_,rt,_,ht,gt,_⟩ := run.go route doc (initial_body ha) hb gate hbase (Nat.le_refl _) ⟨.inl hk,StreamAdjacent.armed hk⟩ (Nat.le_refl _)
    exact ih rt ht.depth ht.aligned (run.sub.trans hp) gt (by simp) (by simp) hend

lemma classify_clean {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s)
    : Inside i s ∨ (s.flowLevel=0 ∧ Outside i s ∧ Gate s) := by
  apply Classical.byContradiction
  intro hx
  have stop : ¬Inside i s := fun h => hx (.inl h)
  have bad : s.flowLevel=0 → Outside i s → Gate s → False := fun hz ho hg => hx (.inr ⟨hz,ho,hg⟩)
  obtain ⟨ev,h⟩ := hm.1
  obtain ⟨col,plan⟩ := original_ready_stream h
  have seg : Segment (scanSeed i) s := by
    clear bad stop hx
    induction path with
    | seed => exact .nil _
    | step _ hs ih => exact segment_trans ih (.cons hs (.nil _))
  have rt : Route i (scanSeed i) s := ⟨.seed,seg,stop,bad⟩
  apply no_route plan rt (scanSeed_depth0 i).1
    (by rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]) (List.suffix_refl _) (by
      obtain ⟨p,hc⟩ := corr_of_prefix (input:=i) .seed
      rw [←L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i,surf_of_corr (prefix_input (show ScanPrefix i (scanSeed i) from .seed)) hc]
      exact clean_corr hc) _ (by
      intro _; refine ⟨?_,by intro _; unfold behindMark; split <;> rfl⟩; unfold scanSeed; split
      · simp only [ScannerState.consumeBOM,ScannerState.advance]; repeat' split
        all_goals rfl
      · rfl) rfl
  intro _
  refine ⟨?_,?_,by intro _; unfold behindMark; split <;> rfl⟩
  all_goals try unfold NativeFloor
  all_goals unfold scanSeed
  all_goals split
  all_goals try rfl
  all_goals simp only [ScannerState.consumeBOM,ScannerState.advance]
  all_goals repeat' split
  all_goals rfl

lemma classify_prefix {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s)
    : Inside i s ∨ (s.flowLevel=0 ∧ Outside i s) := by
  exact (classify_clean hm path).imp_right (fun h => ⟨h.1,h.2.1⟩)



lemma stream_eof {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s)
    (stop : scanNextToken s=.ok none) : s.flowLevel=0 := by
  rcases classify_prefix hm path with ⟨_,_,_,_,_,_,h⟩|⟨hz,_⟩
  · exact (GrammarFloorInterior.collection_eof_impossible path h stop).elim
  · exact hz

lemma scansAt33 : L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 := by
  intro i e hr he hm
  obtain ⟨s,path,hx⟩ := refusal_local hr
  rcases hx with hx|⟨hn,hx⟩
  · exact L4YAML.Tests.Guards.FlowEofLeaf.step_no_flow_eof path hx he
  · exact L4YAML.Tests.Guards.FlowEofLeaf.end_no_flow_eof hx (stream_eof hm path hn) he

end L4YAML.Tests.Guards.GrammarStreamClosure
