module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutNativeStep
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalFlowNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarAnchorJournal
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorReplay

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarJournalFlow L4YAML.Tests.Guards.GrammarJournalFlowNext
open L4YAML.Tests.Guards.GrammarLayoutNativeCut (layout_prepared native_nonempty)
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarLayoutNativeStep (source_suffix content_stack)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (Piece piece_receipt)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarFlowLayout (Path Edge path_end path_suffix)
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarFlowCommon L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarDocumentEndCut L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarPlainDispatchAccept

open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteLex)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep colon_adjacency)
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.FlowPlainSuccessfulSpan
open L4YAML.Tests.Guards.GrammarBlockColonLine
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarJournalNativeFlow

/-- The native source layout and semantic trace are indices of the same
source continuation. -/
def JournalLayout (i : String) (s : ScannerState) (f : SurfPos) (ev : List Event) : Prop :=
  ∃ (n : Nat) (q : SurfPos) (u v : Role),
    s.currentIndent < (n:Int) ∧ n≤q.col ∧ q.chars <:+ i.toList ∧ GStar SSWhite q (surf i s) ∧
    nativeRole s=u ∧ LastTokenReal s.tokens ∧ Tape n q f s.flowStack.toList.reverse [] u v ev

lemma layout_erase {i : String} {s : ScannerState} {f : SurfPos} {ev : List Event}
    (h : JournalLayout i s f ev) : GrammarLayoutNativeCut.NativeLayout i s f := by
  obtain ⟨n,q,u,v,hi,hq,hsub,hw,hr,hreal,ht⟩ := h
  exact ⟨n,q,u,v,hi,hq,hsub,hw,hr,hreal,tape_erase ht⟩

def JournalDelta (s t : ScannerState) (ev : List Event) : Prop :=
  ∀ env, AnchorsCovered env s → AnchorsCovered (ev.foldl advanceEnv env) t

lemma quiet_register {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hne : c≠'&')
    (hm : atDocumentBoundary p=false) : t.definedAnchors=s.definedAnchors := by
  obtain ⟨p',c',hp',hd⟩ := anchor_step_exact hs
  rw [hp] at hp'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp'))
  rcases hd with ⟨he,_⟩|⟨hm',_⟩|he
  · exact (hne he).elim
  · rcases hm' with ⟨h,_⟩|⟨h,_⟩ <;> simp_all [atDocumentBoundary]
  · exact he

lemma quiet_delta {s t : ScannerState} (h : t.definedAnchors=s.definedAnchors) :
    JournalDelta s t [] := by
  intro env ha
  exact covered_quiet ha h

lemma alias_delta {s t : ScannerState} {cs : List Char}
    (h : t.definedAnchors=s.definedAnchors) : JournalDelta s t (aliasEvents cs) := by
  intro env ha
  cases cs with
  | nil => exact covered_quiet ha h
  | cons c rest =>
    by_cases hc : c='*'
    · subst c
      exact covered_quiet ha h
    · simp [aliasEvents,hc]; exact covered_quiet ha h

lemma tag_delta {s t : ScannerState} {cs : List Char}
    (h : t.definedAnchors=s.definedAnchors) : JournalDelta s t (tagEvents cs) := by
  intro env ha
  unfold tagEvents
  split <;> exact covered_quiet ha h

lemma fragment_delta {s p t : ScannerState} {n : Nat} {q r : SurfPos}
    {a k : List Bool} {u v : Role} {ev : List Event} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hbyte : q.chars.head?=some c)
    (hm : atDocumentBoundary p=false) (hfrag : Significant n q r a k u v ev) :
    JournalDelta s t ev := by
  have hguard : c≠'&' → t.definedAnchors=s.definedAnchors := fun hne => quiet_register hp hs hne hm
  cases hfrag with
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ =>
    apply quiet_delta (hguard ?_)
    cases h
    simp at hbyte
    rw [←hbyte]; decide
  | neutral h _ hsig =>
    cases h with
    | sep _ => exact (hsig rfl).elim
    | plain h _ _ =>
      have hn : c≠'&' := by
        obtain ⟨_,hf,_⟩ := plain_steps h
        cases hf with
        | nonIndicator ch rest col _ hi => simp at hbyte; subst c; intro he; subst ch; exact hi (by decide)
        | dashSafe _ _ _ _ => simp at hbyte; rw [←hbyte]; decide
        | colonSafe _ _ _ _ => simp at hbyte; rw [←hbyte]; decide
        | questionSafe _ _ _ _ => simp at hbyte; rw [←hbyte]; decide
      exact quiet_delta (hguard hn)
    | quotedSingle h _ _ | quotedDouble h _ =>
      apply quiet_delta (hguard ?_)
      cases h
      rename_i hl _ _
      cases hl
      simp at hbyte
      rw [←hbyte]; decide
    | tag h _ =>
      apply tag_delta (hguard ?_)
      obtain ⟨_,_,rfl⟩ := tag_head h
      simp at hbyte
      rw [←hbyte]; decide
    | alias h _ =>
      apply alias_delta (hguard ?_)
      obtain ⟨_,_,rfl⟩ := alias_head h
      simp at hbyte
      rw [←hbyte]; decide
    | anchor h =>
      have he : c='&' := Option.some.inj (hbyte.symm.trans (by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl))
      subst c
      have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
      intro env ha
      have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
      rw [(name_anchor_event hcorr h).1]
      exact covered_push ha ((dispatch_amp_exact (adOf p) t hd).trans
        (congrArg (fun arr => arr.push (nativeName (adOf p))) (prepared_anchors hp)))
    | question h _ | colon h _ | gluedColon h | comma h =>
      apply quiet_delta (hguard ?_)
      cases h
      simp at hbyte
      rw [←hbyte]; decide

/-- Source and native events advance together on the actual selected fragment. -/
lemma finish {i : String} {s t : ScannerState} {n : Nat} {q r z f : SurfPos}
    {a k : List Bool} {u v w : Role} {now later : List Event}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hs : scanNextToken s=.ok (some t))
    (hi : s.currentIndent<(n:Int)) (hq : n≤q.col) (hsuffix : q.chars <:+ i.toList)
    (hfrag : Significant n q r a k u v now) (ht : Tape n r f k [] v w later)
    (hc : ScannerSurfCorr t z) (hw : GStar SSWhite r z)
    (hrole : nativeRole t=v) (hreal : LastTokenReal t.tokens)
    (hstack : t.flowStack.toList.reverse=k) : JournalLayout i t f later := by
  have he := significant_edge hfrag
  have hind := scanNextToken_indents_of_inFlow s t hf hs
  have hci : t.currentIndent=s.currentIndent := by unfold ScannerState.currentIndent; rw [hind]
  refine ⟨n,r,v,w,by rwa [hci],he.ge hq,he.suffix.trans hsuffix,?_,hrole,hreal,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hs)) hc]; exact hw
  · rwa [hstack]

lemma piece_step {i : String} {s p t : ScannerState} {n : Nat} {q r f : SurfPos} {c : Char}
    {a k : List Bool} {u v w : Role} {now later : List Event}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q) (hrole : nativeRole s=u)
    (hreal : LastTokenReal s.tokens) (hfloor : (p.currentIndent:Int)<p.col)
    (hi : s.currentIndent<(n:Int)) (hq : n≤q.col)
    (hfrag : Significant n q r a k u v now) (ht : Tape n r f k [] v w later)
    (hpiece : Piece c q r a k u v) (hsource : s.flowStack.toList.reverse=a)
    (hmarker : atDocumentBoundary p=false) (hdir : c≠'%') : JournalLayout i t f later := by
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hsync := FlowSync_preprocess s p c hp (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hstack : agrees p a := by
    unfold agrees; rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp,hsource]
  have hrol : RoleRel a (nativeRole p) u :=
    .inr ((role_prepare_preserves hf hreal hp).trans hrole)
  obtain ⟨u',hd,hcorr,hstk,hout,hreal'⟩ := piece_receipt hpiece hc hstack hsync hrol
  have hstr := inside_structural_none hpf (by omega) (fun _ => by simpa [atDocumentBoundary] using hmarker) hdir
  have hdp : p.directivesPresent=false := by
    rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact prefix_flow_no_directives path hf
  have hr : Recipe s (some u') := .flow hp (inside_landing_guards _ _ hf) hstr
    (inside_content_guards _ hpf hdp) (by simpa [adOf_flow_prep path hf hp] using hd)
  have hrun := hr.run
  rw [hs] at hrun; cases hrun
  exact finish path hf hs hi hq (source_suffix path hp hc) hfrag ht hcorr (.nil _) hout hreal' hstk

lemma indicator_step {i : String} {s p t : ScannerState} {n : Nat} {q r f : SurfPos} {c : Char}
    {u w : Role} {a : List Bool} {now later : List Event}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hfloor : (p.currentIndent:Int)<p.col) (hi : s.currentIndent<(n:Int)) (hq : n≤q.col)
    (hfrag : Significant n q r a a u .mid now)
    (ht : Tape n r f a [] .mid w later)
    (hreceipt : IndicatorReceipt p c r a)
    (hchar : c='?' ∨ c=':') (hadj : scanNextToken_checkFlowAdjacency p c=.ok ())
    (hmarker : atDocumentBoundary p=false) : JournalLayout i t f later := by
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  obtain ⟨u',hd,hcorr,hstk,hout,hreal'⟩ := hreceipt
  have hdir : c≠'%' := by rcases hchar with rfl|rfl <;> decide
  have hstr := inside_structural_none hpf (by omega) (fun _ => by simpa [atDocumentBoundary] using hmarker) hdir
  have hdp : p.directivesPresent=false := by
    rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact prefix_flow_no_directives path hf
  have hfl := flow_other_none hchar hadj
  have had := adOf_flow_prep path hf hp
  have hr : Recipe s (some u') := .indicator hp (inside_landing_guards _ _ hf) hstr
    (inside_content_guards _ hpf hdp) (by simpa [had] using hfl) (by simpa [had] using hd)
  have hrun := hr.run
  rw [hs] at hrun; cases hrun
  exact finish path hf hs hi hq (source_suffix path hp hc) hfrag ht hcorr (.nil _) hout hreal' hstk

/-- Advance the same source role/layout program by the exact successful
native fragment; quoted and property spans are exact and the plain span
may borrow only inline whitespace. -/
lemma step {i : String} {s t : ScannerState} {b e f : SurfPos} {ev : List Event}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true) (h : JournalLayout i s f ev)
    (hdoc : DocumentWindow i b e) (hpos : InBody i s b) (hle : e.chars.length≤f.chars.length)
    (hs : scanNextToken s=.ok (some t)) : ∃ now later, ev=now++later ∧ JournalLayout i t f later ∧ JournalDelta s t now := by
  obtain ⟨p,c,hp⟩ := L4YAML.Tests.Guards.GrammarNativeSuccessAdvance.successful_preprocess hs
  have herase := layout_erase h
  obtain ⟨hhash,hfloor⟩ := layout_prepared path hf herase hp
  obtain ⟨n,q0,u,w,hi,hq0,hsub,hw,hrole,hreal,ht⟩ := h
  have hne := native_nonempty path hf
  rcases next ht hq0 with ⟨he,_,_,_⟩|⟨r,k,v,now,later,hq,hev,hfrag,hrest⟩
  · exact (hne he).elim
  have halign : skipSep q0=skipSep (surf i s) := gstar_sswhite_skip hw
  obtain ⟨hcorr,hbyte⟩ := source_landing path halign hp hhash
  generalize hqe : skipSep q0=q at hq hfrag hcorr hbyte halign
  have hlt := GrammarLayoutRoleNext.significant_progress (significant_erase hfrag) hne
  have hfree := body_free path hdoc hpos hp hcorr halign hlt (Nat.le_trans hle (path_suffix (tape_path hrest)).length_le)
  have hmarker := boundary_false hcorr (forbidden_head hfree hlt)
  have hdelta := fragment_delta hp hs hcorr hbyte hmarker hfrag
  refine ⟨now,later,hev,?_,hdelta⟩
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hstack : agrees p s.flowStack.toList.reverse := by
    unfold agrees; rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
  have hpr : nativeRole p=u := (role_prepare_preserves hf hreal hp).trans hrole
  have had := adOf_flow_prep path hf hp
  have hpk := preprocess_peek_eq s p c hp
  generalize hsrcstack : s.flowStack.toList.reverse=stack at hfrag hstack hne
  cases hfrag with
  | seqOpen hl hn =>
    have hch : q.chars.head?=some '[' := by cases hl; rfl
    have he := Option.some.inj (hbyte.symm.trans hch)
    subst c
    exact piece_step path hf hp hs hcorr hrole hreal hfloor hi hq (.seqOpen hl hn) hrest (.openSeq hl hn) hsrcstack hmarker (by decide)
  | seqClose hl ht =>
    have hch : q.chars.head?=some ']' := by cases hl; rfl
    have he := Option.some.inj (hbyte.symm.trans hch)
    subst c
    exact piece_step path hf hp hs hcorr hrole hreal hfloor hi hq (.seqClose hl ht) hrest (.closeSeq hl ht) hsrcstack hmarker (by decide)
  | mapOpen hl hn =>
    have hch : q.chars.head?=some '{' := by cases hl; rfl
    have he := Option.some.inj (hbyte.symm.trans hch)
    subst c
    exact piece_step path hf hp hs hcorr hrole hreal hfloor hi hq (.mapOpen hl hn) hrest (.openMap hl hn) hsrcstack hmarker (by decide)
  | mapClose hl ht =>
    have hch : q.chars.head?=some '}' := by cases hl; rfl
    have he := Option.some.inj (hbyte.symm.trans hch)
    subst c
    exact piece_step path hf hp hs hcorr hrole hreal hfloor hi hq (.mapClose hl ht) hrest (.closeMap hl ht) hsrcstack hmarker (by decide)
  | neutral hr hn hsig =>
    have hm0 : (!k.isEmpty)=true := by cases k with | nil => exact (hne rfl).elim | cons => rfl
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | comma hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ',' from by cases hl; rfl))
      subst c
      exact piece_step path hf hp hs hcorr hrole hreal hfloor hi hq (.neutral (.comma hl) hn hsig) hrest
        (.comma hl hm0 hn.2) hsrcstack hmarker (by decide)
    | question hl hb =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '?' from by cases hl; rfl))
      subst c
      have hblank := hb.resolve_left (by rw [hm0]; decide)
      have hru : u=.fresh := hn.resolve_left (by rw [hm0]; decide)
      have hreceipt := question_receipt hcorr hl hpf (hpr.trans hru) hblank hstack
      have hcan : Can p.inFlow .starter (nativeRole p) := by rw [hpf,hpr,hru]; exact .inr (.inl rfl)
      exact indicator_step path hf hp hs hcorr hfloor hi hq (.neutral (.question hl hb) hn hsig) hrest hreceipt (.inl rfl)
        (role_adjacency_start hcan) hmarker
    | colon hl hfol =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hfol' := hfol.resolve_left (by rw [hm0]; decide)
      have hsel := ordinary_colon_candidate hcorr hl hpf hfol'.1
      have hv := native_flow_colon_ready hm path (by simp [ScannerState.inFlow] at hf; omega) hp (by rwa [had])
      rw [had] at hv
      have hreceipt := colon_receipt hcorr hl hpf hsel hv hstack
      exact indicator_step path hf hp hs hcorr hfloor hi hq (.neutral (.colon hl hfol) hn hsig) hrest hreceipt (.inr rfl)
        (colon_adjacency hsel) hmarker
    | gluedColon hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hsel := prefix_glued path hf hreal (hrole.trans hn.2) hp
      have hv := native_flow_colon_ready hm path (by simp [ScannerState.inFlow] at hf; omega) hp hsel
      rw [had] at hsel hv
      have hreceipt := colon_receipt hcorr hl hpf hsel hv hstack
      exact indicator_step path hf hp hs hcorr hfloor hi hq (.neutral (.gluedColon hl) hn hsig) hrest hreceipt (.inr rfl)
        (colon_adjacency hsel) hmarker
    | quotedSingle hq' hn' ht =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '\'' from by cases hq'; cases ‹GLit '\'' q _›; rfl))
      subst c
      have hd := successful_quote_dispatch hp (.inr rfl) hs
      rw [had] at hd
      obtain ⟨hc,hr,hreal'⟩ := dispatch_quote_span hcorr hpk (.single hq' hn') hd
      exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.quotedSingle hq' hn' ht) hn hsig) hrest hc (.nil _) hr hreal' ((content_stack hp hd).trans hsrcstack)
    | quotedDouble hq' ht =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '"' from by cases hq'; cases ‹GLit '"' q _›; rfl))
      subst c
      have hd := successful_quote_dispatch hp (.inl rfl) hs
      rw [had] at hd
      obtain ⟨hc,hr,hreal'⟩ := dispatch_quote_span hcorr hpk (.double hq') hd
      exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.quotedDouble hq' ht) hn hsig) hrest hc (.nil _) hr hreal' ((content_stack hp hd).trans hsrcstack)
    | anchor hlex =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '&' from by obtain ⟨_,_,rfl⟩ := anchor_head hlex; rfl))
      subst c
      have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
      rw [had] at hd
      obtain ⟨hc,hr,hreal'⟩ := native_anchor_span hcorr hpk hlex hd
      exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.anchor hlex) hn hsig) hrest hc (.nil _) hr hreal' ((content_stack hp hd).trans hsrcstack)
    | alias hlex ht =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '*' from by obtain ⟨_,_,rfl⟩ := alias_head hlex; rfl))
      subst c
      have hd := L4YAML.Tests.Guards.GrammarTapeAlias.native_alias_dispatch hp hs
      rw [had] at hd
      obtain ⟨hc,hr,hreal'⟩ := native_alias_span hcorr hpk hlex hd
      exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.alias hlex ht) hn hsig) hrest hc (.nil _) hr hreal' ((content_stack hp hd).trans hsrcstack)
    | tag hlex ht =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '!' from by obtain ⟨_,_,rfl⟩ := tag_head hlex; rfl))
      subst c
      have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
      rw [had] at hd
      obtain ⟨hc,hr,hreal'⟩ := native_tag_span hcorr hpk hlex ht hd
      exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.tag hlex ht) hn hsig) hrest hc (.nil _) hr hreal' ((content_stack hp hd).trans hsrcstack)
    | plain hlex hctx hg =>
      rename_i ctx
      have hinside : inside ctx=true := hctx.symm.trans hm0
      have hctx' : FlowCtx ctx := by cases ctx <;> simp_all [inside,FlowCtx]
      have hcan : Can true .starter u := by simpa [Need,hm0] using hn
      have hstop : FStop n ctx r := hg hinside
      obtain ⟨hd,hscan,_⟩ := successful_plain_dispatch path hf hp hcorr (.inr hrole) hreal hcan hlex hctx' hmarker hs
      rcases hctx' with rfl|rfl
      · obtain ⟨landed,content,hc,hw,htoks⟩ := scan_plain_original_success p t hpf hcorr hlex hstop hfree hscan
        have hout : nativeRole t=.yaml := role_after_push htoks (by simp)
        have hreal' : LastTokenReal t.tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
        exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.plain hlex hctx hg) hn hsig) hrest hc hw hout hreal' ((content_stack hp hd).trans hsrcstack)
      · obtain ⟨u',landed,hw,hd',hc,hout,hreal'⟩ := native_flow_key_plain hpf hcorr hpk hlex hstop (fun _ => hmarker)
        rw [hd] at hd'; cases hd'
        exact finish path hf hs hi hq (source_suffix path hp hcorr) (.neutral (.plain hlex hctx hg) hn hsig) hrest hc hw hout hreal' ((content_stack hp hd).trans hsrcstack)

/-- No scanner alias refusal is possible at a reached flow cut whose
remaining original events are well formed in the covered source journal. -/
lemma flow_alias_guard {i : String} {s p : ScannerState} {f : SurfPos}
    {env : Env} {ev : List Event}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (ht : JournalLayout i s f ev) (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (hwf : WellFormedFrom env ev) (ha : AnchorsCovered env s) :
    (adOf p).definedAnchors.any (· == nativeName (adOf p))=true := by
  obtain ⟨n,q0,u,w,hi,hq0,hsub,hw,hrole,hreal,ht⟩ := ht
  have hne := native_nonempty path hf
  rcases next ht hq0 with ⟨he,_,_,_⟩|⟨r,k,v,now,later,hq,hev,hfrag,hrest⟩
  · exact (hne he).elim
  have halign : skipSep q0=skipSep (surf i s) := gstar_sswhite_skip hw
  obtain ⟨hcorr,hbyte⟩ := source_landing path halign hp (by decide)
  generalize hqe : skipSep q0=q at hq hfrag hcorr hbyte halign
  generalize hsrcstack : s.flowStack.toList.reverse=stack at hfrag
  cases hfrag with
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp at hbyte
  | neutral h _ hn =>
    cases h with
    | sep _ => exact (hn rfl).elim
    | plain h _ _ =>
      obtain ⟨_,hfirst,_⟩ := plain_steps h
      cases hfirst with
      | nonIndicator ch rest col _ hi =>
        simp at hbyte; subst ch; exact (hi (by decide)).elim
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hbyte
    | quotedSingle h _ _ | quotedDouble h _ =>
      cases h
      rename_i hl _ _
      cases hl
      simp at hbyte
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte
    | question h _ | colon h _ | gluedColon h | comma h => cases h; simp at hbyte
    | alias h _ =>
      have hcp := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
      have hname := (name_alias_event hcp h).1
      rw [hev,hname] at hwf
      exact alias_guard_of_covered_source hp hcorr ⟨h,hname.symm⟩ hwf ha


end L4YAML.Tests.Guards.GrammarJournalNativeFlow
