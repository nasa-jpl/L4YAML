module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutNativeCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorReplay

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutRole L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutNativeCut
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
namespace L4YAML.Tests.Guards.GrammarLayoutNativeStep

lemma finish {i : String} {s t : ScannerState} {n : Nat} {q r z f : SurfPos}
    {a k : List Bool} {u v w : Role}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hs : scanNextToken s=.ok (some t))
    (hi : s.currentIndent<(n:Int)) (hq : n≤q.col) (hsuffix : q.chars <:+ i.toList)
    (hfrag : Significant n q r a k u v) (ht : Tape n r f k [] v w)
    (hc : ScannerSurfCorr t z) (hw : GStar SSWhite r z)
    (hrole : nativeRole t=v) (hreal : LastTokenReal t.tokens)
    (hstack : t.flowStack.toList.reverse=k) : NativeLayout i t f := by
  have he := significant_edge hfrag
  have hind := scanNextToken_indents_of_inFlow s t hf hs
  have hci : t.currentIndent=s.currentIndent := by unfold ScannerState.currentIndent; rw [hind]
  refine ⟨n,r,v,w,by rwa [hci],he.ge hq,he.suffix.trans hsuffix,?_,hrole,hreal,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hs)) hc]; exact hw
  · rwa [hstack]

lemma source_suffix {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) : q.chars <:+ i.toList := by
  obtain ⟨pre,hpre,_⟩ := hc.input_prefix
  have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  exact ⟨pre,by rw [←hip,hpre]⟩

lemma content_stack {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hd : scanNextToken_dispatchContent p c=.ok t) :
    t.flowStack.toList.reverse=s.flowStack.toList.reverse := by
  rw [L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack _ _ _ hd,
    L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]

lemma piece_step {i : String} {s p t : ScannerState} {n : Nat} {q r f : SurfPos} {c : Char}
    {a k : List Bool} {u v w : Role}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q) (hrole : nativeRole s=u)
    (hreal : LastTokenReal s.tokens) (hfloor : (p.currentIndent:Int)<p.col)
    (hi : s.currentIndent<(n:Int)) (hq : n≤q.col)
    (hfrag : Significant n q r a k u v) (ht : Tape n r f k [] v w)
    (hpiece : Piece c q r a k u v) (hsource : s.flowStack.toList.reverse=a)
    (hmarker : atDocumentBoundary p=false) (hdir : c≠'%') : NativeLayout i t f := by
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
    {u w : Role} {a : List Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hfloor : (p.currentIndent:Int)<p.col) (hi : s.currentIndent<(n:Int)) (hq : n≤q.col)
    (hfrag : Significant n q r a a u .mid)
    (ht : Tape n r f a [] .mid w)
    (hreceipt : IndicatorReceipt p c r a)
    (hchar : c='?' ∨ c=':') (hadj : scanNextToken_checkFlowAdjacency p c=.ok ())
    (hmarker : atDocumentBoundary p=false) : NativeLayout i t f := by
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
lemma step {i : String} {s t : ScannerState} {b e f : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hdoc : DocumentWindow i b e) (hpos : InBody i s b) (hle : e.chars.length≤f.chars.length)
    (hs : scanNextToken s=.ok (some t)) : NativeLayout i t f := by
  obtain ⟨p,c,hp⟩ := L4YAML.Tests.Guards.GrammarNativeSuccessAdvance.successful_preprocess hs
  obtain ⟨_,hfloor⟩ := layout_prepared path hf h hp
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := src
  have hne := native_nonempty path hf
  have hlt := significant_progress hfrag hne
  have hfree := body_free path hdoc hpos hp hcorr halign hlt (Nat.le_trans hle (path_suffix (tape_path hrest)).length_le)
  have hmarker := boundary_false hcorr (forbidden_head hfree hlt)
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

end L4YAML.Tests.Guards.GrammarLayoutNativeStep
