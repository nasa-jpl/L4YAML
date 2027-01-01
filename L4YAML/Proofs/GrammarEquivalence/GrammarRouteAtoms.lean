module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoute

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution

open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarBlockScalarSuccess
open L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal

open L4YAML.Tests.Guards.GrammarOuterTrailing

open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarEntryMeasure L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
namespace L4YAML.Tests.Guards.GrammarRoute

lemma ready_corr {i : String} {t : ScannerState} {r : SurfPos}
    (path : ScanPrefix i t) (hc : ScannerSurfCorr t r) (hp : 0<r.col) : Ready i t r := by
  right
  rw [surf_of_corr (prefix_input path) hc,←hc.col_eq]; omega

lemma ready_content {i : String} {s p t : ScannerState} {q r : SurfPos} {A : Warrant} {c : Char}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) (hr : ScannerSurfCorr t r)
    (h1 : c≠'-') (h2 : c≠'.') : AtBoundary i t A r ∧ Clean t r ∧ Ready i t r := by
  refine ⟨run_content_boundary path h hp hs hd hr,clean_corr hr,?_⟩
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq s p c hp
  rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_arm_or_col (ad_noflow (native_outside h.depth hp))
    hpk (fun _ => nonmarker_head hpk h1 h2) hd hr with ha|hc
  · exact .inl ha.1
  · exact ready_corr (.step path hs) hr hc

lemma ready_simple {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ho : SimpleOrdinary q r)
    (hs : scanNextToken s=.ok (some t)) : AtBoundary i t A r ∧ Clean t r ∧ Ready i t r := by
  obtain ⟨p,c,hp,hc,hhead⟩ := productive_native_landing path h (.ordinary ho.source) hs
  cases ho with
  | tag hg hstop =>
    have he : c='!' := by obtain ⟨_,_,rfl⟩ := tag_head hg; simpa using hhead.symm
    subst c
    have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
    have hpk : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact preprocess_peek_eq s p '!' hp
    exact ready_content path h hp hs hd (native_tag_span (ad_corr hc) hpk hg hstop hd).1 (by decide) (by decide)
  | anchor hg =>
    have he : c='&' := by obtain ⟨_,_,rfl⟩ := anchor_head hg; simpa using hhead.symm
    subst c
    have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
    have hpk : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact preprocess_peek_eq s p '&' hp
    exact ready_content path h hp hs hd (native_anchor_span (ad_corr hc) hpk hg hd).1 (by decide) (by decide)
  | alias hg _ =>
    have he : c='*' := by obtain ⟨_,_,rfl⟩ := alias_head hg; simpa using hhead.symm
    subst c
    have hd := L4YAML.Tests.Guards.GrammarTapeAlias.native_alias_dispatch hp hs
    have hpk : (adOf p).peek?=some '*' := by rw [adOf_peek]; exact preprocess_peek_eq s p '*' hp
    exact ready_content path h hp hs hd (native_alias_span (ad_corr hc) hpk hg hd).1 (by decide) (by decide)
  | singleQuote hg hstop _ =>
    have hq : q.chars.head?=some '\'' := by cases hg; cases ‹GLit '\'' q _›; rfl
    have he := Option.some.inj (hhead.symm.trans hq); subst c
    have hd := successful_quote_dispatch hp (.inr rfl) hs
    have hpk : (adOf p).peek?=some '\'' := by rw [adOf_peek]; exact preprocess_peek_eq s p '\'' hp
    exact ready_content path h hp hs hd (dispatch_quote_span (ad_corr hc) hpk (.single hg hstop) hd).1 (by decide) (by decide)
  | doubleQuote hg _ =>
    have hq : q.chars.head?=some '"' := by cases hg; cases ‹GLit '"' q _›; rfl
    have he := Option.some.inj (hhead.symm.trans hq); subst c
    have hd := successful_quote_dispatch hp (.inl rfl) hs
    have hpk : (adOf p).peek?=some '"' := by rw [adOf_peek]; exact preprocess_peek_eq s p '"' hp
    exact ready_content path h hp hs hd (dispatch_quote_span (ad_corr hc) hpk (.double hg) hd).1 (by decide) (by decide)


lemma ready_collection {i : String} {s z : ScannerState} {A : Warrant} {b e r : SurfPos}
    (route : Route i s z) (h : CollectionCut i s r) (he : NativeEnv i s A)
    (doc : DocumentWindow i b e) (hi : (skipSep (surf i s)).chars.length<b.chars.length)
    (hend : e.chars.length≤r.chars.length) :
    Arrive i z b A r .ready := by
  obtain ⟨path,rest,stop,bad⟩ := route
  induction rest with
  | nil => exact (stop ⟨_,_,_,doc,hi,hend,h⟩).elim
  | cons hs hr ih =>
    have ht := advance_body_inside path (.inr hi) hs
    rcases step_collection path h he doc hi hend hs with hb | ⟨hc,henv⟩
    · have hc := collection_close_corr path h doc hi hend hs hb.depth
      have hcol : 0<r.col := by cases h with
        | seq hl _ | map hl _ => cases hl; simp
      exact ⟨_,⟨.step path hs,hr,stop,bad⟩,.inr ht,hb,clean_corr hc,ready_corr (.step path hs) hc hcol⟩
    · exact ih hc henv ht (.step path hs) stop bad

lemma Run.ordinary {A : Warrant} {q r : SurfPos} (h : Ordinary q r) : LocalPlan A q r := by
  refine ⟨ordinary_suffix h,?_⟩
  intro i s z b e rt doc pos hb gate _ _ _ hend
  obtain ⟨_,hs,ht⟩ := rt.next hb.depth (.source doc pos hend hb (.ordinary h) (.inr (.inl h))) (gate.gate (productive_sepStop (A:=A) (.ordinary h)))
  have hi := advance_body_inside rt.path pos hs
  rcases ordinary_cases h with h|h
  · exact ⟨_,ht,.inr hi,ready_simple rt.path hb h hs⟩
  · obtain ⟨hcut,he⟩ := enter_collection rt.path hb h hs
    exact ready_collection ht hcut he doc hi hend

lemma Run.dash {A : Warrant} {q r : SurfPos}
    (hl : GLit '-' q r) (hb : blankHead r.chars=true) :
    Run A (add A (.sequence q)) q r .entry .armed := by
  refine ⟨glit_suffix hl,?_⟩
  intro i s z b e rt doc pos h gate _ _ hm hend
  have path := rt.path
  obtain ⟨t,hs,ht⟩ := rt.next h.depth (.source doc pos hend h (.dash hl hb) (.inr (.inr (.inr (by cases hl; simp))))) (gate.gate (productive_sepStop (A:=A) (.dash hl hb)))
  refine ⟨_,ht,advance_body path pos hs,?_⟩
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path h (.dash hl hb) hs
  have hq : q.chars='-'::r.chars := by cases hl; rfl
  have he : c='-' := by rw [hq] at hh; exact Option.some.inj hh.symm
  subst c
  have hpk : (adOf p).peek?=some '-' := by rw [adOf_peek]; exact preprocess_peek_eq s p '-' hp
  obtain ⟨_,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanBlockEntry_prod _ _ (ad_corr hc) hpk _ (dispatch_dash h.depth hp hs hc hq hb)
  rw [glit_det hl' hl] at hr
  exact ⟨run_dash_atom path h hp hs hc hl (dispatch_dash h.depth hp hs hc hq hb), clean_corr hr, scanBlockEntry_simpleKeyAllowed (dispatch_dash h.depth hp hs hc hq hb),lit_place hm.2 hl⟩

lemma Run.question {A : Warrant} {q r : SurfPos}
    (hl : GLit '?' q r) (hb : BlockQuestionAt r) :
    Run A (add A (.explicitKey q)) q r .entry .armed := by
  refine ⟨glit_suffix hl,?_⟩
  intro i s z b e rt doc pos h gate _ _ hm hend
  have path := rt.path
  obtain ⟨t,hs,ht⟩ := rt.next h.depth (.source doc pos hend h (.question hl hb) (.inr (.inr (.inr (by cases hl; simp))))) (gate.gate (productive_sepStop (A:=A) (.question hl hb)))
  refine ⟨_,ht,advance_body path pos hs,?_⟩
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path h (.question hl hb) hs
  have hq : q.chars='?'::r.chars := by cases hl; rfl
  have he : c='?' := by rw [hq] at hh; exact Option.some.inj hh.symm
  subst c
  have hblank : blankHead r.chars=true := by cases hl; exact blankBool_head hb.2
  have hpk : (adOf p).peek?=some '?' := by rw [adOf_peek]; exact preprocess_peek_eq s p '?' hp
  obtain ⟨_,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanKey_prod _ _ (ad_corr hc) hpk _ (dispatch_question h.depth hp hs hc hq hblank)
  rw [glit_det hl' hl] at hr
  exact ⟨run_question_atom path h hp hs hc hl (dispatch_question h.depth hp hs hc hq hblank), clean_corr hr, scanKey_simpleKeyAllowed (dispatch_question h.depth hp hs hc hq hblank),lit_place hm.2 hl⟩

lemma Run.literal {A : Warrant} {o : Owner} {q r : SurfPos}
    (ha : A o) (hc : Custody o q)
    (hg : SCLLiteral o.floor q r) (hsrc : BlockScalarEnd (SCLLiteral o.floor) o.floor q r)
    :
    LocalPlan A q r := by
  refine ⟨sclLiteral_suffix hg,?_⟩
  intro i s z b e rt doc pos h gate _ _ _ hend
  have path := rt.path
  obtain ⟨t,hs,ht⟩ := rt.next h.depth (.source doc pos hend h (.literal ha hc hg hsrc) (.inr (.inr (.inr (by cases hg; simp))))) (gate.gate (productive_sepStop (A:=A) (.literal ha hc hg hsrc)))
  refine ⟨_,ht,advance_body path pos hs,?_⟩
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path h (.literal ha hc hg hsrc) hs
  have hq : q.chars.head?=some '|' := by cases hg; rfl
  have he : c='|' := Option.some.inj (hh.symm.trans hq)
  subst c
  refine ⟨run_scalar_atom path h ha hc hsrc hcorr hp hs (.inl rfl) (scalar_dispatch h.depth hp hs (.inl rfl)),Gate.clean ?_ _,Or.inl ?_⟩
  · intro hhash
    rcases L4YAML.Proofs.PreprocessProduction.scanBlockScalar_park (L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard (c:='|') (scalar_dispatch h.depth hp hs (.inl rfl))) with hh|hh
    · exact .inl hh
    · exact (hh hhash).elim
  apply L4YAML.Proofs.LineOpenGuard.scanBlockScalar_simpleKeyAllowed
  apply L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard (c:='|')
  exact (scalar_dispatch h.depth hp hs (.inl rfl))

lemma Run.folded {A : Warrant} {o : Owner} {q r : SurfPos}
    (ha : A o) (hc : Custody o q)
    (hg : SCLFolded o.floor q r) (hsrc : BlockScalarEnd (SCLFolded o.floor) o.floor q r)
    :
    LocalPlan A q r := by
  refine ⟨sclFolded_suffix hg,?_⟩
  intro i s z b e rt doc pos h gate _ _ _ hend
  have path := rt.path
  obtain ⟨t,hs,ht⟩ := rt.next h.depth (.source doc pos hend h (.folded ha hc hg hsrc) (.inr (.inr (.inr (by cases hg; simp))))) (gate.gate (productive_sepStop (A:=A) (.folded ha hc hg hsrc)))
  refine ⟨_,ht,advance_body path pos hs,?_⟩
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path h (.folded ha hc hg hsrc) hs
  have hq : q.chars.head?=some '>' := by cases hg; rfl
  have he : c='>' := Option.some.inj (hh.symm.trans hq)
  subst c
  refine ⟨run_scalar_atom path h ha hc hsrc hcorr hp hs (.inr rfl) (scalar_dispatch h.depth hp hs (.inr rfl)),Gate.clean ?_ _,Or.inl ?_⟩
  · intro hhash
    rcases L4YAML.Proofs.PreprocessProduction.scanBlockScalar_park (L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard (c:='>') (scalar_dispatch h.depth hp hs (.inr rfl))) with hh|hh
    · exact .inl hh
    · exact (hh hhash).elim
  apply L4YAML.Proofs.LineOpenGuard.scanBlockScalar_simpleKeyAllowed
  apply L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard (c:='>')
  exact (scalar_dispatch h.depth hp hs (.inr rfl))


lemma direct {A : Warrant} {q r : SurfPos} (hl : GLit ':' q r) (hc : colonAt q=true) :
    Run A (add A (.explicitValue q)) q r .entry .armed ∧ Run A (add A (.emptyValue q)) q r .entry .armed := by
  constructor <;> refine ⟨glit_suffix hl,?_⟩
  all_goals
    intro i s z b e rt doc pos hb gate _ _ hm hend
    have fresh := Entry.fresh hm.1 rt.path ((skipSep_stop (lit_sepStop hl (by decide))).symm.trans hb.aligned) (by cases hl; simp)
    obtain ⟨_,hs,ht⟩ := rt.next hb.depth (.source doc pos hend hb (.explicitColon hl hc) (.inl ⟨hm.2,key_line (.fresh rfl fresh) hb.depth (.refl _),StreamAdjacent.fresh fresh hb.depth (skipSep_stop (lit_sepStop hl (by decide)))⟩)) (gate.gate (productive_sepStop (A:=A) (.explicitColon hl hc)))
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt rt.path hb hl hc hs
    have hh := run_effective_direct_colon rt.path hb hp hs hcorr hl hd (Entry.direct hm.1 rt.path hb hl hp hcorr)
    refine ⟨_,ht,advance_body rt.path pos hs,?_,clean_colon hcorr hl hd,scanValue_simpleKeyAllowed hd,lit_place hm.2 hl⟩
    first | exact hh.1 | exact hh.2

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarDocumentEndCut (plain_multi_strict)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay
lemma plain_ready {i : String} {s p t : ScannerState}
    {o : Owner} {q r e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) (hcorr : ScannerSurfCorr p q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hg : SNsPlainMultiLine o.floor .flowOut q r)
    (hcomment : SSLComments r e) (hfollow : OwnerFollow o.floor e)
    (hfree : SForbiddenFree q r) (hd : scanPlainScalar (adOf p)=.ok t) :
    Clean t r ∧ Ready i t r := by
  have hsub := snsPlainMultiLine_suffix hg
  obtain ⟨hf,hz⟩ := prepared_floor_at_custody hw hc he hcorr hp
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  have hadcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hdoc : (adOf p).col=0 → atDocumentBoundary (adOf p)=false :=
    fun _ => boundary_false hadcorr (forbidden_head hfree (plain_multi_strict hg))
  have hfloor : (o.floor:Int)>(adOf p).currentIndent := by
    unfold NativeFloor at hf
    omega
  have hci : (max 0 ((adOf p).currentIndent+1)).toNat≤o.floor := by exact Nat.le_of_eq hf
  cases hg with
  | mk _ first hfirst hnext =>
    have hfirstcol := block_first_line_col hfirst
    have hlastcol : 1≤r.col := plain_next_col hnext hfirstcol
    obtain ⟨w,b,hwhite,hstop,hstrict⟩ := comments_plain_end hcomment hlastcol hfollow
    obtain ⟨pre,hpre⟩ := snsPlainOneLine_suffix hfirst
    have hlen := L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_one_strict hfirst
    have hfree' : SForbiddenFree _ r := hfree.restrict hpre.symm (by intro hz; omega)
    have hnext' := block_nextLines_exact (by rfl : GrammarBlockPlainSource.BlockCtx .flowOut) hnext hfirstcol hfree'
    obtain ⟨u,_,hu,hcorr',_⟩ := scan_block_plain_extended (adOf p) hflow hadcorr
      (block_one_line_ok (by rfl) hfirst) hnext' hwhite (extended_source_end hstop hf)
      hstrict hdoc hfloor hci
    rw [hd] at hu
    cases hu
    have htot := span_total (GrammarBlockKeySource.star hwhite (fun _ _ => GrammarBlockKeySource.white))
    refine ⟨clean_white path hp hs hcorr hsub hcorr' hwhite,?_⟩
    right
    rw [surf_of_corr (prefix_input (.step path hs)) hcorr',←hcorr'.col_eq,←htot]
    omega


open L4YAML.Tests.Guards.GrammarLicensedKeyProgram
abbrev StartPlan (A : Warrant) (q r : SurfPos) := Run A A q r .start .ready

lemma start_run {A : Warrant} {q r : SurfPos} (h : LocalPlan A q r) : StartPlan A q r :=
  ⟨h.sub,fun route doc pos hb gate base sub hm => h.go route doc pos hb gate base sub hm.1⟩

lemma armStart {A : Warrant} {q r : SurfPos} (h : StartPlan A q r) : Run A A q r .armed .ready :=
  ⟨h.sub,fun route doc pos hb gate base sub hm =>
    h.go route doc pos hb gate base sub ⟨.inl hm.1,StreamAdjacent.armed hm.1⟩⟩

lemma Run.property {A : Warrant} {q r : SurfPos} (h : SimpleOrdinary q r) (hprop : Property q) :
    Run A A q r .ready .start := by
  refine ⟨ordinary_suffix h.source,?_⟩
  intro i s z b e rt doc pos hb gate _ _ _ hend
  obtain ⟨_,hs,ht⟩ := rt.next hb.depth (.source doc pos hend hb (.ordinary h.source) (.inr (.inl h.source)))
    (gate.gate (productive_sepStop (A:=A) (.ordinary h.source)))
  obtain ⟨ha,hc,hr⟩ := ready_simple rt.path hb h hs
  exact ⟨_,ht,.inr (advance_body_inside rt.path pos hs),ha,hc,hr,StreamAdjacent.property_step rt.path hb h.source hs hprop⟩

lemma Run.nodePlain {A : Warrant} {o : Owner} {q r f : SurfPos} (ha : A o) (hc : Custody o q)
    (hg : SNsPlainMultiLine o.floor .flowOut q r) (hcomment : SSLComments r f)
    (hfollow : OwnerFollow o.floor f) : StartPlan A q r := by
  refine ⟨snsPlainMultiLine_suffix hg,?_⟩
  intro i s z b e rt doc pos hb gate _ _ hm hend
  obtain ⟨_,hs,ht⟩ := rt.next hb.depth (.source doc pos hend hb (.nodePlain ha hc hg hcomment hfollow) (.inr (.inr (.inl ⟨⟨_,hg⟩,hm.2⟩)))) (gate.gate (productive_sepStop (A:=A) (.nodePlain ha hc hg hcomment hfollow)))
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing rt.path hb (.nodePlain ha hc hg hcomment hfollow) hs
  have hq := (skipSep_stop (plain_multi_sepStop hg)).symm.trans hb.aligned
  have hfree := body_free rt.path doc pos hp hcorr hq (plain_multi_strict hg) hend
  have hd := actual_plain_scan hb.depth hp hs hcorr (n:=o.floor) (ctx:=.flowOut) hg hfree
  exact ⟨_,ht,advance_body rt.path pos hs,run_actual_node_plain rt.path hb ha hc hg hcomment hfollow hfree hs,
    plain_ready rt.path (hb.env o ha) hc hb.aligned hcorr hp hs hg hcomment hfollow hfree hd⟩

end L4YAML.Tests.Guards.GrammarRoute
