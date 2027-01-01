module
public import L4YAML.Proofs.GrammarEquivalence.GrammarHashReady
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalNative
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedKeyExec
public import L4YAML.Proofs.GrammarEquivalence.GrammarAtomicBoundary

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StructureProduction
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarNormalizedFold L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarHashReceipts

lemma hash_blank {q : SurfPos} (h : blankHead q.chars=true) : HashBoundary q := by
  right; intro hh
  rw [block_blank_eq,hh] at h
  cases h

lemma hash_dash {p t : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (hl : GLit '-' q r) (hb : blankHead r.chars=true) (hd : scanBlockEntry p=.ok t) : HashReady t := by
  have hp : p.peek?=some '-' := by rw [peek_eq_head_of_corr hc]; cases hl; rfl
  obtain ⟨rr,hl',hr⟩ := scanBlockEntry_prod _ _ hc hp _ hd
  have he := glit_det hl' hl; subst rr
  exact from_boundary hr (hash_blank hb)

lemma hash_question {p t : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (hl : GLit '?' q r) (hb : blankHead r.chars=true) (hd : scanKey p=.ok t) : HashReady t := by
  have hp : p.peek?=some '?' := by rw [peek_eq_head_of_corr hc]; cases hl; rfl
  obtain ⟨rr,hl',hr⟩ := scanKey_prod _ _ hc hp _ hd
  have he := glit_det hl' hl; subst rr
  exact from_boundary hr (hash_blank hb)

lemma hash_colon {p t : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (hl : GLit ':' q r) (hb : colonAt q=true) (hd : scanValue p=.ok t) : HashReady t := by
  have hp : p.peek?=some ':' := by rw [peek_eq_head_of_corr hc]; cases hl; rfl
  obtain ⟨rr,hl',hr⟩ := scanValue_prod _ _ hc hp _ hd
  have he := glit_det hl' hl; subst rr
  exact from_boundary hr (hash_blank (colon_literal_blank hl hb))

lemma hash_scalar {p t : ScannerState} {c : Char} (hc : c='|' ∨ c='>')
    (hd : scanNextToken_dispatchContent p c=.ok t) : HashReady t := by
  have hs := L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_scan p hc hd
  rcases L4YAML.Proofs.PreprocessProduction.scanBlockScalar_park hs with h|h
  · exact fun _ => .inl h
  · exact fun he => (h he).elim

lemma hash_simple {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (ho : SimpleOrdinary q r)
    (hs : scanNextToken s=.ok (some t)) (hbound : HashBoundary r) : HashReady t := by
  obtain ⟨_,_,_,_,_,hc,_,_⟩ := simple_ordinary_receipt path hb ho hs
  exact from_boundary hc hbound

lemma hash_key_plain {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hg : SNsPlainOneLine .blockKey q r) (hk : KeyFollow r)
    (hfree : SForbiddenFree q r) (hs : scanNextToken s=.ok (some t)) : HashReady t := by
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path h (.keyPlain hg hk) hs
  obtain ⟨d,he,hd,hscan,hpipe,hfold⟩ := actual_plain_receipt h.depth hp hs hc (n:=0) (ctx:=.blockKey) hg hfree
  subst d
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  obtain ⟨land,hw,hct⟩ := exact_plain_endpoint hflow (ad_corr hc) hfree (plain_one_strict hg) hscan (.key hg hk)
  obtain ⟨pre,hpre,_⟩ := hc.input_prefix
  have hinput : p.input=t.input := by rw [(L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path),prefix_input (.step path hs)]
  have hsub : q.chars <:+ t.input.toList := ⟨pre,by rw [←hinput,hpre]⟩
  exact from_borrowed hct ((snsPlainOneLine_suffix hg).trans hsub) hw (hash_keyFollow hk)

lemma hash_node_plain {i : String} {s p t : ScannerState}
    {o : Owner} {q r e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) (hcorr : ScannerSurfCorr p q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hg : SNsPlainMultiLine o.floor .flowOut q r)
    (hcomment : SSLComments r e) (hfollow : OwnerFollow o.floor e)
    (hfree : SForbiddenFree q r) (hd : scanPlainScalar (adOf p)=.ok t) :
    HashReady t := by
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
  obtain ⟨pre0,hpre0,_⟩ := hcorr.input_prefix
  have hinput : p.input=t.input := by rw [(L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path),prefix_input (.step path hs)]
  have hsub : q.chars <:+ t.input.toList := ⟨pre0,by rw [←hinput,hpre0]⟩
  have hsub' := (snsPlainMultiLine_suffix hg).trans hsub
  cases hg with
  | mk _ first hfirst hnext =>
    have hfirstcol := block_first_line_col hfirst
    have hlastcol : 1≤r.col := plain_next_col hnext hfirstcol
    obtain ⟨w,b,hwhite,hstop,hstrict⟩ := comments_plain_end hcomment hlastcol hfollow
    obtain ⟨pre,hpre⟩ := snsPlainOneLine_suffix hfirst
    have hlen := plain_one_strict hfirst
    have hfree' : SForbiddenFree _ r := hfree.restrict hpre.symm (by intro hz; omega)
    have hnext' := block_nextLines_exact (by rfl : GrammarBlockPlainSource.BlockCtx .flowOut) hnext hfirstcol hfree'
    obtain ⟨u,_,hu,hcorr',_⟩ := scan_block_plain_extended (adOf p) hflow hadcorr
      (block_one_line_ok (by rfl) hfirst) hnext' hwhite (extended_source_end hstop hf)
      hstrict hdoc hfloor hci
    rw [hd] at hu
    cases hu
    exact from_borrowed hcorr' hsub' hwhite (hash_comments hcomment)


lemma hash_directive {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SLDirective q r) : HashReady t := by
  obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
  subst d
  obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
  simp at hch; subst c
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hd := directive_step hp hs hpz
  obtain ⟨f,_,hc,he⟩ := scanDirective_prod p _ hcorr (preprocess_peek_eq _ _ _ hp) t hd
  apply from_boundary hc
  right
  rcases he with he|⟨x,cs,he,hbr⟩
  · simp [he]
  · rw [he]; simp only [List.head?_cons,Option.some.injEq]; intro hh; have he := Option.some.inj hh; subst x; exact absurd hbr (by decide)

lemma hash_start {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDirectivesEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : HashReady t := by
  cases hm with | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hmark := marker_start_test hcorr hb
    have hstr : scanNextToken_dispatchStructural p '-'=.ok (some (scanDocumentStart p)) := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hmark,pure,Except.pure]
    have hstep := actual_structural hp hs (by rw [hstr]; simp)
    rw [hstr] at hstep; cases hstep
    obtain ⟨f,hm,hc⟩ := scanDocumentStart_prod p _ hcorr rest rfl rfl
    cases hm
    exact from_boundary hc (hash_blank (blankBool_head hb))

lemma hash_finish {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDocumentEnd q r)
    (hb : r.chars.head?.all isBlankBool=true) : HashReady t := by
  cases hm with | mk rest =>
    obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
    simp at hch; subst c
    have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
    have hcol : p.col=0 := hcorr.col_eq.symm
    have hmark := marker_finish_test hcorr hb
    have hnot : atDocumentStart p=false := by simp [atDocumentStart,peekAt_of_corr hcorr]
    have hstr : scanNextToken_dispatchStructural p '.'≠.ok none := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hmark,hnot,bind,Except.bind,pure,Except.pure]
      split <;> simp
    have hr := actual_structural hp hs hstr
    have hd : scanDocumentEnd p=.ok t := by
      simp [scanNextToken_dispatchStructural,hf,hcol,hmark,hnot,bind,Except.bind,pure,Except.pure] at hr
      split at hr <;> simp_all
    obtain ⟨f,hm,hc⟩ := scanDocumentEnd_prod p _ hcorr rest rfl rfl t hd
    cases hm
    exact from_boundary hc (hash_blank (blankBool_head hb))

lemma hash_seed (i : String) : HashReady (scanSeed i) := by
  have h : (scanSeed i).col=0 := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM,ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  exact fun _ => .inl h
end L4YAML.Tests.Guards.GrammarHashReceipts
