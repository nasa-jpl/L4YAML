module
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentTypedStop
public import L4YAML.Proofs.GrammarEquivalence.GrammarNormalizedFold
public import L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree

@[expose] public section

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScalarCoupling L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.FlowCommentTypedStop
open L4YAML.Tests.Guards.GrammarNormalizedFold
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarFlowCommentNative
namespace L4YAML.Tests.Guards.FlowPlainExactMarker

/-- The exact document-marker exclusion, including the follower. A
column-zero prefix such as '---abc' is not a document marker. -/
def ExactMarkerFree (sp : SurfPos) : Prop :=
  sp.col=0 → ¬ SCForbidden ⟨sp.chars,0⟩

lemma boundary_false {s : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr s sp) (h : ExactMarkerFree sp) : atDocumentBoundary s=false := by
  cases hb : atDocumentBoundary s
  · rfl
  · exfalso
    have hfol : ∀ r : List Char, sp.chars[3]? = r.head? →
        (match s.peekAt? 3 with | none => true | some c => isBlankBool c)=true →
        Surface.isMarkerFollower r := by
      intro r hr h'
      rw [peekAt_of_corr hcorr 3,hr] at h'
      cases r with
      | nil => trivial
      | cons c t => exact (isBlank_iff c).1 h'
    simp only [atDocumentBoundary,Bool.or_eq_true] at hb
    rcases hb with hs | he
    · obtain ⟨rest,hch,hcol⟩ := atDocumentStart_chars s sp hcorr hs
      simp only [atDocumentStart,Bool.and_eq_true] at hs
      apply h hcol
      rw [hch]
      exact .directivesEnd rest (hfol rest (by rw [hch]; cases rest <;> rfl) hs.2)
    · obtain ⟨rest,hch,hcol⟩ := atDocumentEnd_chars s sp hcorr he
      simp only [atDocumentEnd,Bool.and_eq_true] at he
      apply h hcol
      rw [hch]
      exact .documentEnd rest (hfol rest (by rw [hch]; cases rest <;> rfl) he.2)

/-- A strict interior line-start landing in the original forbidden-free span
cannot be a marker. The exact source suffix gives the consumed prefix. -/
lemma marker_free_inside {q a r : SurfPos} (hfree : SForbiddenFree q r)
    (hs : a.chars <:+ q.chars) (hline : Good q.chars a)
    (ha : a.chars.length < q.chars.length) (hr : r.chars.length < a.chars.length) :
    ExactMarkerFree a := by
  intro hc
  obtain ⟨pre,hpre⟩ := hs
  have hne : pre ≠ [] := by
    intro hp
    rw [hp,List.nil_append] at hpre
    simp [hpre] at ha
  have hpos : 0<a.chars.length := by omega
  have hls := hline hc
  rw [←hpre] at hls
  obtain ⟨b,hb,hbr⟩ := lineAt_last hls rfl hpos hne
  apply hfree pre a.chars hpre.symm (by rw [←hpre]; simp only [List.length_append]; omega)
  exact .inr ⟨b,hb,by rcases hbr with rfl|rfl <;> decide⟩

lemma forbidden_head {q r : SurfPos} (hfree : SForbiddenFree q r)
    (hlt : r.chars.length < q.chars.length) : ExactMarkerFree q := by
  intro hq
  exact hfree [] q.chars rfl (by simp; omega) (.inl ⟨rfl,hq⟩)

/-- The native next-line interface with the original exact document rule;
the scanner's previous conservative condition is no longer a premise. -/
inductive ExactNextLine (n : Nat) : SurfPos → SurfPos → Prop where
  | mk (s s_ws s₁ s₂ s₃ s₄ s' : SurfPos) :
      GStar SSWhite s s_ws → SBBreakOk s_ws s₁ →
      GStar (SLEmptyOk n) s₁ s₂ → SFlowLinePrefix n s₂ s₃ →
      s₃.chars.head? ≠ some '#' → ExactMarkerFree s₃ →
      PlainCharOk true false s₃ s₄ → GStar (PlainEntryOk true) s₄ s' →
      ExactNextLine n s s'

lemma nextLine_exact {n : Nat} {q r : SurfPos}
    (h : SSNsPlainNextLine n .flowIn q r) (hfree : SForbiddenFree q r) :
    ExactNextLine n q r := by
  cases h with
  | mk _ ws b e a first hw hb he hpre hch hrest =>
    obtain ⟨ch,tail,col,hpos,hpos',h1,h2,h3⟩ := plainChar_pos hch
    have hstop : SepStop e := by rw [hpos]; exact ⟨h1,h2,h3⟩
    have hne : e.chars≠[] := by rw [hpos]; simp
    obtain ⟨_,hnlf⟩ := prefix_nonempty_nonlf hpre hne hstop
    obtain ⟨b',hb',he'⟩ := normalized_fold_break hb he hnlf
    have hhash : e.chars.head? ≠ some '#' := by rw [hpos]; simp [h3]
    have hwS := gstar_suffix (fun _ _ h => sswhite_suffix h) hw
    have hbS := sbBreak_suffix hb
    have heS := gstar_suffix (fun _ _ h => sLEmpty_suffix h) he
    have hpreS := sFlowLinePrefix_suffix hpre
    have hqS := hbS.trans hwS
    have hqB := heS.trans hqS
    have hqE := hpreS.trans hqB
    have hwslen := hwS.length_le
    have hblen : ws.chars.length < q.chars.length := by cases hb <;> simp_all <;> omega
    have helen := heS.length_le
    have hprelen := hpreS.length_le
    have hrestlen := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hrest).length_le
    have hcharlen : a.chars.length < e.chars.length := by rw [hpos,hpos']; simp
    have hline : Good q.chars e := by
      have hgood := (sbBreak_ls hb) q.chars hwS (by
        apply (gstar_ls sswhite_ls (fun _ _ h => sswhite_suffix h)) hw q.chars (List.suffix_refl _)
        intro _ hlt; omega)
      have hgood' := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) he q.chars hqS hgood
      exact sFlowLinePrefix_ls hpre q.chars hqB hgood'
    have hdoc := marker_free_inside hfree hqE hline (by omega) (by omega)
    exact .mk _ _ _ _ _ _ _ hw hb' he' hpre hhash hdoc (flow_char_ok (Or.inl rfl) hch)
      (flow_entries_ok (Or.inl rfl) hrest (by cases hch <;> simp_all <;> omega))

lemma nextLines_exact {n : Nat} {q r : SurfPos}
    (h : GStar (SSNsPlainNextLine n .flowIn) q r) (hcol : 1≤q.col)
    (hfree : SForbiddenFree q r) : GStar (ExactNextLine n) q r := by
  induction h with
  | nil => exact .nil _
  | cons a b d hh ht ih =>
    have hbcol := steps_col (nextLine_steps hh) hcol
    have htail := gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) ht
    have hshort := L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten hfree htail.length_le
    obtain ⟨pre,hpre⟩ := ssNsPlainNextLine_suffix hh
    have hf : SForbiddenFree b d := hfree.restrict hpre.symm (by intro hz; omega)
    exact .cons _ _ _ (nextLine_exact hh hshort) (ih hbcol hf)

lemma first_line_lt {q r : SurfPos} (h : SNsPlainOneLine .flowIn q r) :
    r.chars.length < q.chars.length := by
  cases h with
  | mk _ a hf hs =>
    have hh := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hs).length_le
    cases hf <;> simp_all <;> omega

lemma source_next_lines_exact {n : Nat} {sp sp' : SurfPos}
    (hnext : GStar (ExactNextLine n) sp sp') (hstop : FStop n .flowIn sp')
    (hend : n≤sp'.col) :
    ∀ (sc : ScannerState) (content : String) (ci fuel ie : Nat),
      ScannerSurfCorr sc sp → sc.inputEnd=ie → (n : Int)>sc.currentIndent →
      sp.col>0 → sp.chars.length<fuel →
      ∃ result p, collectPlainScalarLoop sc content "" fuel true ci ie=.ok result ∧
        ScannerSurfCorr result.state p ∧ GStar SSWhite sp' p ∧
        Keeps sc result.state ∧ content.length≤result.content.length := by
  induction hnext with
  | nil s =>
    intro sc content ci fuel ie hcorr hie hfloor hcol hfuel
    obtain ⟨res,p,hr,hcr,hw,hk,he⟩ := source_terminal hstop hend hcol sc hcorr hfloor fuel ci content hfuel
    rw [hie] at hr
    exact ⟨res,p,hr,hcr,hw,hk,by simp [he]⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc content ci fuel ie hcorr hie hfloor hcol hfuel
    obtain ⟨_, s_ws, t₁, t₂, t₃, t₄, hws, hb, hblank, hpre, hhash, hdoc, hch, hent⟩ := hstep
    obtain ⟨scw, spaces', kw, heqw, hcw, hkw, hlw, _⟩ :=
      collectPlainScalarLoop_whites hws sc content "" true ci ie hcorr hcol
    obtain ⟨hsp, htab, hnb⟩ := hch.landing_ok hhash
    have hl₁ := hb.length_lt
    have hl₂ := GStar_SLEmptyOk_length hblank
    have hl₃ := L4YAML.Proofs.Acceptance.flowLinePrefix_length hpre
    obtain ⟨hl₄, hcol₄⟩ := hch.len_col
    obtain ⟨folded,s',hc',hk',hstepF⟩ :=
      collectPlainScalarLoop_flowFold_step scw content spaces' ci (fuel-kw-1) ie hb hblank hpre hcw
        (by rw [hkw.currentIndent]; exact hfloor) hsp htab hnb hhash
    obtain ⟨c, heqc, hcc, hkc⟩ :=
      collectPlainScalarLoop_char_step s' _ "" ci ie hch hc'
        (fun _ => boundary_false hc' hdoc) (fun _ => rfl)
    obtain ⟨sc₂, content₂, k₂, heq₂, hc₂, hk₂, hl₅, hcl₂, hlen₂⟩ :=
      collectPlainScalarLoop_entries hent s'.advance _ ci ie hcc (by omega)
    obtain ⟨result,p,hloop,hcr,hw,hkr,hlr⟩ :=
      ih hstop hend sc₂ content₂ ci (fuel-kw-2-k₂) ie hc₂
        (by rw [hk₂.2.1,hkc.2.1,hk'.2.1,hkw.2.1,hie])
        (by rw [((hkw.trans hk').trans (hkc.trans hk₂)).currentIndent]; exact hfloor)
        (by omega) (by omega)
    have hX : (content ++ folded ++ "" ++ String.singleton c).length =
        (content ++ folded).length + 1 := by simp [String.length_append]
    have hcf : content.length ≤ (content ++ folded).length := by simp [String.length_append]
    rw [hX] at hlen₂
    refine ⟨result,p,?_,hcr,hw,(((hkw.trans hk').trans hkc).trans hk₂).trans hkr,by omega⟩
    rw [show fuel=(fuel-kw-1+1)+kw by omega,heqw]
    apply hstepF result
    · rw [show fuel-kw-1=(fuel-kw-2-k₂+k₂)+1 by omega,heqc,heq₂]; exact hloop
    · omega

lemma scan_plain_source_exact {n : Nat} {q m f : SurfPos} (sc : ScannerState)
    (hflow : sc.inFlow=true) (hcorr : ScannerSurfCorr sc q)
    (hfirst : SNsPlainOneLine .flowIn q m)
    (hnext : GStar (ExactNextLine n) m f)
    (hstop : FStop n .flowIn f) (hend : n≤f.col)
    (hdoc : sc.col=0 → atDocumentBoundary sc=false)
    (hfloor : (n : Int)>sc.currentIndent) :
    ∃ t p content, scanPlainScalar sc=.ok t ∧ ScannerSurfCorr t p ∧
      GStar SSWhite f p ∧ t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
  have hder := L4YAML.Tests.Guards.GrammarPlainAcceptance.flow_one_line_ok (Or.inl rfl) hfirst
  obtain ⟨s₁,hf,hstar⟩ : ∃ s₁, PlainFirstOk true q s₁ ∧ GStar (PlainEntryOk true) s₁ m :=
    match q,m,hder with
    | _,_,.mk _ s₁ _ hf hstar => ⟨s₁,hf,hstar⟩
  have hfuel := fuel_of_corr hcorr
  obtain ⟨hl₁,hcol₁⟩ := hf.len_col
  obtain ⟨c,heq₁,hc₁,hk₁⟩ := collectPlainScalarLoop_first_step sc
    (inFlow:=true) sc.col sc.inputEnd hf hcorr hdoc
  obtain ⟨sc₂,content₂,k₂,heq₂,hc₂,hk₂,hl₂,hcl₂,_⟩ :=
    collectPlainScalarLoop_entries hstar sc.advance (String.singleton c) sc.col sc.inputEnd hc₁ (by omega)
  obtain ⟨⟨rc,rs,rst,rt⟩,p,hloop₃,hcr,hw,hkr,_⟩ :=
    source_next_lines_exact hnext hstop hend sc₂ content₂ sc.col
      ((sc.inputEnd-sc.offset+1)*2-(k₂+1)) sc.inputEnd hc₂
      (hk₁.trans hk₂).2.1 (by rw [(hk₁.trans hk₂).currentIndent]; exact hfloor)
      (by omega) (by omega)
  simp only at hcr hkr
  have hk := hk₁.trans (hk₂.trans hkr)
  have hloop : collectPlainScalarLoop sc "" "" ((sc.inputEnd-sc.offset+1)*2)
      true sc.col sc.inputEnd = .ok {content:=rc,spaces:=rs,state:=rst,terminated:=rt} := by
    rw [show (sc.inputEnd-sc.offset+1)*2 =
      (((sc.inputEnd-sc.offset+1)*2-(k₂+1))+k₂)+1 by omega,heq₁,heq₂]
    exact hloop₃
  refine ⟨{rst.emitAt sc.currentPos (.scalar (trimTrailingWS rc) .plain) with
      simpleKeyAllowed:=false,needIndentCheck:=false},p,trimTrailingWS rc,?_,
    corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcr),hw,?_⟩
  · unfold scanPlainScalar
    simp only [hflow,ite_true,hloop,bind,Except.bind]
  · simp [ScannerState.emitAt,hk.1]

/-- Full original flow-in plain lexical acceptance, including the root
floor n=0. The actual grammar's forbidden-free span handles document
markers exactly, rather than over-rejecting marker-like plain text. -/
lemma scan_plain_original_exact {n : Nat} {q f : SurfPos} (sc : ScannerState)
    (hflow : sc.inFlow=true) (hcorr : ScannerSurfCorr sc q)
    (hder : SNsPlain n .flowIn q f) (hstop : FStop n .flowIn f)
    (hq : n≤q.col) (hfloor : (n : Int)>sc.currentIndent)
    (hfree : SForbiddenFree q f) :
    ∃ t p content, scanPlainScalar sc=.ok t ∧ ScannerSurfCorr t p ∧
      GStar SSWhite f p ∧ t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
  have hend := L4YAML.Tests.Guards.GrammarFlowLayout.plain_ge hder hq
  change SNsPlainMultiLine n .flowIn q f at hder
  cases hder with
  | mk _ _ hfirst hnext =>
    have hfirstlt := first_line_lt hfirst
    have htail := gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) hnext
    have hlt : f.chars.length < q.chars.length := by have := htail.length_le; omega
    have hdoc : sc.col=0 → atDocumentBoundary sc=false := fun _ => boundary_false hcorr (forbidden_head hfree hlt)
    obtain ⟨first,hf,hs⟩ := oneLine_steps (n:=n) hfirst
    have hcol := steps_col hs (first_col hf)
    obtain ⟨pre,hpre⟩ := snsPlainOneLine_suffix hfirst
    have hfree' := hfree.restrict hpre.symm (by intro hz; omega)
    exact scan_plain_source_exact sc hflow hcorr hfirst
      (nextLines_exact hnext hcol hfree') hstop hend hdoc hfloor

end L4YAML.Tests.Guards.FlowPlainExactMarker
