module
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainSuccessfulFold

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScalarCoupling L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.FlowPlainSuccessfulStop
open L4YAML.Tests.Guards.FlowPlainSuccessfulFold
namespace L4YAML.Tests.Guards.FlowPlainSuccessfulSpan

/-- Induction along original continuation lines: actual success cannot have
halted early on a real source continuation, nor passed the source terminal.
All scanner floor checks remain in native code, not in the induction invariant. -/
lemma successful_next_lines {n : Nat} {sp sp' : SurfPos}
    (hnext : GStar (ExactNextLine n) sp sp') (hstop : FStop n .flowIn sp') :
    ∀ (sc : ScannerState) (content : String) (ci fuel ie : Nat),
      ScannerSurfCorr sc sp → sc.inputEnd=ie → sp.col>0 → sp.chars.length<fuel →
      ∀ {result}, collectPlainScalarLoop sc content "" fuel true ci ie=.ok result →
        ∃ p, ScannerSurfCorr result.state p ∧ GStar SSWhite sp' p ∧
          Keeps sc result.state ∧ content.length≤result.content.length := by
  induction hnext with
  | nil s =>
    intro sc content ci fuel ie hcorr hie hcol hfuel result hactual
    rw [←hie] at hactual
    obtain ⟨p,hcr,hw,hk,he⟩ := source_terminal_success hstop hcol sc hcorr fuel ci content hfuel hactual
    exact ⟨p,hcr,hw,hk,by simp [he]⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc content ci fuel ie hcorr hie hcol hfuel result hactual
    obtain ⟨_,s_ws,t₁,t₂,t₃,t₄,hws,hb,hblank,hpre,hhash,hdoc,hch,hent⟩ := hstep
    obtain ⟨scw,spaces',kw,heqw,hcw,hkw,hlw,_⟩ :=
      collectPlainScalarLoop_whites hws sc content "" true ci ie hcorr hcol
    have hl₁ := hb.length_lt
    have hl₂ := GStar_SLEmptyOk_length hblank
    have hl₃ := L4YAML.Proofs.Acceptance.flowLinePrefix_length hpre
    obtain ⟨hl₄,hcol₄⟩ := hch.len_col
    rw [show fuel=(fuel-kw-1+1)+kw by omega,heqw] at hactual
    obtain ⟨folded,s',inner,hc',hk',hrec,hresult⟩ := invert_successful_fold hcw hb hblank hpre hch hhash hactual
    obtain ⟨c,heqc,hcc,hkc⟩ := collectPlainScalarLoop_char_step s' _ "" ci ie hch hc'
      (fun _ => boundary_false hc' hdoc) (fun _ => rfl)
    obtain ⟨sc₂,content₂,k₂,heq₂,hc₂,hk₂,hl₅,hcl₂,hlen₂⟩ :=
      collectPlainScalarLoop_entries hent s'.advance _ ci ie hcc (by omega)
    rw [show fuel-kw-1=(fuel-kw-2-k₂+k₂)+1 by omega,heqc,heq₂] at hrec
    obtain ⟨p,hcr,hw,hkr,hlr⟩ := ih hstop sc₂ content₂ ci (fuel-kw-2-k₂) ie hc₂
      (by rw [hk₂.2.1,hkc.2.1,hk'.2.1,hkw.2.1,hie]) (by omega) (by omega) hrec
    have hX : (content ++ folded ++ "" ++ String.singleton c).length =
      (content ++ folded).length + 1 := by simp [String.length_append]
    have hcf : content.length ≤ (content ++ folded).length := by simp [String.length_append]
    rw [hX] at hlen₂
    have hnot : ¬ inner.content.length ≤ (content++folded).length := by omega
    rw [ite_eq_right hnot] at hresult
    subst result
    exact ⟨p,hcr,hw,(((hkw.trans hk').trans hkc).trans hk₂).trans hkr,by omega⟩

lemma scan_plain_source_success {n : Nat} {q m f : SurfPos} (sc t : ScannerState)
    (hflow : sc.inFlow=true) (hcorr : ScannerSurfCorr sc q)
    (hfirst : SNsPlainOneLine .flowIn q m) (hnext : GStar (ExactNextLine n) m f)
    (hstop : FStop n .flowIn f) (hdoc : sc.col=0 → atDocumentBoundary sc=false)
    (hactual : scanPlainScalar sc=.ok t) :
    ∃ p content, ScannerSurfCorr t p ∧ GStar SSWhite f p ∧
      t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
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
  cases hloop : collectPlainScalarLoop sc "" "" ((sc.inputEnd-sc.offset+1)*2) true sc.col sc.inputEnd with
  | error e => simp [scanPlainScalar,hflow,hloop,bind,Except.bind] at hactual
  | ok res =>
    have he : t={res.state.emitAt sc.currentPos (.scalar (trimTrailingWS res.content) .plain) with
      simpleKeyAllowed:=false,needIndentCheck:=false} := by
      simpa [scanPlainScalar,hflow,hloop,bind,Except.bind] using hactual.symm
    subst t
    rw [show (sc.inputEnd-sc.offset+1)*2 =
      (((sc.inputEnd-sc.offset+1)*2-(k₂+1))+k₂)+1 by omega,heq₁,heq₂] at hloop
    obtain ⟨p,hcr,hw,hkr,_⟩ := successful_next_lines hnext hstop sc₂ content₂ sc.col
      ((sc.inputEnd-sc.offset+1)*2-(k₂+1)) sc.inputEnd hc₂
      (hk₁.trans hk₂).2.1 (by omega) (by omega) hloop
    have hk := hk₁.trans (hk₂.trans hkr)
    exact ⟨p,trimTrailingWS res.content,
      corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcr),hw,
      by simp [ScannerState.emitAt,hk.1]⟩

/-- Complete successful lexical preservation for arbitrary original flow-in
plain scalars, including root floor. Initial and continuation native floors
are not premises; actual source marker exclusion remains exact. -/
lemma scan_plain_original_success {n : Nat} {q f : SurfPos} (sc t : ScannerState)
    (hflow : sc.inFlow=true) (hcorr : ScannerSurfCorr sc q)
    (hder : SNsPlain n .flowIn q f) (hstop : FStop n .flowIn f)
    (hfree : SForbiddenFree q f) (hactual : scanPlainScalar sc=.ok t) :
    ∃ p content, ScannerSurfCorr t p ∧ GStar SSWhite f p ∧
      t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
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
    exact scan_plain_source_success sc t hflow hcorr hfirst (nextLines_exact hnext hcol hfree') hstop hdoc hactual

end L4YAML.Tests.Guards.FlowPlainSuccessfulSpan
