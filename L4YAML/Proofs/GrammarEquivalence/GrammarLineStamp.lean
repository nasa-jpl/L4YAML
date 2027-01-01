module
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryLineHistory
public import L4YAML.Proofs.GrammarEquivalence.StreamStamp
public import L4YAML.Proofs.GrammarEquivalence.StreamMarker

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarEntryLineHistory L4YAML.Tests.Guards.GrammarEntryTab
namespace L4YAML.Tests.Guards.GrammarLineStamp

/-- Every line-origin entry is free of a remembered implicit colon on that
line. The timestamp has a native producer, and the source proves that
the entire prefix of this entry is indentation, not earlier content. -/
lemma line_entry_no_implicit_stamp {i : String} {s p : ScannerState} {A : Warrant}
    {a q : SurfPos} {n : Nat} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hsrc : a.chars<:+i.toList) (hline : AtLine a) (hind : SIndent n a q)
    (hq : q.chars≠[]) : (adOf p).implicitValueLine≠some (adOf p).line := by
  intro hstamp
  have hpre := preprocess_preserves_implicitValueLine s p c hp
  have hfield : (adOf p).implicitValueLine=s.implicitValueLine := by unfold adOf; split <;> exact hpre
  have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  rw [hfield,hpl] at hstamp
  obtain ⟨u,v,t,hu,hv,ht,hd,hwrite,hvl,hlen⟩ :=
    L4YAML.Tests.Guards.StreamStamp.origin path hstamp
  obtain ⟨x,hcx⟩ := corr_of_prefix hu
  obtain ⟨y,hcy,hy⟩ := land_skip hcx hv
  have hhead : y.chars.head?=some ':' := (peek_eq_head_of_corr hcy).symm.trans
    (preprocess_peek_eq u v ':' hv)
  have hyStop : SepStop y := by
    obtain ⟨cs,col⟩ := y
    cases cs with
    | nil => simp at hhead
    | cons d tl => simp at hhead; subst d; simp [SepStop]
  have hyLen : q.chars.length<y.chars.length := by
    rw [←hb.aligned,skipSep_stop hstop,surf_of_corr (prefix_input hu) hcx,hy,skipSep_stop hyStop] at hlen
    exact hlen
  have hvi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hv).trans (prefix_input hu)
  have hpi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  have hvline : (adOf v).line=v.line := by unfold adOf; split <;> rfl
  rw [hvline] at hvl
  exact line_entry_no_earlier_content hcy hc hvi hpi hvl.symm hsrc hline hind hyLen hq hhead
    (by decide) (by decide)


open L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.StructureProduction
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.StaleCursorFloor L4YAML.Proofs.ColFloor

/-- A fresh source line cannot inherit a document-start marker from
earlier content on that same line. -/
lemma line_entry_no_doc_marker {i : String} {s p : ScannerState} {A : Warrant}
    {a q : SurfPos} {n : Nat} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hsrc : a.chars<:+i.toList) (hline : AtLine a) (hind : SIndent n a q)
    (hq : q.chars≠[]) : (adOf p).docStartLine≠some (adOf p).line := by
  intro hstamp
  have hpre := L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine s p c hp
  have hfield : (adOf p).docStartLine=s.docStartLine := by unfold adOf; split <;> exact hpre
  have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  rw [hfield,hpl] at hstamp
  obtain ⟨u,x,hcx,hui,hm,hl,hlen⟩ := L4YAML.Tests.Guards.StreamMarker.origin path hstamp
  have hxLen : q.chars.length<x.chars.length := by
    rw [←hb.aligned,skipSep_stop hstop] at hlen
    exact hlen
  have hpi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  obtain ⟨_,hx,_⟩ := atDocumentStart_chars u x hcx hm
  have hhead : x.chars.head?=some '-' := by rw [hx]; rfl
  exact line_entry_no_earlier_content hcx hc hui hpi hl.symm hsrc hline hind hxLen hq hhead
    (by decide) (by decide)

/-- A compact entry consumes only literal source indentation after its
owner. Equal productive landings imply the actual cursor is still the
successful owner marker's state. -/
lemma compact_entry_receipt {i : String} {s : ScannerState} {A : Warrant} {o : Owner}
    {a q : SurfPos} {n : Nat}
    (hb : AtBoundary i s A q) (ha : A o) (hstart : OwnerStart o a)
    (hi : SIndent n a q) : OwnerReceipt i s o := by
  obtain ⟨b,u,hob,hpath,hseg,hz,hf,hland,hrec⟩ := hb.env _ ha
  have he : a=b := owner_start_unique hstart hob
  subst b
  have hsame := hland.symm.trans ((sindent_skip hi).trans hb.aligned)
  have heq := segment_same_landing_eq hpath hseg hsame
  exact heq ▸ hrec

lemma compact_marker_corr {i : String} {s : ScannerState} {o : Owner} {a : SurfPos}
    (h : OwnerReceipt i s o) (hs : OwnerStart o a) (hn : CompactOwner o) :
    ScannerSurfCorr s a := by
  cases h with
  | root => cases hn
  | sequence path hp hstep hc hz hd =>
    rename_i p0
    cases hs with
    | sequence hl =>
      have hpk : (adOf p0).peek?=some '-' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨r,hl',hr⟩ := scanBlockEntry_prod _ _ (L4YAML.Tests.Guards.GrammarLicensedDispatch.ad_corr hc) hpk _ hd
      rw [←glit_det hl' hl]
      exact hr
  | explicitKey path hp hstep hc hz hd =>
    rename_i p0
    cases hs with
    | explicitKey hl =>
      have hpk : (adOf p0).peek?=some '?' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨r,hl',hr⟩ := scanKey_prod _ _ (L4YAML.Tests.Guards.GrammarLicensedDispatch.ad_corr hc) hpk _ hd
      rw [←glit_det hl' hl]
      exact hr
  | explicitValue path hp hstep hc hz hd =>
    rename_i p0
    cases hs with
    | explicitValue hl =>
      have hpk : (adOf p0).peek?=some ':' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨r,hl',hr⟩ := scanValue_prod _ _ (L4YAML.Tests.Guards.GrammarLicensedDispatch.ad_corr hc) hpk _ hd
      rw [←glit_det hl' hl]
      exact hr
  | implicitValue => cases hn
  | emptyValue => cases hn

lemma indent_same_line {s p : ScannerState} {a q : SurfPos} {n : Nat}
    (hs : ScannerSurfCorr s a) (hp : ScannerSurfCorr p q)
    (hin : p.input=s.input) (hi : SIndent n a q) : p.line=s.line := by
  obtain ⟨pre,hpre,_⟩ := hs.input_prefix
  have hin' : p.input.toList=(pre++List.replicate n ' ')++q.chars := by
    rw [hin,hpre,indent_chars hi,List.append_assoc]
  have h1 := (hs.line_col pre hpre).2.2.2.1
  have h2 := (hp.line_col _ hin').2.2.2.1
  rw [lineBreaks_append_noBreak pre _ (by simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool])] at h2
  omega

lemma compact_dq_no_stamp {i : String} {t : ScannerState} {o : Owner} (hr : OwnerReceipt i t o)
    (ho : (∃ q, o=.sequence q) ∨ ∃ q, o=.explicitKey q) :
    t.implicitValueLine≠some t.line := by
  rcases ho with ⟨q,rfl⟩|⟨q,rfl⟩
  · cases hr with
    | sequence path hp hs hc hz hd =>
      rename_i p0
      have hnf : (adOf p0).inFlow=false := by
        unfold ScannerState.inFlow; rw [adOf_flowLevel,hz]; rfl
      have hh := scanBlockEntry_ok_sameLine_false hd hnf
      have hpk : (adOf p0).peek?=some '-' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      have hl := (scanBlockEntry_line_col hnf hpk hd).1
      rw [StreamStamp.scanBlockEntry_preserves_implicitValueLine _ _ hd,hl]
      intro he; simp [he] at hh
  · cases hr with
    | explicitKey path hp hs hc hz hd =>
      rename_i p0
      have hnf : (adOf p0).inFlow=false := by
        unfold ScannerState.inFlow; rw [adOf_flowLevel,hz]; rfl
      have hh := scanKey_ok_sameLine_false hd hnf
      have hpk : (adOf p0).peek?=some '?' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      have hl := scanKey_line hpk hd
      rw [StreamStamp.scanKey_preserves_implicitValueLine _ _ hd,hl]
      intro he; simp [he] at hh

/-- The last unsolved compact history case has an exact native
criterion: the successful colon must not be classified as implicit. -/
lemma value_no_stamp_iff {s t : ScannerState} (hd : scanValue s=.ok t)
    (hnf : s.inFlow=false) (hpk : s.peek?=some ':') :
    t.implicitValueLine≠some t.line ↔ ¬StreamStamp.Writes s := by
  have hguard := (scanValue_ok_sameLine_false hd hnf).1
  have hclear : s.implicitValueLine≠some s.line := by intro h; simp [h] at hguard
  have hl := scanValue_line hpk hd
  have hc : (scanValueClearKey s).implicitValueLine=s.implicitValueLine :=
    (scanValueClearKey_sameLine_reads s).1
  rw [hl]
  unfold scanValue at hd
  simp only [bind,Except.bind] at hd
  repeat' split at hd
  all_goals first | cases hd | (simp only [Except.ok.injEq] at hd; subst t)
  all_goals simp only [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine,
    StreamStamp.scanValuePrepare_preserves_implicitValueLine,hc]
  all_goals simp_all [StreamStamp.Writes]

/-- Every compact explicit-value entry reduces to the single
classification bit of the actual preceding native colon, not an
arbitrary hypothetical scanner state. -/
lemma compact_explicit_stamp_frontier {i : String} {s p : ScannerState} {A : Warrant}
    {x a q : SurfPos} {n : Nat} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hb : AtBoundary i s A q) (ha : A (.explicitValue x))
    (hstart : OwnerStart (.explicitValue x) a) (hi : SIndent n a q) :
    ∃ u v, ScanPrefix i u ∧ scanNextToken_preprocess u=.ok (some (v,':')) ∧
      scanNextToken u=.ok (some s) ∧ ScannerSurfCorr v x ∧
      v.flowLevel=0 ∧ scanValue (adOf v)=.ok s ∧
      ((adOf p).implicitValueLine≠some (adOf p).line ↔ ¬StreamStamp.Writes (adOf v)) := by
  have hrec := compact_entry_receipt hb ha hstart hi
  have hcorr := compact_marker_corr hrec hstart (by constructor)
  have hl := indent_same_line hcorr hc (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hi
  have hpre := preprocess_preserves_implicitValueLine s p c hp
  have hfield : (adOf p).implicitValueLine=s.implicitValueLine := by unfold adOf; split <;> exact hpre
  have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  cases hrec with
  | explicitValue path hv hs hx hz hd =>
    rename_i u v
    refine ⟨u,v,path,hv,hs,hx,hz,hd,?_⟩
    rw [hfield,hpl,hl]
    have hnf : (adOf v).inFlow=false := by
      unfold ScannerState.inFlow; rw [adOf_flowLevel,hz]; rfl
    have hpk : (adOf v).peek?=some ':' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hv
    exact value_no_stamp_iff hd hnf hpk

lemma compact_no_doc {i : String} {t : ScannerState} {o : Owner}
    (hr : OwnerReceipt i t o) (ho : CompactOwner o) :
    t.docStartLine≠some t.line := by
  cases hr with
  | root => cases ho
  | sequence path hp hs hc hz hd =>
    rename_i p0
    have hnf : (adOf p0).inFlow=false := by
      unfold ScannerState.inFlow; rw [adOf_flowLevel,hz]; rfl
    have hh := scanBlockEntry_ok_sameLine_false hd hnf
    have hm : (adOf p0).markerOnLine=false := by
      simp only [Bool.or_eq_false_iff] at hh
      exact hh.2
    have hpk : (adOf p0).peek?=some '-' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
    have hl := (scanBlockEntry_line_col hnf hpk hd).1
    rw [scanBlockEntry_preserves_docStartLine _ _ hd,hl]
    intro he; simp [ScannerState.markerOnLine,he] at hm
  | explicitKey path hp hs hc hz hd =>
    rename_i p0
    have hnf : (adOf p0).inFlow=false := by
      unfold ScannerState.inFlow; rw [adOf_flowLevel,hz]; rfl
    have hh := scanKey_ok_sameLine_false hd hnf
    have hm : (adOf p0).markerOnLine=false := by
      simp only [Bool.or_eq_false_iff] at hh
      exact hh.2
    have hpk : (adOf p0).peek?=some '?' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
    have hl := scanKey_line hpk hd
    rw [scanKey_preserves_docStartLine _ _ hd,hl]
    intro he; simp [ScannerState.markerOnLine,he] at hm
  | explicitValue path hp hs hc hz hd =>
    rename_i p0
    have hnf : (adOf p0).inFlow=false := by
      unfold ScannerState.inFlow; rw [adOf_flowLevel,hz]; rfl
    have hm := (scanValue_ok_sameLine_false hd hnf).2
    have hpk : (adOf p0).peek?=some ':' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
    have hl := scanValue_line hpk hd
    rw [scanValue_preserves_docStartLine _ _ hd,hl]
    intro he; simp [ScannerState.markerOnLine,he] at hm
  | implicitValue => cases ho
  | emptyValue => cases ho

lemma compact_entry_no_doc_marker {i : String} {s p : ScannerState} {A : Warrant}
    {o : Owner} {a q : SurfPos} {n : Nat} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hb : AtBoundary i s A q) (ha : A o) (hstart : OwnerStart o a) (hi : SIndent n a q)
    (ho : CompactOwner o) : (adOf p).docStartLine≠some (adOf p).line := by
  have hrec := compact_entry_receipt hb ha hstart hi
  have hcorr := compact_marker_corr hrec hstart ho
  have hl := indent_same_line hcorr hc (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hi
  have hpre := L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine s p c hp
  have hfield : (adOf p).docStartLine=s.docStartLine := by unfold adOf; split <;> exact hpre
  have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  rw [hfield,hpl,hl]
  exact compact_no_doc hrec ho

/-- Both the previous sequence/key guards and the exact compact entry
receipt transport the absence of a same-line implicit colon. -/
lemma compact_dq_entry_no_stamp {i : String} {s p : ScannerState} {A : Warrant}
    {o : Owner} {a q : SurfPos} {n : Nat} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hb : AtBoundary i s A q) (ha : A o) (hstart : OwnerStart o a) (hi : SIndent n a q)
    (ho : CompactOwner o) (hdq : (∃ q, o=.sequence q) ∨ ∃ q, o=.explicitKey q) :
    (adOf p).implicitValueLine≠some (adOf p).line := by
  have hrec := compact_entry_receipt hb ha hstart hi
  have hcorr := compact_marker_corr hrec hstart ho
  have hl := indent_same_line hcorr hc (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hi
  have hpre := preprocess_preserves_implicitValueLine s p c hp
  have hfield : (adOf p).implicitValueLine=s.implicitValueLine := by unfold adOf; split <;> exact hpre
  have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  rw [hfield,hpl,hl]
  exact compact_dq_no_stamp hrec hdq

end L4YAML.Tests.Guards.GrammarLineStamp
