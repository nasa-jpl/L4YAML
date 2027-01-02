module
public import L4YAML.Proofs.GrammarEquivalence.TrailingAtStep
public import L4YAML.Proofs.GrammarEquivalence.GrammarFullPreprocessTab

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ColFloor
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan (Owner Custody custody_ge)
open L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarUnwindTrailing

/-- The raw skip's source endpoint, before the potentially refusing unwind.
No successful preprocessing is assumed. -/
lemma raw_landing {s t : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (hh : HashReady s)
    (hs : skipToContent s=.ok t) (hm : t.hasMore=true) :
    ScannerSurfCorr t (skipSep q) := by
  obtain ⟨mid,w,r,hshape,hw,ht,hcorr,hend,_⟩ := skipToContent_anyCol_prod s q t hc hs
  have hpeek : t.peek?≠none := by
    obtain ⟨c,cs,hchars,hpeek⟩ := peek_corr t r hcorr (by simpa [ScannerState.hasMore] using hm)
    simp [hpeek]
  have hr : r=w := hend.resolve_right hpeek
  subst r
  have ha : skipSep q=skipSep w := by
    rw [←gstar_sswhite_skip hw]
    rcases hshape with ⟨h | ⟨-, x,y,hx,hy,hz⟩, _⟩ | ⟨rfl,_⟩
    · exact sslComments_skip h
    · rw [optText_comment_skip (.some _ _ hx) hy,gstar_slComment_skip hz]
    · rfl
  have hhash : t.peek?≠some '#' := skip_hash _ hc (Nat.le_refl _) hh hs
  have hstop : SepStop w := by
    obtain ⟨cs,k⟩ := w
    cases cs with
    | nil => trivial
    | cons c cs =>
      have hp : t.peek?=some c := by rw [peek_eq_head_of_corr hcorr]; rfl
      have hn := skip_not_white hs hp
      have hb := skipToContent_peek_not_break _ _ _ hs hp
      have hnc : c≠'#' := fun he => hhash (he ▸ hp)
      exact ⟨by rintro (rfl|rfl) <;> contradiction,by rintro (rfl|rfl) <;> contradiction,hnc⟩
  rw [ha,skipSep_stop hstop]
  exact hcorr

lemma prep_safe_of_no_pop {s : ScannerState}
    (h : ∀ t, skipToContent s=.ok t → t.hasMore=true → t.currentIndent≤(t.col:Int)) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  constructor
  intro e he
  unfold scanNextToken_preprocess at he
  simp only [bind,Except.bind,pure,Except.pure] at he
  split at he
  · rename_i err hskip
    have he' : err=e := by simpa using he
    exact he' ▸ (TrailingAtStep.skipToContent_ok (tc:=false) s).ok err hskip
  · rename_i t hskip
    split at he
    · cases he
    · rename_i hm
      have hmore : t.hasMore=true := by simpa using hm
      have hn := h t hskip hmore
      split at he
      · rw [unwindIndents_id_of_le hn] at he
        simp at he
        split at he <;> cases he
      · simp at he
        split at he <;> cases he

lemma custody_preprocess_safe {i : String} {s : ScannerState} {A : Warrant} {o : Owner} {q : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hh : HashReady s)
    (ha : A o) (hcu : Custody o q) (hstop : SepStop q) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  apply prep_safe_of_no_pop
  intro t hs hm
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  have hland := raw_landing hsp hh hs hm
  have hq : skipSep sp=q := by have hh := hb.aligned; rw [surf_of_corr (prefix_input path) hsp] at hh; rw [←hh,skipSep_stop hstop]
  rw [hq] at hland
  have hfloor := (warrant_floor_at_custody (hb.env _ ha) hcu hb.aligned).1
  have hcol := custody_ge hcu
  have hind := skipToContent_preserves_indents s t hs
  have hci : t.currentIndent=s.currentIndent := by unfold ScannerState.currentIndent; rw [hind]
  rw [hci,←hland.col_eq]
  unfold NativeFloor at hfloor
  omega

open L4YAML.Proofs.IndentStackMono L4YAML.Proofs.IndentStackBase L4YAML.Proofs.IndentStackCover

/-- Unwinding cannot remove a physical collection frame at or to the left
of the landing column. Both width and kind of the retained entry survive. -/
lemma unwind_keeps_frame (fuel : Nat) {s : ScannerState} {col : Int} {e : IndentEntry}
    (hm : e ∈ s.indents) (hle : e.column≤col) : e ∈ (unwindIndentsLoop s col fuel).indents := by
  induction fuel generalizing s with
  | zero => unfold unwindIndentsLoop; exact hm
  | succ n ih =>
    unfold unwindIndentsLoop
    split
    · rename_i hpop
      apply ih
      · change e ∈ (s.emit .blockEnd).indents.pop
        rw [emit_indents,Array.mem_iff_getElem]
        rw [Array.mem_iff_getElem] at hm
        obtain ⟨k,hk,he⟩ := hm
        have hpos : 0<s.indents.size := by omega
        have hlast : k≠s.indents.size-1 := by
          intro h
          have hci := currentIndent_eq_last (s:=s) hpos
          have hcol : e.column=s.currentIndent := by
            rw [hci,←he]
            simp only [h]
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hpop
          omega
        have hkp : k<s.indents.pop.size := by rw [Array.size_pop]; omega
        exact ⟨k,hkp,by simpa only [Array.getElem_pop] using he⟩
    · exact hm

lemma unwind_at_existing {s : ScannerState} {col : Int} {e : IndentEntry}
    (hm : e∈s.indents) (he : e.column=col) (hmono : Mono s) (hbase : SentinelBase s)
    (hn : 0≤col) : (unwindIndents s col).currentIndent=col := by
  have hmem := unwind_keeps_frame s.indents.size hm (Int.le_of_eq he)
  have hlo := (unwindIndents_mono s col hmono).le_currentIndent e hmem
  have hhi := unwindIndents_top_le hbase hn
  omega

/-- Precise sufficient condition for the unwind refusal: a landing that
retains its existing source frame has exactly the native column. -/
lemma prep_safe_of_frame {s : ScannerState}
    (hm : Mono s) (hb : SentinelBase s)
    (h : ∀ t, skipToContent s=.ok t → t.hasMore=true →
      t.currentIndent≤(t.col:Int) ∨ (∃ e∈t.indents, e.column=(t.col:Int)) ∨ atDocumentBoundary t=true) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  constructor
  intro e he
  unfold scanNextToken_preprocess at he
  simp only [bind,Except.bind,pure,Except.pure] at he
  split at he
  · rename_i err hs
    have he' : err=e := by simpa using he
    exact he' ▸ (TrailingAtStep.skipToContent_ok (tc:=false) s).ok err hs
  · rename_i t hs
    split at he
    · cases he
    · rename_i hmore
      have hmore' : t.hasMore=true := by simpa using hmore
      split at he
      · rcases h t hs hmore' with hno|⟨f,hmem,hcol⟩|hmark
        · rw [unwindIndents_id_of_le hno] at he
          simp at he
          split at he <;> cases he
        · have hi := skipToContent_preserves_indents s t hs
          have hci := unwind_at_existing hmem hcol (hm.of_indents_eq hi) (hb.of_indents_eq hi) (by omega)
          have hc := L4YAML.Proofs.PreprocessIndentStable.unwindIndents_col t t.col
          simp only [ScannerState.currentIndent] at hci
          simp only [ScannerState.currentIndent,hc,hci] at he
          simp at he
          split at he <;> cases he
        · have hc := L4YAML.Proofs.PreprocessIndentStable.unwindIndents_col t t.col
          have hm' : atDocumentBoundary {unwindIndents t t.col with needIndentCheck := false}=true := by
            change atDocumentBoundary (unwindIndents t t.col)=true
            unfold atDocumentBoundary atDocumentStart atDocumentEnd
            simp only [hc,L4YAML.Proofs.StepFacts.unwind_peekAt]
            exact hmark
          simp [hm'] at he
          split at he <;> cases he
      · simp at he
        split at he <;> cases he

end L4YAML.Tests.Guards.GrammarUnwindTrailing
