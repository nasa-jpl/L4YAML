module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSequenceJournal

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackMono L4YAML.Proofs.IndentStackBase
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarPropertyBodyRun
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarHashReceipts L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarCollectionInterior L4YAML.Tests.Guards.GrammarExplicitHistory
open L4YAML.Tests.Guards.GrammarSequenceJournal
open L4YAML.Tests.Guards.GrammarCollectionLanding L4YAML.Tests.Guards.GrammarMapFrameGuard L4YAML.Tests.Guards.GrammarFrameRetention
open L4YAML.Tests.Guards.GrammarOwnerLandingFrame L4YAML.Tests.Guards.GrammarUnwindTrailing
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSequenceSibling

lemma frame_of_floor {s : ScannerState} {n : Nat} (h : NativeFloor s=n+1) :
    ∃ e∈s.indents, e.column=(n:Int) := by
  have hci : s.currentIndent=(n:Int) := by unfold NativeFloor at h; omega
  unfold ScannerState.currentIndent at hci
  cases he : s.indents.back? with
  | none => simp [he] at hci
  | some e =>
    rw [he] at hci
    exact ⟨e,Array.mem_of_back? he,hci⟩

/-- Replay the exact previous sibling body, starting at its actual dash
receipt. This protects the frame even for indentless sequences, where
the physical frame belongs to the enclosing mapping. -/
lemma previous_sibling_frame {i : String} {s : ScannerState} {A : Warrant}
    {q r b docEnd e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hendBound : docEnd.chars.length≤q.chars.length)
    (hi : SIndent q.col e q) (hcur : GLit '-' q r)
    (hprev : ∃ d a ev, A (.sequence d) ∧ d.col=q.col ∧ GLit '-' d a ∧
        GNot SNsChar a ∧ TBlockIndented q.col .blockIn a e ev) :
    ∃ f∈s.indents, f.column=(q.col:Int) ∧ (f.isSequence=false → sameIndentSequenceOpen s.tokens (q.col:Int)=true) := by
  obtain ⟨d,a,ev,ha,hdcol,hl,hn,hbody⟩ := hprev
  have hdInput : d.chars<:+i.toList := henv.source _ ha
  have hdBound : d.chars.length≤b.chars.length := henv.ownerBound _ ha
  obtain ⟨start,t,hstart,ht,hseg,hdepth,hfloor,hland,hrec⟩ := hb.env _ ha
  have heq := owner_start_unique (.sequence hl) hstart
  subst start
  cases hrec with
  | sequence hu hv hstep hcv hz hd =>
    rename_i u v
    have hw := sequence_grant hu hv hstep hcv hz hl hd
    let W : Warrant := fun o => o=.sequence d
    have hba : AtBoundary i t W a := ⟨fun o ho => ho.symm ▸ hw,hland,hdepth⟩
    have hphase : NativePhase i t none := L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd
    have hhash := hash_dash (ad_corr hcv) hl (dash_blank (n:=q.col) hl hn hbody) hd
    have haCol : a.col=q.col+1 := by cases hl; simp_all
    have hfollow : OwnerFollow (q.col+1) e := next_dash hi hcur (end_indented hbody)
    obtain ⟨n,hlin,_⟩ := scheduled_indented (A:=W) (floor:=q.col+1) hbody (.sequence d)
      (by simp [Owner.floor,hdcol]) (.sequence hl) (.sequence _) rfl (Nat.le_refl _) haCol hfollow none (ready_seed _)
    have hwin : WindowEnv i b W := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · intro o ho; change o=.sequence d at ho; subst o; exact hdInput
      · intro o ho; change o=.sequence d at ho; subst o; exact hdBound
      · intro o ho hh; change o=.sequence d at ho; subst o; cases hh
      · intro k hk; change Owner.explicitKey k=Owner.sequence d at hk; cases hk
      · intro k hk; change Owner.explicitValue k=Owner.sequence d at hk; cases hk
      · intro k hk; change Owner.root k=Owner.sequence d at hk; cases hk
      · intro k hk; change Owner.root k=Owner.sequence d at hk; cases hk
    have hcur' : RCursor i t b e (q.col+1) W :=
      .block hba hphase hlin hhash ((glit_suffix hl).trans hdInput) hwin
    have hpos : (skipSep (surf i t)).chars.length<b.chars.length := by
      have hlt := (native_success_advance hu hstep).2
      have hsame : d=skipSep (surf i u) := by
        obtain ⟨x,hcx⟩ := corr_of_prefix hu
        obtain ⟨y,hcy,hy⟩ := land_skip hcx hv
        have hyq := surf_of_corr (L4YAML.Proofs.TabIndentBridge.preprocess_input hv |>.trans (prefix_input hu)) hcy
        have hkq := surf_of_corr (L4YAML.Proofs.TabIndentBridge.preprocess_input hv |>.trans (prefix_input hu)) hcv
        have he : y=d := hyq.symm.trans hkq
        rw [surf_of_corr (prefix_input hu) hcx,hy,he,skipSep_stop (lit_sepStop hl (by decide))]
      rw [←hsame] at hlt
      exact Nat.lt_of_lt_of_le hlt hdBound
    have hend : skipSep e=skipSep (surf i s) := (sindent_skip hi).trans hb.aligned
    have hdocEnd := Nat.le_trans hendBound (sIndent_suffix hi).length_le
    have hint := GrammarCollectionInterior.segment_key_interior hseg ht hm hdoc hdocEnd hpos hcur' (by omega) hend
    have hfloor' : NativeFloor t=q.col+1 := by simpa [Owner.floor,hdcol] using hfloor
    obtain ⟨f,hf,hcol⟩ := frame_of_floor hfloor'
    have hint' : KeyInterior f.column t s := by rw [hcol]; simpa using hint
    refine ⟨f,segment_keeps_frame hint' hf,hcol,?_⟩
    intro hk
    rw [←hcol]
    apply interior_segment_walk ht hint' hf hk
    rw [hcol,←hdcol,hcv.col_eq,←adOf_preserves_col]
    exact dash_opens_walk hd

/-- Both first and later source sequence entries satisfy the original
unwind guard. The later case uses a concrete previous sibling receipt. -/
lemma sequence_preprocess {i : String} {s : ScannerState} {A : Warrant}
    {q r b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (hh : HashReady s)
    (hendBound : docEnd.chars.length≤q.chars.length)
    (hcur : GLit '-' q r) (hsrc : SeqOrigin A q) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  have hstop := GrammarLicensedExecution.lit_sepStop hcur (by decide)
  cases hsrc with
  | first ha hs ht hcol _ => exact owner_landing_preprocess_safe path hb hh ha ⟨_,hs,ht⟩ hcol hstop
  | later ha hs ht hcol hfirst htrail hi hprev =>
    obtain ⟨f,hmem,hwidth,_⟩ := previous_sibling_frame hm hdoc hb henv hendBound hi hcur hprev
    apply prep_safe_of_frame (bundle_of_prefix path).mono (bundle_of_prefix path).base
    intro t hskip hmore
    obtain ⟨sp,hsp⟩ := corr_of_prefix path
    have hland := raw_landing hsp hh hskip hmore
    have hq : skipSep sp=q := by
      have he := hb.aligned
      rw [surf_of_corr (prefix_input path) hsp] at he
      rw [←he,skipSep_stop hstop]
    rw [hq] at hland
    right; left
    exact ⟨f,by rw [skipToContent_preserves_indents s t hskip]; exact hmem,by rw [←hland.col_eq]; exact hwidth⟩

/-- If a later dash is at a mapping's own width its actual previous
dash is still visible to the native backward walk. Hence the third
bare-document mechanism cannot refuse that source continuation. -/
lemma sibling_dash_safe {i : String} {s p : ScannerState} {A : Warrant}
    {q r b docEnd e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hendBound : docEnd.chars.length≤q.chars.length)
    (hi : SIndent q.col e q) (hcur : GLit '-' q r)
    (hprev : ∃ d a ev, A (.sequence d) ∧ d.col=q.col ∧ GLit '-' d a ∧
        GNot SNsChar a ∧ TBlockIndented q.col .blockIn a e ev)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-'))) (hc : ScannerSurfCorr p q) :
    BareDocumentAtStep.Ok false (scanBlockEntry (adOf p)) := by
  obtain ⟨f,hmem,hwidth,hwalk⟩ := previous_sibling_frame hm hdoc hb henv hendBound hi hcur hprev
  have hle : f.column≤(p.col:Int) := by rw [hwidth,←hc.col_eq]; omega
  have hpm := preprocess_keeps_frame hp hmem hle
  have had : f∈(adOf p).indents := by unfold adOf; split <;> exact hpm
  have hpc : f.column=((adOf p).col:Int) := by rw [hwidth,adOf_preserves_col,←hc.col_eq]
  apply dash_scan
  by_cases hf : atMappingIndent (adOf p)=true
  · unfold atMappingIndent at hf
    split at hf
    · rename_i top htop
      simp at hf
      have htopmem := Array.mem_of_back? htop
      have hm' := preprocess_mono hp (bundle_of_prefix path).mono
      have hadmono : Mono (adOf p) := by unfold adOf; split <;> exact hm'
      have hsame := same_width_same_kind hadmono had htopmem (hpc.trans hf.2)
      have hkind : f.isSequence=false := hsame ▸ hf.1
      right; right
      have htk : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
      rw [htk,L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hp,adOf_preserves_col,←hc.col_eq]
      exact hwalk hkind
    · cases hf
  · left; simpa using hf

end L4YAML.Tests.Guards.GrammarSequenceSibling
