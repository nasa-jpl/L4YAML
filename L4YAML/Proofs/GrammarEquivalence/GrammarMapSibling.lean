module
public import L4YAML.Proofs.GrammarEquivalence.GrammarMapNativeKind

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarHashReceipts L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarCollectionInterior L4YAML.Tests.Guards.GrammarExplicitHistory
open L4YAML.Tests.Guards.GrammarMapNativeKind L4YAML.Tests.Guards.GrammarMapFrameGuard
open L4YAML.Tests.Guards.GrammarSequenceSibling
open L4YAML.Tests.Guards.GrammarUnwindTrailing L4YAML.Tests.Guards.GrammarCollectionLanding
open L4YAML.Tests.Guards.GrammarEntryRenewal L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarRenewalNative (phase_ready)
open L4YAML.Tests.Guards.GrammarOwnerLandingFrame
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarMapSibling

lemma MapBody.start {n : Nat} {o : Owner} {a e : SurfPos} (h : MapBody n o a e) : OwnerStart o a := by
  cases h with
  | question _ hl _ _ => exact .explicitKey hl
  | explicit _ hl _ _ => exact .explicitValue hl
  | implicitNode _ hk hl _ _ | implicitEmpty _ hk hl _ _ => exact .implicitValue hl (key_cle hk)
  | emptyNode _ hl _ _ | emptyEmpty _ hl _ _ => exact .emptyValue hl

lemma MapBody.floor {n : Nat} {o : Owner} {a e : SurfPos} (h : MapBody n o a e) :
    o.floor=n+1 := by cases h <;> simp_all [Owner.floor]

lemma MapBody.source {n : Nat} {o : Owner} {a e : SurfPos} (h : MapBody n o a e) :
    a.chars<:+(ownerMark o).chars := by
  cases h <;> exact glit_suffix (by assumption)

lemma MapBody.schedule {n : Nat} {o : Owner} {a e : SurfPos} (h : MapBody n o a e)
    (hf : OwnerFollow (n+1) e) :
    Completed (fun x => x=o) none a e (n+1) := by
  cases h with
  | question hcol hl _ hbody =>
    exact scheduled_indented (A:=fun x => x=Owner.explicitKey _) hbody _ (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) rfl (Nat.le_refl _) (by cases hl; simp_all) hf none (ready_seed _)
  | explicit hcol hl _ hbody =>
    exact scheduled_indented (A:=fun x => x=Owner.explicitValue _) hbody _ (by simp [Owner.floor,hcol]) (.explicitValue hl) (.explicitValue _) rfl (Nat.le_refl _) (by cases hl; simp_all) hf none (ready_seed _)
  | implicitNode hcol hk hl _ hbody =>
    exact scheduled_node (A:=fun x => x=Owner.implicitValue _ _) hbody _ (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) rfl (Nat.le_refl _) hf none (ready_seed _)
  | emptyNode hcol hl _ hbody =>
    exact scheduled_node (A:=fun x => x=Owner.emptyValue _) hbody _ (by simp [Owner.floor,hcol]) (.emptyValue hl) rfl (Nat.le_refl _) hf none (ready_seed _)
  | implicitEmpty _ _ _ _ hcom | emptyEmpty _ _ _ hcom => exact ⟨none,comments' hcom,ready_seed _⟩

lemma before_marker {i : String} {s p : ScannerState} {q a : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hstop : SepStop q) : skipSep (surf i s)=q := by
  obtain ⟨x,hcx⟩ := corr_of_prefix path
  obtain ⟨y,hcy,hy⟩ := land_skip hcx hp
  have hyq := surf_of_corr (L4YAML.Proofs.TabIndentBridge.preprocess_input hp |>.trans (prefix_input path)) hcy
  have hkq := surf_of_corr (L4YAML.Proofs.TabIndentBridge.preprocess_input hp |>.trans (prefix_input path)) hc
  have he : y=q := hyq.symm.trans hkq
  rw [surf_of_corr (prefix_input path) hcx,hy,he,skipSep_stop hstop]

lemma colon_receipt_data {i : String} {s p t : ScannerState} {q a : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q) (hz : p.flowLevel=0)
    (hd : scanValue (adOf p)=.ok t) (hposs : p.simpleKey.possible=true)
    (hl : GLit ':' q a) (hc : colonAt q=true) (hfloor : NativeFloor t=n+1) :
    (∃ v, ScanPrefix i v ∧ scanNextToken v=.ok (some t) ∧ skipSep (surf i v)=q) ∧
      NativePhase i t none ∧ HashReady t ∧ {column := (n:Int), isSequence := false}∈t.indents := by
  obtain ⟨top,ht,hkind⟩ := colon_map_top path hp (by simp [ScannerState.inFlow,hz]) hposs hd
  have htcol : top.column=(n:Int) := by
    have hci : t.currentIndent=top.column := by simp [ScannerState.currentIndent,ht]
    unfold NativeFloor at hfloor
    omega
  have he : top={column := (n:Int),isSequence := false} := by cases top; simp_all
  exact ⟨⟨s,path,hs,before_marker (a:=a) path hp hcorr (GrammarLicensedExecution.lit_sepStop hl (by decide))⟩,
    scanValue_simpleKeyAllowed hd,hash_colon (ad_corr hcorr) hl hc hd,he ▸ Array.mem_of_back? ht⟩

/-- Read the real native mapping frame from the exact successful source
producer. The saved-key receipt is proved by the original stream
induction and is not a guessed invariant about the colon. -/
lemma MapBody.receipt {i : String} {t : ScannerState} {o : Owner} {a e : SurfPos} {n : Nat}
    (h : MapBody n o a e) (hr : OwnerReceipt i t o)
    (hfloor : NativeFloor t=n+1) (hkey : ColonOwner o → ColonKeyReady i o) :
    (∃ v, ScanPrefix i v ∧ scanNextToken v=.ok (some t) ∧ skipSep (surf i v)=ownerMark o) ∧
      NativePhase i t none ∧ HashReady t ∧ {column := (n:Int), isSequence := false}∈t.indents := by
  cases h with
  | question hcol hl hblank hbody =>
    cases hr with
    | explicitKey path hp hs hc hz hd =>
      have hm := question_map_frame path hp (by simp [ScannerState.inFlow,hz]) hd
      rw [adOf_preserves_col,←hc.col_eq,hcol] at hm
      exact ⟨⟨_,path,hs,before_marker (a:=a) path hp hc (GrammarLicensedExecution.lit_sepStop hl (by decide))⟩,
        scanKey_simpleKeyAllowed hd,hash_question (ad_corr hc) hl (by cases hl; exact blankBool_head hblank.2) hd,hm⟩
  | explicit _ hl hc _ =>
    cases hr with
    | explicitValue path hp hs hcorr hz hd =>
      exact colon_receipt_data path hp hs hcorr hz hd (hkey trivial _ _ path hp hcorr) hl hc hfloor
  | implicitNode _ _ hl hc _ | implicitEmpty _ _ hl hc _ =>
    cases hr with
    | implicitValue path hp hs hcorr hz hd =>
      exact colon_receipt_data path hp hs hcorr hz hd (hkey trivial _ _ path hp hcorr) hl hc hfloor
  | emptyNode _ hl hc _ | emptyEmpty _ hl hc _ =>
    cases hr with
    | emptyValue path hp hs hcorr hz hd =>
      exact colon_receipt_data path hp hs hcorr hz hd (hkey trivial _ _ path hp hcorr) hl hc hfloor

/-- The immediately previous mapping entry retains its actual mapping
frame across every native child transition, without an assumption of
whole-document scanning success. -/
lemma previous_map_frame {i : String} {s : ScannerState} {A : Warrant}
    {q b docEnd e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hendBound : docEnd.chars.length≤q.chars.length) (hstop : SepStop q)
    (hi : SIndent q.col e q) (hprev : PreviousMap A q.col e) :
    {column := (q.col:Int), isSequence := false}∈s.indents := by
  obtain ⟨o,a,ha,hbody⟩ := hprev
  obtain ⟨start,t,hstart,ht,hseg,hdepth,hfloor,hland,hrec⟩ := hb.env _ ha
  have he := owner_start_unique (MapBody.start hbody) hstart
  subst start
  have hf : NativeFloor t=q.col+1 := hfloor.trans (MapBody.floor hbody)
  obtain ⟨⟨u,hu,hs,hal⟩,hphase,hhash,hframe⟩ := MapBody.receipt hbody hrec hf (henv.colonKey _ ha)
  let W : Warrant := fun x => x=o
  have hba : AtBoundary i t W a := ⟨fun x hx => hx.symm ▸ warrant_at_marker (MapBody.start hbody) ht hdepth hfloor hland hrec,hland,hdepth⟩
  have hfollow : OwnerFollow (q.col+1) e := .inr (by rw [sindent_skip hi,skipSep_stop hstop]; omega)
  obtain ⟨k,hlin,_⟩ := MapBody.schedule hbody hfollow
  have hwin : WindowEnv i b W := henv.release (fun x hx => hx.symm ▸ ha)
  have hmark : (ownerMark o).chars<:+i.toList := by
    have ho := henv.source o ha
    cases o <;> first | exact ho | exact ho.2
  have hcur : RCursor i t b e (q.col+1) W :=
    .block hba hphase hlin hhash ((MapBody.source hbody).trans hmark) hwin
  have hpos : (skipSep (surf i t)).chars.length<b.chars.length := by
    have hlt := (native_success_advance hu hs).2
    rw [hal] at hlt
    exact Nat.lt_of_lt_of_le hlt (henv.ownerBound o ha)
  have hend : skipSep e=skipSep (surf i s) := (sindent_skip hi).trans hb.aligned
  have hdocEnd := Nat.le_trans hendBound (sIndent_suffix hi).length_le
  have hint := GrammarCollectionInterior.segment_key_interior hseg ht hm hdoc hdocEnd hpos hcur (by omega) hend
  apply segment_keeps_frame _ hframe
  simpa using hint

/-- Exact native map landing for all original first and later entries. -/
lemma source_map_landing {i : String} {s p : ScannerState} {A : Warrant} {q b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length) (hstop : SepStop q)
    (hsrc : MapOrigin A q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    MapLanding (adOf p) ((adOf p).col:Int) := by
  cases hsrc with
  | first ha hcu => exact .inl (first_map_right hb ha hcu hc hp)
  | later _ _ _ _ hi _ hprev =>
    exact later_map_landing hp hc (previous_map_frame hm hdoc hb henv hend hstop hi hprev)

lemma source_map_preprocess {i : String} {s : ScannerState} {A : Warrant} {q b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (hh : HashReady s)
    (hend : docEnd.chars.length≤q.chars.length) (hstop : SepStop q) (hsrc : MapOrigin A q) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  cases hsrc with
  | first ha hcu => exact custody_preprocess_safe path hb hh ha hcu hstop
  | later _ _ _ _ hi _ hprev =>
    have hframe := previous_map_frame hm hdoc hb henv hend hstop hi hprev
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
    exact ⟨{column := (q.col:Int), isSequence := false},
      by rw [skipToContent_preserves_indents s t hskip]; exact hframe,by rw [←hland.col_eq]⟩

/-- The explicit value's source-linked question is precisely the previous
mapping producer, so the same sibling proof applies without inventing a
second ownership invariant. -/
lemma explicit_map_landing {i : String} {s p : ScannerState} {A : Warrant} {q r b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length)
    (hlink : ExplicitColonLink A q) (hl : GLit ':' q r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hc : ScannerSurfCorr p q) :
    MapLanding (adOf p) ((adOf p).col:Int) := by
  obtain ⟨key,a,e,ev,ha,hq,hblank,hbody,hi,hcol⟩ := hlink
  have hprev : PreviousMap A q.col e := ⟨_,a,ha,.question hcol hq hblank (by rwa [←hcol])⟩
  exact later_map_landing hp hc (previous_map_frame hm hdoc hb henv hend
    (GrammarLicensedExecution.lit_sepStop hl (by decide)) (by rwa [←hcol]) hprev)

lemma explicit_map_preprocess {i : String} {s : ScannerState} {A : Warrant} {q r b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (hh : HashReady s)
    (hend : docEnd.chars.length≤q.chars.length) (hlink : ExplicitColonLink A q) (hl : GLit ':' q r) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  obtain ⟨key,a,e,ev,ha,hq,hblank,hbody,hi,hcol⟩ := hlink
  have hprev : PreviousMap A q.col e := ⟨_,a,ha,.question hcol hq hblank (by rwa [←hcol])⟩
  have hstop := GrammarLicensedExecution.lit_sepStop hl (by decide)
  have hframe := previous_map_frame hm hdoc hb henv hend hstop (by rwa [←hcol]) hprev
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
  exact ⟨{column := (q.col:Int),isSequence := false},by rw [skipToContent_preserves_indents s t hskip]; exact hframe,
    by rw [←hland.col_eq]⟩

/-- Once the original map landing is known, both native direct-colon
trailing guards are safe, including the fresh saved key. -/
lemma direct_colon_safe {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {m : Option SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hr : Ready m q) (hl : GLit ':' q r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hc : ScannerSurfCorr p q)
    (hmap : MapLanding (adOf p) ((adOf p).col:Int)) :
    TrailingAtStep.Ok false (scanNextToken_dispatchBlockIndicators (adOf p) ':') := by
  have hactive := mode_prepare (.fresh rfl (phase_ready path hphase hr (by cases hl; simp))) hb.depth hp hc (.refl q)
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp (bundle_of_prefix path).mono
  have hadmono : L4YAML.Proofs.IndentStackMono.Mono (adOf p) := by unfold adOf; split <;> exact hm
  have he : (adOf p).simpleKey.pos.col=(adOf p).col := by rw [(ad_active hactive).column,adOf_preserves_col,←hc.col_eq]
  apply block_dispatch_safe
  · intro _ _; exact at_sequence_indent_false hadmono hmap
  · intro _ _ _ top ht
    apply saved_seq_clear hadmono _ top ht
    rwa [he]

/-- A key's native top cannot drift between fragments. The original source
map landing carries both its selected key column and the later colon,
even after nested flow keys and saved-key bookkeeping. -/
lemma implicit_key_landing {i : String} {s p : ScannerState} {A : Warrant}
    {key q b docEnd : SurfPos} {c : Char}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length)
    (hstop : SepStop key) (hmap : MapKeyReceipt i s A key) (hl : LineSpan key q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    MapLanding (adOf p) (key.col:Int) ∧ MapLanding (adOf p) ((adOf p).col:Int) := by
  obtain ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,hi,hbound⟩ := hmap.prepare path hl hp hc
  have hdocEnd := Nat.le_trans hend hl.suffix.length_le
  have hland := source_map_landing hm hdoc hb0 henv hdocEnd hstop ho hp0 hc0
  have h0 : (adOf p0).indents=p0.indents := by unfold adOf; split <;> rfl
  have h1 : (adOf p).indents=p.indents := by unfold adOf; split <;> rfl
  have hci : (adOf p).currentIndent=(adOf p0).currentIndent := by
    simp [ScannerState.currentIndent,h0,h1,hi]
  rw [adOf_preserves_col,←hc0.col_eq] at hland
  have hk : MapLanding (adOf p) (key.col:Int) := by
    rcases hland with hs|⟨f,hf,hcol,hkind⟩
    · exact .inl (by rwa [hci])
    · exact .inr ⟨f,by rw [h1,hi,←h0]; exact hf,hcol,hkind⟩
  refine ⟨hk,?_⟩
  have hcol := hl.col
  by_cases he : q.col=key.col
  · rw [adOf_preserves_col,←hc.col_eq,he]; exact hk
  · exact .inl (by rw [adOf_preserves_indent,adOf_preserves_col,←hc.col_eq]; omega)

lemma implicit_key_preprocess {i : String} {s : ScannerState} {A : Warrant}
    {key q b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (hh : HashReady s)
    (hend : docEnd.chars.length≤q.chars.length)
    (hkeyStop : SepStop key) (hstop : SepStop q)
    (hmap : MapKeyReceipt i s A key) (hl : LineSpan key q) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  obtain ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,hind⟩ := hmap
  rcases hind with rfl|hi
  · exact source_map_preprocess hm hdoc path hb0 henv hh (Nat.le_trans hend hl.suffix.length_le) hkeyStop ho
  · have hnf := native_outside hb0.depth hp0
    have hbound := prepared_floor hu hp0 hnf
    rw [adOf_preserves_indent,adOf_preserves_col,←hc0.col_eq] at hbound
    apply prep_safe_of_no_pop
    intro t hs hmore
    obtain ⟨sp,hsp⟩ := corr_of_prefix path
    have hland := raw_landing hsp hh hs hmore
    have hq : skipSep sp=q := by
      have he := hb.aligned
      rw [surf_of_corr (prefix_input path) hsp] at he
      rw [←he,skipSep_stop hstop]
    rw [hq] at hland
    have hti : t.indents=s.indents := skipToContent_preserves_indents s t hs
    have hci : t.currentIndent=p0.currentIndent := by simp [ScannerState.currentIndent,hti,hi]
    rw [hci,←hland.col_eq]
    have := hl.col
    omega

/-- The implicit colon's original saved key and cursor both satisfy the
native sequence-indent guard, after arbitrary original key replay. -/
lemma implicit_colon_safe {i : String} {s p : ScannerState} {A : Warrant}
    {key colon b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A colon) (henv : WindowEnv i b A) (hend : docEnd.chars.length≤colon.chars.length)
    (hkeyStop : SepStop key) (hmap : MapKeyReceipt i s A key) (hl : LineSpan key colon) (hmkey : KeyMode s key colon)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hc : ScannerSurfCorr p colon) :
    TrailingAtStep.Ok false (scanNextToken_dispatchBlockIndicators (adOf p) ':') := by
  obtain ⟨hkey,hcur⟩ := implicit_key_landing hm hdoc path henv hend hkeyStop hmap hl hp hc
  have hactive := ad_active (mode_prepare hmkey hb.depth hp hc hl)
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp (bundle_of_prefix path).mono
  have hadmono : L4YAML.Proofs.IndentStackMono.Mono (adOf p) := by unfold adOf; split <;> exact hm
  apply block_dispatch_safe
  · intro _ _; exact at_sequence_indent_false hadmono hcur
  · intro _ _ _ top ht
    apply saved_seq_clear hadmono _ top ht
    rwa [hactive.column]

end L4YAML.Tests.Guards.GrammarMapSibling
