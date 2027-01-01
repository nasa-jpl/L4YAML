module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBareClosure

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarCollectionLanding L4YAML.Tests.Guards.GrammarOwnerLandingFrame
open L4YAML.Tests.Guards.GrammarSequenceSibling L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarPropertyStreamRun
open L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan L4YAML.Tests.Guards.GrammarBareClosure
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarLayoutStreamRun (member_preprocess_nonhash)
open L4YAML.Proofs.Serialization.TraceOf (plain_steps)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFirstDash

abbrev PT := Positioned YamlToken

inductive SlotChain (ts : Array PT) : Nat → Nat → Prop where
  | base {j} : ts[j]!.val.offersNodeSlot=true → SlotChain ts j 0
  | prop {j k n} : ts[j]!.val.isNodeProperty=true → prevRealIdx? ts j=some k →
      SlotChain ts k n → SlotChain ts j (n+1)

def SlotTail (ts : Array PT) (n : Nat) : Prop :=
  ∃ j, prevRealIdx? ts ts.size=some j ∧ SlotChain ts j n

lemma SlotChain.congr {a b : Array PT} {j n : Nat} (h : SlotChain a j n)
    (hj : j<a.size) (he : ∀ k, k<a.size → b[k]! = a[k]!) : SlotChain b j n := by
  induction h with
  | base ho => exact .base (by rwa [he _ hj])
  | prop hp hk _ ih =>
    have hlt := prevRealIdx?_lt hk
    exact .prop (by rwa [he _ hj]) (by rw [prevRealIdx?_congr_below he _ (by omega)]; exact hk)
      (ih (by omega))

lemma slot_push {ts : Array PT} {v : PT} (h : v.val.offersNodeSlot=true) :
    SlotTail (ts.push v) 0 := by
  have hn : v.val≠.placeholder := by intro he; rw [he] at h; cases h
  exact ⟨ts.size,by rw [Array.size_push]; exact prevRealIdx?_push_top hn,.base (by rwa [push_getElem!_top])⟩

lemma slot_placeholder {ts : Array PT} {v : PT} {n : Nat}
    (h : SlotTail ts n) (hv : v.val=.placeholder) : SlotTail (ts.push v) n := by
  obtain ⟨j,hj,hc⟩ := h
  exact ⟨j,(prevRealIdx?_push_placeholder_top hv).trans hj,
    hc.congr (prevRealIdx?_lt hj) (fun k hk => push_getElem!_below k hk)⟩

lemma slot_property {ts : Array PT} {v : PT} {n : Nat}
    (h : SlotTail ts n) (hv : v.val.isNodeProperty=true) : SlotTail (ts.push v) (n+1) := by
  obtain ⟨j,hj,hc⟩ := h
  have hn : v.val≠.placeholder := by intro he; rw [he] at hv; cases hv
  exact ⟨ts.size,by rw [Array.size_push]; exact prevRealIdx?_push_top hn,
    .prop (by rwa [push_getElem!_top]) (by rw [prevRealIdx?_push _ (Nat.le_refl _)]; exact hj)
      (hc.congr (prevRealIdx?_lt hj) (fun k hk => push_getElem!_below k hk))⟩

lemma slot_awaited {ts : Array PT} {n : Nat} (h : SlotTail ts n) (hn : n≤2) :
    nodeSlotAwaited ts=true := by
  obtain ⟨j,hj,hc⟩ := h
  unfold nodeSlotAwaited slotHolderIdx?
  rw [hj]
  cases hc with
  | base ho => simp [offersNodeSlot_not_isNodeProperty ho,ho]
  | prop hp hk hc =>
    simp only [hp,↓reduceIte,hk]
    cases hc with
    | base ho => simp [offersNodeSlot_not_isNodeProperty ho,ho]
    | prop hp' hk' hc' =>
      simp only [hp',↓reduceIte,hk']
      cases hc' with
      | base ho => simp [ho]
      | prop _ _ _ => omega

lemma slot_preprocess {s p : ScannerState} {c : Char} {n : Nat}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hi : p.indents=s.indents)
    (h : SlotTail s.tokens n) : SlotTail p.tokens n := by
  rcases preprocess_tokens_of_indents_eq hp hi with he|⟨v,hv,he⟩
  · rwa [he]
  · rw [he]; exact slot_placeholder (slot_placeholder h hv) hv

lemma owner_slot {i : String} {s : ScannerState} {o : Owner}
    (h : OwnerReceipt i s o) (hn : ∀ x, o≠.root x) : SlotTail s.tokens 0 := by
  cases h with
  | root => exact (hn _ rfl).elim
  | sequence _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hd]
    exact slot_push rfl
  | explicitKey _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hd]
    exact slot_push rfl
  | explicitValue _ _ _ _ _ hd | implicitValue _ _ _ _ _ hd | emptyValue _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hd]
    exact slot_push rfl

lemma kept_preprocess {i : String} {s p : ScannerState} {q : SurfPos} {c : Char} {n : Nat}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hg : NativeFloor s=n) (hcol : n≤q.col+1) :
    p.indents=s.indents := by
  have hle : s.currentIndent≤(p.col:Int) := by unfold NativeFloor at hg; rw [←hc.col_eq]; omega
  have he := preprocess_keeps_owner hp hle
  exact preprocess_indents_eq_of_le hp (bundle_of_prefix path).mono (by rw [he]; omega)

lemma counted_plan {n k : Nat} {q r : SurfPos} (h : CountedPrep n k q r) : PrepPlan n q r := by
  induction h with
  | nil => exact .nil _
  | trivia hs he _ ih => exact .cons _ _ _ (.trivia hs he) ih
  | anchor hf ha _ ih => exact .cons _ _ _ (.anchor hf ha) ih
  | tag hf ha hs _ ih => exact .cons _ _ _ (.tag hf ha hs) ih

/-- Original bounded source preparation transports the real preceding
slot through exactly zero, one or two properties. -/
lemma counted_slot {i : String} {s t : ScannerState} {q r : SurfPos} {n k l : Nat}
    (h : CountedPrep n k q r) (path : ScanPrefix i s) (hs : Segment s t)
    (hz : s.flowLevel=0) (hg : NativeFloor s=n)
    (hstart : skipSep q=skipSep (surf i s)) (hend : skipSep r=skipSep (surf i t))
    (hbase : SlotTail s.tokens l) :
    SlotTail t.tokens (l+k) ∧ NativeFloor t=n ∧ t.flowLevel=0 := by
  induction h generalizing s t l with
  | nil =>
    cases hs with
    | nil => exact ⟨by simpa using hbase,hg,hz⟩
    | cons hs ht =>
      have hlt := (native_success_advance path hs).2
      have hle := (segment_suffix (.step path hs) ht).length_le
      have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.symm.trans hend)
      omega
  | trivia _ he _ ih => exact ih path hs hz hg (he.symm.trans hstart) hend hbase
  | anchor hfloor ha htail ih =>
    cases hs with
    | nil =>
      have hlt := anchor_source_progress ha
      have hsuf := (prep_plan_suffix (counted_plan htail)).length_le
      have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.trans hend.symm)
      omega
    | @cons _ u _ hstep htail' =>
      obtain ⟨he,hf,hz'⟩ := anchor_step path hstep hz hstart hg hfloor ha
      obtain ⟨xs,col,rfl⟩ := anchor_head ha
      obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hstep hstart rfl
      simp at hhead; subst c
      have hpkeep := kept_preprocess path hp hcorr hg (by simp at hfloor; omega : n≤col+1)
      have hpSlot := slot_preprocess hp hpkeep hbase
      obtain ⟨name,htok⟩ := dispatchContent_anchor_tokens
        (L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hstep)
      have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
      have hSlot : SlotTail u.tokens (l+1) := by rw [htok,had]; exact slot_property hpSlot rfl
      have hh := ih (.step path hstep) htail' hz' hf he.symm hend hSlot
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  | tag hfloor ha hstop htail ih =>
    cases hs with
    | nil =>
      have hlt := tag_source_progress ha hstop
      have hsuf := (prep_plan_suffix (counted_plan htail)).length_le
      have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.trans hend.symm)
      omega
    | @cons _ u _ hstep htail' =>
      obtain ⟨he,hf,hz'⟩ := tag_step path hstep hz hstart hg hfloor ha hstop
      obtain ⟨xs,col,rfl⟩ := tag_head ha
      obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hstep hstart rfl
      simp at hhead; subst c
      have hpkeep := kept_preprocess path hp hcorr hg (by simp at hfloor; omega : n≤col+1)
      have hpSlot := slot_preprocess hp hpkeep hbase
      obtain ⟨handle,suffix,htok⟩ := dispatchContent_tag_tokens
        (L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hstep)
      have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
      have hSlot : SlotTail u.tokens (l+1) := by rw [htok,had]; exact slot_property hpSlot rfl
      have hh := ih (.step path hstep) htail' hz' hf he.symm hend hSlot
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

lemma first_dash_safe {i : String} {s p : ScannerState} {A : Warrant}
    {o : Owner} {q a : SurfPos} {k : Nat}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (ha : A o)
    (hstart : OwnerStart o a) (hprep : PrepPlan o.floor a q) (hcol : o.floor≤q.col+1)
    (hcount : CountedPrep o.floor k a q) (hk : k≤2)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-'))) (hc : ScannerSurfCorr p q) :
    BareDocumentAtStep.Ok false (scanBlockEntry (adOf p)) := by
  by_cases hroot : ∃ x, o=.root x
  · obtain ⟨x,rfl⟩ := hroot
    have hf := (owner_landing_floor (hb.env _ ha) ⟨a,hstart,hprep⟩ hb.aligned).1
    have hle : s.currentIndent≤(p.col:Int) := by unfold NativeFloor at hf; simp [Owner.floor] at hf; omega
    have he := preprocess_keeps_owner hp hle
    have hgt : (adOf p).currentIndent<((adOf p).col:Int) := by
      rw [adOf_preserves_indent,adOf_preserves_col,he]; unfold NativeFloor at hf; simp [Owner.floor] at hf; omega
    exact dash_scan (.inl (away_from_mapping hgt))
  · obtain ⟨a',u,hs,hu,hseg,hz,hf,hal,hrec⟩ := hb.env _ ha
    have he := owner_start_unique hstart hs
    subst a'
    obtain ⟨hslot,hfloor,_⟩ := counted_slot hcount hu hseg hz hf hal hb.aligned
      (owner_slot hrec (fun x hx => hroot ⟨x,hx⟩))
    have hi := kept_preprocess path hp hc hfloor hcol
    have hSlot := slot_preprocess hp hi (by simpa using hslot : SlotTail s.tokens k)
    have htok : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
    apply dash_scan
    right; left
    rw [htok]; exact slot_awaited hSlot hk

open BareDocumentAtStep

lemma dash_dispatch_safe {s : ScannerState} (h : Ok false (scanBlockEntry s)) :
    Ok false (scanNextToken_dispatchBlockIndicators s '-') := by
  unfold scanNextToken_dispatchBlockIndicators
  bdokw

lemma flow_dash_safe {s : ScannerState} (h : s.inFlow=true) :
    Ok false (scanNextToken_dispatchBlockIndicators s '-') := by
  unfold scanNextToken_dispatchBlockIndicators
  simp [h,bind,Except.bind,pure,Except.pure]
  exact ok_ok _

lemma plain_dash_safe {p : ScannerState} {q r : SurfPos} {n : Nat} {ctx : YamlContext}
    (hc : ScannerSurfCorr (adOf p) q) (hf : (adOf p).inFlow=false)
    (hhead : q.chars.head?=some '-') (hctx : L4YAML.Tests.Guards.GrammarBlockPlainSource.BlockCtx ctx)
    (hg : SNsPlain n ctx q r) : Ok false (scanNextToken_dispatchBlockIndicators (adOf p) '-') := by
  obtain ⟨a,hp1,_⟩ := plain_steps hg
  have hcan := L4YAML.Tests.Guards.GrammarDispatchChoice.plain_first_can hc hf hhead
    (L4YAML.Tests.Guards.GrammarBlockPlainSource.block_first_ok hctx hp1)
  rw [L4YAML.Tests.Guards.GrammarIndicatorTab.plain_dispatch_none _ _ hf hcan]
  exact ok_ok _

open L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
lemma key_fragment_dash {i : String} {s p : ScannerState} {A : Warrant} {key q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (hb : AtBoundary i s A q) (hprod : KeyProductive key q r) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) '-') := by
  have hstop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hh := prepared_head path hp hb.aligned hstop (by decide)
  have hcorr := prepared_corr path hp hb.aligned hstop (by decide)
  have hpf := ad_noflow (native_outside hb.depth hp)
  cases hprod with
  | plain hg _ => exact plain_dash_safe (n:=0) (ctx:=.blockKey) (ad_corr hcorr) hpf hh rfl hg
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; cases hh
    | anchor h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; cases hh
    | alias h _ _ _ _ => obtain ⟨_,_,rfl⟩ := alias_head h; cases hh
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh
    | single h _ _ => cases h; cases ‹GLit '\'' q _›; cases hh
    | double h _ => cases h; cases ‹GLit '"' q _›; cases hh

lemma source_dash_safe {i : String} {s p : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hend : docEnd.chars.length≤q.chars.length) (hprod : SProductive i A B m n q r) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) '-') := by
  have hstop := productive_sepStop hprod.source
  have hh := prepared_head path hp hb.aligned (skipSep_stop hstop) (by decide)
  have hcorr := prepared_corr path hp hb.aligned (skipSep_stop hstop) (by decide)
  have hpf := ad_noflow (native_outside hb.depth hp)
  cases hprod with
  | dash _ _ hl _ hsrc _ =>
    apply dash_dispatch_safe
    cases hsrc with
    | first ha hs ht hcol hc =>
      obtain ⟨k,hk,hcount⟩ := hc
      exact first_dash_safe path hb ha hs ht hcol hcount hk hp hcorr
    | later _ _ _ _ _ _ hi hprev => exact sibling_dash_safe hm hdoc path hb henv hend hi hl hprev hp hcorr
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; cases hh
    | anchor _ _ h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; cases hh
    | alias _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := alias_head h; cases hh
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; cases hh
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; cases hh
  | nodePlain _ _ h _ _ _ _ => exact plain_dash_safe (ctx:=.flowOut) (ad_corr hcorr) hpf hh rfl h
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; cases hh
  | question _ _ hl _ _ _ | explicitColon _ _ hl _ _ _ _ | emptyColon _ _ hl _ _ _ =>
    cases hl; cases hh
  | implicitPair _ _ hk hcolon _ hl _ _ =>
    rcases key_next (original_key_program hk hcolon) hb (L4YAML.Tests.Guards.GrammarBlockKeySource.LineSpan.refl _) with ⟨hbc,_⟩|⟨a,b,hba,_,hkey,_⟩
    · have he := prepared_head path hp hbc.aligned (skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))) (by decide)
      cases hl; cases he
    · exact key_fragment_dash path hp hba hkey

lemma body_dash_safe {i : String} {s p : ScannerState} {b e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b e) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-'))) (hcur : RCursor i s b e) :
    AtBoundary i s (RootEnv b) e ∨ Ok false (scanNextToken_dispatchBlockIndicators (adOf p) '-') := by
  cases hcur with
  | block hb hphase hlin hh hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,hw,htail⟩
    · exact .inl hd
    · exact .inr (source_dash_safe hm hdoc path hp hba hw
        (Nat.le_trans (schedule_suffix htail).length_le hprod.suffix.length_le) hprod)
  | flow ht _ _ _ _ _ | keyFlow _ _ _ ht _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h : s.inFlow=true := by have he := collection_depth path ht; simp [ScannerState.inFlow]; omega
    have ha : (adOf p).inFlow=true := by unfold ScannerState.inFlow at h ⊢; rwa [adOf_flowLevel,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
    exact .inr (flow_dash_safe ha)
  | key hk hcolon hl hb hmode hline hprog ht hh hkeysrc henv hor hfloor hhist hmap =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have he := prepared_head path hp hbc.aligned (skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))) (by decide)
      cases hl; cases he
    · exact .inr (key_fragment_dash path hp hba hprod)

lemma doc_boundary_dash {i : String} {s p : ScannerState} {q : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (hal : skipSep q=skipSep (surf i s)) (hf : DocFollow (skipSep q))
    (hstr : scanNextToken_dispatchStructural p '-'=.ok none) :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) '-') := by
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨w,hw,he⟩ := land_skip ha hp
  have hstop := prep_noncomment_stop hp hw (by decide)
  have he' : skipSep q=w := by rw [hal,surf_of_corr (prefix_input path) ha,he,hstop]
  rw [he'] at hf
  have hh : w.chars.head?=some '-' := (peek_eq_head_of_corr hw).symm.trans (preprocess_peek_eq _ _ _ hp)
  have hne : w.chars≠[] := by intro he; rw [he] at hh; cases hh
  obtain ⟨hz,hmark⟩ := L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop.marker_from_follow hf hne
  exact (structural_marker_not_none (hw.col_eq.symm.trans hz)
    (L4YAML.Proofs.Acceptance.atDocumentBoundary_true_of_marker hw hmark hz) hstr).elim

lemma boundary_dash {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hstr : scanNextToken_dispatchStructural p '-'=.ok none) : Ok false (scanNextToken_dispatchBlockIndicators (adOf p) '-') := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (by decide)
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing⟩
  | directive h _ _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head h
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (by decide)
    cases hh
  | start h hblank _ _ =>
    cases h
    have hcorr := prepared_corr path hp hb.aligned (by rfl) (by decide)
    have hh := marker_start_test hcorr hblank
    exact (structural_marker_not_none hcorr.col_eq.symm (by simp [atDocumentBoundary,hh]) hstr).elim
  | finish h _ _ _ =>
    cases h
    have hh := prepared_head path hp hb.aligned (by rfl) (by decide)
    cases hh
  | @body q r f ev hbody hcompleted hfollow ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hdoc : DocumentWindow i q r := ⟨hb.suffix,⟨ev,hbody⟩⟩
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r :=
      .block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (behindMark_suffix i.toList))
        (WindowEnv.root (hb.suffix.trans (behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2)
    rcases body_dash_safe hm hdoc path hp hcur with hd|hn
    · exact doc_boundary_dash hm path hp hd.aligned hfollow hstr
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing⟩

lemma member_dash {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstr : scanNextToken_dispatchStructural p c=.ok none) (hc : c='-') :
    Ok false (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  subst c
  cases stream_cursor hm path with
  | boundary hb ht hn => exact boundary_dash hm path hp ht hn hb hstr
  | body hdoc _ _ hcur _ _ _ hfollow =>
    rcases body_dash_safe hm hdoc path hp hcur with hd|h
    · exact doc_boundary_dash hm path hp hd.aligned hfollow hstr
    · exact h

end L4YAML.Tests.Guards.GrammarFirstDash
