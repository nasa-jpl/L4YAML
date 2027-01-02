module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockOwnerLicense
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockCustody

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockCustody L4YAML.Tests.Guards.GrammarBlockScalarSuccess
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockOwnerWarrant

lemma owner_start_unique {o : Owner} {a b : SurfPos} (ha : OwnerStart o a)
    (hb : OwnerStart o b) : a=b := by
  cases ha <;> cases hb <;> first | rfl | apply glit_det <;> assumption

lemma segment_trans {s u t : ScannerState} (h : Segment s u) (ht : Segment u t) : Segment s t := by
  induction h with
  | nil => exact ht
  | cons hs _ ih => exact .cons hs (ih ht)


/-- Nonroot licenses record the actual successful marker dispatch, not
merely a state with a coincidentally compatible floor and cursor. -/
inductive OwnerReceipt (i : String) (t : ScannerState) : Owner → Prop where
  | root {q} : OwnerReceipt i t (.root q)
  | sequence {q s p} : ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,'-')) →
      scanNextToken s=.ok (some t) → ScannerSurfCorr p q → p.flowLevel=0 →
      scanBlockEntry (adOf p)=.ok t → OwnerReceipt i t (.sequence q)
  | explicitKey {q s p} : ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,'?')) →
      scanNextToken s=.ok (some t) → ScannerSurfCorr p q → p.flowLevel=0 →
      scanKey (adOf p)=.ok t → OwnerReceipt i t (.explicitKey q)
  | explicitValue {q s p} : ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,':')) →
      scanNextToken s=.ok (some t) → ScannerSurfCorr p q → p.flowLevel=0 →
      scanValue (adOf p)=.ok t → OwnerReceipt i t (.explicitValue q)
  | implicitValue {key q s p} : ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,':')) →
      scanNextToken s=.ok (some t) → ScannerSurfCorr p q → p.flowLevel=0 →
      scanValue (adOf p)=.ok t → OwnerReceipt i t (.implicitValue key q)
  | emptyValue {q s p} : ScanPrefix i s → scanNextToken_preprocess s=.ok (some (p,':')) →
      scanNextToken s=.ok (some t) → ScannerSurfCorr p q → p.flowLevel=0 →
      scanValue (adOf p)=.ok t → OwnerReceipt i t (.emptyValue q)

/-- A colon license fixes the producer at the exact source colon, rather
than accepting an arbitrary OwnerStart with the same ending suffix. -/
inductive ColonStart : Owner → SurfPos → SurfPos → Prop where
  | explicitValue {q r} : GLit ':' q r → ColonStart (.explicitValue q) q r
  | implicitValue {key q r} : GLit ':' q r → key.col≤q.col → ColonStart (.implicitValue key q) q r
  | emptyValue {q r} : GLit ':' q r → ColonStart (.emptyValue q) q r

lemma ColonStart.ownerStart {o : Owner} {q r : SurfPos} (h : ColonStart o q r) : OwnerStart o r := by
  cases h with
  | explicitValue hl => exact .explicitValue hl
  | implicitValue hl hk => exact .implicitValue hl hk
  | emptyValue hl => exact .emptyValue hl

lemma ColonStart.receipt {o : Owner} {q r : SurfPos} {i : String} {s p t : ScannerState}
    (h : ColonStart o q r) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hz : p.flowLevel=0) (hd : scanValue (adOf p)=.ok t) :
    OwnerReceipt i t o := by
  cases h with
  | explicitValue => exact .explicitValue path hp hs hc hz hd
  | implicitValue => exact .implicitValue path hp hs hc hz hd
  | emptyValue => exact .emptyValue path hp hs hc hz hd

/-- A license has an actual earlier scanner state at the precise source
producer. The receipt can be kept over subsequent native scanning; floor
transport is permitted only along the original source custody path. -/
def NativeWarrant (i : String) (s : ScannerState) (o : Owner) : Prop :=
  ∃ a u, OwnerStart o a ∧ ScanPrefix i u ∧ Segment u s ∧
    u.flowLevel=0 ∧ NativeFloor u=o.floor ∧ skipSep a=skipSep (surf i u) ∧ OwnerReceipt i u o

lemma warrant_at_marker {i : String} {s : ScannerState} {o : Owner} {a : SurfPos}
    (ha : OwnerStart o a) (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hf : NativeFloor s=o.floor) (he : skipSep a=skipSep (surf i s))
    (hrec : OwnerReceipt i s o := by constructor) :
    NativeWarrant i s o := ⟨a,s,ha,path,.nil _,hz,hf,he,hrec⟩

lemma warrant_forward {i : String} {s t : ScannerState} {o : Owner}
    (h : NativeWarrant i s o) (ht : Segment s t) : NativeWarrant i t o := by
  obtain ⟨a,u,ha,hp,hs,hz,hf,he,hr⟩ := h
  exact ⟨a,u,ha,hp,segment_trans hs ht,hz,hf,he,hr⟩

lemma warrant_floor_at_custody {i : String} {s : ScannerState} {o : Owner} {q : SurfPos}
    (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) :
    NativeFloor s=o.floor ∧ s.flowLevel=0 := by
  obtain ⟨a,u,ha,hp,hs,hz,hf,he',_⟩ := hw
  exact custody_transports_native_floor hc hp hs hz hf
    (fun b hb => by rw [←owner_start_unique ha hb]; exact he') he

lemma prepared_floor_at_custody {i : String} {s p : ScannerState} {o : Owner} {q : SurfPos} {c : Char}
    (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) (hcorr : ScannerSurfCorr p q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    NativeFloor (adOf p)=o.floor ∧ s.flowLevel=0 := by
  obtain ⟨hf,hz⟩ := warrant_floor_at_custody hw hc he
  have hq := custody_ge hc
  have hcol : s.currentIndent≤(p.col:Int) := by
    rw [←hcorr.col_eq]
    unfold NativeFloor at hf
    omega
  constructor
  · unfold NativeFloor at *
    rw [adOf_preserves_indent,preprocess_keeps_owner hp hcol]
    exact hf
  · exact hz

/-- Exact scalar endpoint from the earlier native producer and original
source custody. No externally supplied native-floor equality is needed. -/
lemma scalar_endpoint_from_warrant {i : String} {s p t : ScannerState} {o : Owner}
    {q r : SurfPos} {c : Char} {P : SurfPos → SurfPos → Prop}
    (path : ScanPrefix i s) (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) (hcorr : ScannerSurfCorr p q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hchar : ScalarHeader c) (hsrc : BlockScalarEnd P o.floor q r)
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) :
    skipSep (surf i t)=skipSep r ∧ t.flowLevel=0 := by
  obtain ⟨hf,hz⟩ := prepared_floor_at_custody hw hc he hcorr hp
  obtain ⟨m,hm,hskip⟩ := receipt_from_source_floor hsrc hf.symm
  obtain ⟨rr,hcr⟩ := corr_of_prefix (.step path hs)
  have hcorr' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq s p c hp
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base
  have hb' : L4YAML.Proofs.IndentStackBase.SentinelBase (adOf p) := by
    unfold adOf; split <;> exact hb
  have hlo := currentIndent_ge_of_base hb' hcorr'
  have hstop := dispatchContent_blockScalar_at hcorr' hcr hpk hchar hlo hd
  rw [hm] at hstop
  cases hstop
  constructor
  · rw [surf_of_corr (prefix_input (.step path hs)) hcr]
    exact hskip
  · rw [dispatchContent_preserves_flowLevel _ _ _ hd,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]
    exact hz

/-- A concrete sequence marker creates the native owner receipt at its
actual source endpoint. -/
lemma sequence_grant {i : String} {s p t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q)
    (hz : p.flowLevel=0) (hl : GLit '-' q r) (hd : scanBlockEntry (adOf p)=.ok t) :
    NativeWarrant i t (.sequence q) := by
  have hcorr' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hpk : (adOf p).peek?=some '-' := by rw [adOf_peek]; exact preprocess_peek_eq s p '-' hp
  obtain ⟨rr,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanBlockEntry_prod _ _ hcorr' hpk _ hd
  have hrr := glit_det hl' hl
  subst rr
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,hz]
  refine warrant_at_marker (.sequence hl) (.step path hs) ?_ (sequence_native_floor path hp hcorr hf hd) ?_ (.sequence path hp hs hcorr hz hd)
  · rw [scanBlockEntry_preserves_flowLevel _ _ hd,adOf_flowLevel]; exact hz
  · rw [surf_of_corr (prefix_input (.step path hs)) hr]

lemma question_grant {i : String} {s p t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'?')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q)
    (hz : p.flowLevel=0) (hl : GLit '?' q r) (hd : scanKey (adOf p)=.ok t) :
    NativeWarrant i t (.explicitKey q) := by
  have hcorr' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hpk : (adOf p).peek?=some '?' := by rw [adOf_peek]; exact preprocess_peek_eq s p '?' hp
  obtain ⟨rr,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanKey_prod _ _ hcorr' hpk _ hd
  have hrr := glit_det hl' hl
  subst rr
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,hz]
  refine warrant_at_marker (.explicitKey hl) (.step path hs) ?_ (question_native_floor path hp hcorr hf hd) ?_ (.explicitKey path hp hs hcorr hz hd)
  · rw [scanKey_preserves_flowLevel _ _ hd,adOf_flowLevel]; exact hz
  · rw [surf_of_corr (prefix_input (.step path hs)) hr]

lemma colon_grant {i : String} {s p t : ScannerState} {q r : SurfPos} {o : Owner}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q)
    (hz : p.flowLevel=0) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (ho : ColonStart o q r) (hf : NativeFloor t=o.floor) : NativeWarrant i t o := by
  have hcorr' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hpk : (adOf p).peek?=some ':' := by rw [adOf_peek]; exact preprocess_peek_eq s p ':' hp
  obtain ⟨rr,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanValue_prod _ _ hcorr' hpk _ hd
  have hrr := glit_det hl' hl
  subst rr
  refine warrant_at_marker ho.ownerStart (.step path hs) ?_ hf ?_ (ho.receipt path hp hs hcorr hz hd)
  · rw [scanValue_preserves_flowLevel _ _ hd,adOf_flowLevel]; exact hz
  · rw [surf_of_corr (prefix_input (.step path hs)) hr]


lemma implicit_colon_grant {i : String} {s p t : ScannerState} {q r key : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hs : scanNextToken s=.ok (some t)) (hcorr : ScannerSurfCorr p q)
    (hz : p.flowLevel=0) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (hkeycol : key.col≤q.col)
    (hpos : p.simpleKey.possible=true) (hline : p.simpleKey.pos.line=p.line)
    (hbehind : p.simpleKey.pos.offset≠p.offset) (hkey : p.simpleKey.pos.col=key.col) :
    NativeWarrant i t (.implicitValue key q) := by
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,hz]
  exact colon_grant path hp hs hcorr hz hl hd (.implicitValue hl hkeycol)
    (implicit_colon_native_floor path hp hf hpos hline hbehind hkey hd)

/-- Initial root owner at the exact first real source boundary, including
a consumed BOM and arbitrary leading source comments. -/
lemma seed_root_grant {i : String} {q : SurfPos}
    (he : skipSep q=skipSep (surf i (scanSeed i))) :
    NativeWarrant i (scanSeed i) (.root q) := by
  have hf : NativeFloor (scanSeed i)=0 := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM,ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  exact warrant_at_marker (.root q) .seed (scanSeed_depth0 i).1 hf he

/-- An actual document-start marker unwinds to the sentinel and grants a
fresh root license for its source body, with no retained previous owner. -/
lemma document_root_grant {i : String} {s t : ScannerState} {q r body : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (hstart : skipSep q=skipSep (surf i s)) (hm : SCDirectivesEnd q r)
    (hb : r.chars.head?.all L4YAML.CharPredicates.isBlankBool=true)
    (hbody : skipSep body=skipSep r) : NativeWarrant i t (.root body) := by
  have hend := start_receipt path hz hs hstart hm hb
  have ht : NativeFloor t=0 := by
    cases hm with
    | mk rest =>
      obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs hstart (by rfl)
      simp at hch; subst c
      have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
      have hf : p.inFlow=false := by simp [ScannerState.inFlow,hpz]
      have hcol : p.col=0 := hcorr.col_eq.symm
      have hm := marker_start_test hcorr hb
      have hstr : scanNextToken_dispatchStructural p '-'=.ok (some (scanDocumentStart p)) := by
        simp [scanNextToken_dispatchStructural,hf,hcol,hm,pure,Except.pure]
      have hr := actual_structural hp hs (by rw [hstr]; simp)
      rw [hstr] at hr
      cases hr
      have hu := L4YAML.Proofs.DirectiveRuns.unwindIndents_neg_one_quiet p
      have hquiet := L4YAML.Proofs.DirectiveRuns.Quiet_of_indents_eq
        (L4YAML.Proofs.BlockBalance.scanDocumentStart_indents p) hu
      rcases hquiet with hsize | hle
      · have hin := (bundle_of_prefix (.step path hs)).base.currentIndent_of_size_le_one hsize
        simp [NativeFloor,hin]
      · unfold NativeFloor
        omega
  exact warrant_at_marker (.root body) (.step path hs) hend.1 ht (hbody.trans hend.2.symm)

end L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
