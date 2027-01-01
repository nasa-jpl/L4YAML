module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutRoleNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockColonLine

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarLayoutRole L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarRoleGrammar (SafeEnd safeSeqClose safeMapClose)
open L4YAML.Tests.Guards.GrammarContextTape (inside inside_inFlowCtx)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarFlowLayout (Path path_end)
open L4YAML.Tests.Guards.GrammarFlowLayoutNative
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarLayoutNativeCut

/-- Exact residual source flow plan, including the original common floor
and the inline white bytes which the real plain scanner may borrow. -/
def NativeLayout (i : String) (s : ScannerState) (f : SurfPos) : Prop :=
  ∃ (n : Nat) (q : SurfPos) (u v : Role),
    s.currentIndent < (n:Int) ∧ n≤q.col ∧ q.chars <:+ i.toList ∧ GStar SSWhite q (surf i s) ∧
    nativeRole s=u ∧ LastTokenReal s.tokens ∧ Tape n q f s.flowStack.toList.reverse [] u v

lemma native_nonempty {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.inFlow=true) :
    s.flowStack.toList.reverse≠[] := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  intro he
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  rw [he] at hlen
  simp [ScannerState.inFlow] at hf
  simp at hlen; omega

lemma borrowed_of_layout {i : String} {s : ScannerState} {f : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f) : BorrowedLayoutCut i s := by
  obtain ⟨n,q,u,v,hi,hq,hsub,hw,hr,hreal,ht⟩ := h
  exact ⟨n,q,f,hi,hq,tape_path ht,hsub,hw,tape_nonempty_end ht (native_nonempty path hf) hq⟩

/-- The source plan supplies the exact native noncomment preparation,
including the actual column floor, before the dispatch is attempted. -/
lemma layout_prepared {i : String} {s p : ScannerState} {f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    c≠'#' ∧ (p.currentIndent:Int)<p.col := by
  have hl := borrowed_of_layout path hf h
  obtain ⟨p',c',hp',hc,hne⟩ := borrowed_layout_preprocess path hl hf
  rw [hp] at hp'; cases hp'
  exact ⟨hne,prepared_floor path hl.erase hf hp hne⟩

structure Selected (i : String) (s p : ScannerState) (c : Char) (f : SurfPos) where
  n : Nat
  q : SurfPos
  r : SurfPos
  u : Role
  v : Role
  w : Role
  k : List Bool
  floor : s.currentIndent < (n:Int)
  col : n≤q.col
  corr : ScannerSurfCorr p q
  aligned : q=skipSep (surf i s)
  byte : q.chars.head?=some c
  role : nativeRole s=u
  real : LastTokenReal s.tokens
  frag : Significant n q r s.flowStack.toList.reverse k u v
  tail : Tape n r f k [] v w

lemma selected {i : String} {s p : ScannerState} {f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) : Nonempty (Selected i s p c f) := by
  have hl := borrowed_of_layout path hf h
  obtain ⟨p',c',hp',hc,hne⟩ := borrowed_layout_preprocess path hl hf
  rw [hp] at hp'; cases hp'
  obtain ⟨n,q,u,v,hi,hq,hsub,hw,hr,hreal,ht⟩ := h
  rcases next ht hq with ⟨he,_,_⟩|⟨m,k,x,hcol,hfrag,hrest⟩
  · exact (native_nonempty path hf he).elim
  · have hc' : ScannerSurfCorr p (skipSep q) := by rw [gstar_sswhite_skip hw]; exact hc
    have hbyte := (peek_eq_head_of_corr hc').symm.trans (preprocess_peek_eq s p c hp)
    exact ⟨⟨n,skipSep q,m,u,x,v,k,hi,hcol,hc',gstar_sswhite_skip hw,hbyte,hr,hreal,hfrag,hrest⟩⟩

lemma seq_inside {n : Nat} {c : YamlContext} {q f : SurfPos} {ev : List Event}
    (h : TFlowSequence n c q f ev) (ht : L4YAML.Proofs.Acceptance.TrailingOk f.chars) :
    ∃ a, GLit '[' q a ∧ Tape n a f [true] [] .fresh .json := by
  cases h with
  | empty _ _ _ a z _ ho hs he =>
    obtain ⟨v,hpath,_⟩ := (optSep (P:=.fresh) (fun h => oneSep (.sep h)) hs) [true] rfl .fresh rfl
    exact ⟨a,ho,.append hpath (.atom (.seqClose he (fun _ => ht)))⟩
  | nonempty _ _ _ a b z _ _ ho hs hbody he =>
    have hb := tFlowSeqEntriesTape (inside_inFlowCtx _) hbody (safeSeqClose he) (litStop_of_lit he (by simp))
    obtain ⟨v,hpath,_⟩ := (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) hs) hb) [true] rfl .fresh rfl
    exact ⟨a,ho,.append hpath (.atom (.seqClose he (fun _ => ht)))⟩

lemma map_inside {n : Nat} {c : YamlContext} {q f : SurfPos} {ev : List Event}
    (h : TFlowMapping n c q f ev) (ht : L4YAML.Proofs.Acceptance.TrailingOk f.chars) :
    ∃ a, GLit '{' q a ∧ Tape n a f [false] [] .fresh .json := by
  cases h with
  | empty _ _ _ a z _ ho hs he =>
    obtain ⟨v,hpath,_⟩ := (optSep (P:=.fresh) (fun h => oneSep (.sep h)) hs) [false] rfl .fresh rfl
    exact ⟨a,ho,.append hpath (.atom (.mapClose he (fun _ => ht)))⟩
  | nonempty _ _ _ a b z _ _ ho hs hbody he =>
    have hb := tFlowMapEntriesTape (inside_inFlowCtx _) hbody (safeMapClose he) (litStop_of_lit he (by simp))
    obtain ⟨v,hpath,_⟩ := (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) hs) hb) [false] rfl .fresh rfl
    exact ⟨a,ho,.append hpath (.atom (.mapClose he (fun _ => ht)))⟩

lemma init_seq {i : String} {s p t : ScannerState} {n : Nat} {q a f : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'['))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (ho : GLit '[' q a) (ht : Tape n a f [true] [] .fresh .json)
    (ha : n≤a.col) (hi : p.currentIndent<(n:Int)) : NativeLayout i t f := by
  obtain ⟨_,_,_,hcase⟩ := actual_outer_open hp hs hz (.inl rfl)
  rcases hcase with ⟨_,rfl⟩|⟨hbad,_⟩
  · have hpz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,hz]
    have haz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
    have hsync := FlowSync_preprocess s p '[' hp (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsync
    have hzstack : (adOf p).flowStack.size=0 := hsyncad.1.symm.trans haz
    have hstack : (adOf p).flowStack=#[] := Array.size_eq_zero_iff.mp hzstack
    have hstack' : (scanFlowSequenceStart (adOf p)).flowStack.toList.reverse=[true] := by
      rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceStart_pushes_true,hstack]; rfl
    obtain ⟨hcor,htoks⟩ := L4YAML.Proofs.Acceptance.scanFlowSequenceStart_accepts (adOf p) (ad_corr hc) ho
    have hrole := role_after_push htoks (by decide)
    have hreal : LastTokenReal (scanFlowSequenceStart (adOf p)).tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
    have hci : (scanFlowSequenceStart (adOf p)).currentIndent=p.currentIndent := by
      unfold ScannerState.currentIndent
      rw [L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents]
      have ha : (adOf p).indents=p.indents := by unfold adOf; split <;> rfl
      rw [ha]
    have hinput := prefix_input (.step path hs)
    obtain ⟨pre,hpre,_⟩ := hcor.input_prefix
    exact ⟨n,a,.fresh,.json,hci.symm ▸ hi,ha,⟨pre,by rw [←hinput,hpre]⟩,
      by rw [surf_of_corr hinput hcor]; exact .nil _,hrole,hreal,by rwa [hstack']⟩
  · cases hbad

lemma init_map {i : String} {s p t : ScannerState} {n : Nat} {q a f : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'{'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (ho : GLit '{' q a) (ht : Tape n a f [false] [] .fresh .json)
    (ha : n≤a.col) (hi : p.currentIndent<(n:Int)) : NativeLayout i t f := by
  obtain ⟨_,_,_,hcase⟩ := actual_outer_open hp hs hz (.inr rfl)
  rcases hcase with ⟨hbad,_⟩|⟨_,rfl⟩
  · cases hbad
  · have hpz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,hz]
    have haz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
    have hsync := FlowSync_preprocess s p '{' hp (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsync
    have hzstack : (adOf p).flowStack.size=0 := hsyncad.1.symm.trans haz
    have hstack : (adOf p).flowStack=#[] := Array.size_eq_zero_iff.mp hzstack
    have hstack' : (scanFlowMappingStart (adOf p)).flowStack.toList.reverse=[false] := by
      rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingStart_pushes_false,hstack]; rfl
    obtain ⟨hcor,htoks⟩ := L4YAML.Proofs.Acceptance.scanFlowMappingStart_accepts (adOf p) (ad_corr hc) ho
    have hrole := role_after_push htoks (by decide)
    have hreal : LastTokenReal (scanFlowMappingStart (adOf p)).tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
    have hci : (scanFlowMappingStart (adOf p)).currentIndent=p.currentIndent := by
      unfold ScannerState.currentIndent
      rw [L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents]
      have ha : (adOf p).indents=p.indents := by unfold adOf; split <;> rfl
      rw [ha]
    have hinput := prefix_input (.step path hs)
    obtain ⟨pre,hpre,_⟩ := hcor.input_prefix
    exact ⟨n,a,.fresh,.json,hci.symm ▸ hi,ha,⟨pre,by rw [←hinput,hpre]⟩,
      by rw [surf_of_corr hinput hcor]; exact .nil _,hrole,hreal,by rwa [hstack']⟩
end L4YAML.Tests.Guards.GrammarLayoutNativeCut
