module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyNativeFlow
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutNativeCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutEntry
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockColonLine

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarPropertyFlowPhase L4YAML.Tests.Guards.GrammarPropertyFlowNext
open L4YAML.Tests.Guards.GrammarPropertyNativeFlow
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
open L4YAML.Tests.Guards.GrammarLayoutEntry (owned_prepared_floor)
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedExecution
namespace L4YAML.Tests.Guards.GrammarPropertyLayoutEntry

lemma seq_inside {n : Nat} {c : YamlContext} {q f : SurfPos} {ev : List Event}
    (h : TFlowSequence n c q f ev) (ht : L4YAML.Proofs.Acceptance.TrailingOk f.chars) :
    ∃ a, GLit '[' q a ∧ Tape n a f [true] [] .fresh .json ev .empty .empty := by
  cases h with
  | empty _ _ _ a z _ ho hs he =>
    obtain ⟨v,ph,hpath,_,_⟩ := (optSep (p:=some .empty) (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) hs) [true] rfl .fresh rfl .empty (by simp [Allows])
    exact ⟨a,ho,by simpa using Tape.append hpath (.atom (.seqClose he (fun _ => ht)))⟩
  | nonempty _ _ _ a b z _ _ ho hs hbody he =>
    have hb := tFlowSeqEntriesTape (inside_inFlowCtx _) hbody (safeSeqClose he) (litStop_of_lit he (by simp))
    obtain ⟨v,ph,hpath,_,_⟩ := (seq (optSep (p:=some .empty) (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) hs) hb) [true] rfl .fresh rfl .empty (by simp [Allows])
    exact ⟨a,ho,by simpa using Tape.append hpath (.atom (.seqClose he (fun _ => ht)))⟩

lemma map_inside {n : Nat} {c : YamlContext} {q f : SurfPos} {ev : List Event}
    (h : TFlowMapping n c q f ev) (ht : L4YAML.Proofs.Acceptance.TrailingOk f.chars) :
    ∃ a, GLit '{' q a ∧ Tape n a f [false] [] .fresh .json ev .empty .empty := by
  cases h with
  | empty _ _ _ a z _ ho hs he =>
    obtain ⟨v,ph,hpath,_,_⟩ := (optSep (p:=some .empty) (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) hs) [false] rfl .fresh rfl .empty (by simp [Allows])
    exact ⟨a,ho,by simpa using Tape.append hpath (.atom (.mapClose he (fun _ => ht)))⟩
  | nonempty _ _ _ a b z _ _ ho hs hbody he =>
    have hb := tFlowMapEntriesTape (inside_inFlowCtx _) hbody (safeMapClose he) (litStop_of_lit he (by simp))
    obtain ⟨v,ph,hpath,_,_⟩ := (seq (optSep (p:=some .empty) (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) hs) hb) [false] rfl .fresh rfl .empty (by simp [Allows])
    exact ⟨a,ho,by simpa using Tape.append hpath (.atom (.mapClose he (fun _ => ht)))⟩

lemma init_seq {i : String} {s p t : ScannerState} {n : Nat} {q a f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'['))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (ho : GLit '[' q a) (ht : Tape n a f [true] [] .fresh .json ev .empty .empty)
    (ha : n≤a.col) (hi : p.currentIndent<(n:Int)) : PropertyLayout i t f ev := by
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
    exact ⟨n,a,.fresh,.json,.empty,.empty,hci.symm ▸ hi,ha,⟨pre,by rw [←hinput,hpre]⟩,
      by rw [surf_of_corr hinput hcor]; exact .nil _,hrole,hreal,empty_of_role hreal (Or.inl hrole),by rwa [hstack']⟩
  · cases hbad

lemma init_map {i : String} {s p t : ScannerState} {n : Nat} {q a f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'{'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (ho : GLit '{' q a) (ht : Tape n a f [false] [] .fresh .json ev .empty .empty)
    (ha : n≤a.col) (hi : p.currentIndent<(n:Int)) : PropertyLayout i t f ev := by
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
    exact ⟨n,a,.fresh,.json,.empty,.empty,hci.symm ▸ hi,ha,⟨pre,by rw [←hinput,hpre]⟩,
      by rw [surf_of_corr hinput hcor]; exact .nil _,hrole,hreal,empty_of_role hreal (Or.inl hrole),by rwa [hstack']⟩
lemma seq_value {i : String} {s t : ScannerState} {A : Warrant} {o : Owner} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (ha : A o) (hcu : Custody o q)
    (h : TFlowSequence o.floor .flowOut q f ev) (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd f)
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : PropertyLayout i t f ev ∧ StreamShield.Protected t := by
  have htail : L4YAML.Proofs.Acceptance.TrailingOk f.chars := ht (by cases h <;> (have hh := glit_col (show GLit ']' _ f from by assumption); omega))
  obtain ⟨a,ho,hl⟩ := seq_inside h htail
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.ordinary (.flowSeq h rfl he ht)) hs
  have hch : q.chars.head?=some '[' := by cases ho; rfl
  have hc := Option.some.inj (hh.symm.trans hch)
  subst c
  have hcol := custody_ge hcu
  have hacol := glit_col ho
  have hi := owned_prepared_floor hb ha hcu hcorr hp
  have hpcol := hcorr.col_eq
  exact ⟨init_seq path hb.depth hp hs hcorr ho hl (by omega) hi,
    StreamShield.start path hp hs hb.depth (.inl rfl) (by omega)⟩

lemma map_value {i : String} {s t : ScannerState} {A : Warrant} {o : Owner} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (ha : A o) (hcu : Custody o q)
    (h : TFlowMapping o.floor .flowOut q f ev) (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd f)
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : PropertyLayout i t f ev ∧ StreamShield.Protected t := by
  have htail : L4YAML.Proofs.Acceptance.TrailingOk f.chars := ht (by cases h <;> (have hh := glit_col (show GLit '}' _ f from by assumption); omega))
  obtain ⟨a,ho,hl⟩ := map_inside h htail
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.ordinary (.flowMap h rfl he ht)) hs
  have hch : q.chars.head?=some '{' := by cases ho; rfl
  have hc := Option.some.inj (hh.symm.trans hch)
  subst c
  have hcol := custody_ge hcu
  have hacol := glit_col ho
  have hi := owned_prepared_floor hb ha hcu hcorr hp
  have hpcol := hcorr.col_eq
  exact ⟨init_map path hb.depth hp hs hcorr ho hl (by omega) hi,
    StreamShield.start path hp hs hb.depth (.inr rfl) (by omega)⟩

lemma seq_key {i : String} {s t : ScannerState} {A : Warrant} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q)
    (h : TFlowSequence 0 .blockKey q f ev) (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd f)
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : PropertyLayout i t f ev := by
  have htail : L4YAML.Proofs.Acceptance.TrailingOk f.chars := ht (by cases h <;> (have hh := glit_col (show GLit ']' _ f from by assumption); omega))
  obtain ⟨a,ho,hl⟩ := seq_inside (embSequence (n':=q.col+1) .key h) htail
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.ordinary (.flowSeq h rfl he ht)) hs
  have hch : q.chars.head?=some '[' := by cases ho; rfl
  have hc := Option.some.inj (hh.symm.trans hch)
  subst c
  have hfloor := prepared_floor path hp (native_outside hb.depth hp)
  rw [adOf_preserves_indent,adOf_preserves_col,←hcorr.col_eq] at hfloor
  have hacol := glit_col ho
  exact init_seq path hb.depth hp hs hcorr ho hl (by omega) (by omega)

lemma map_key {i : String} {s t : ScannerState} {A : Warrant} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q)
    (h : TFlowMapping 0 .blockKey q f ev) (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd f)
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : PropertyLayout i t f ev := by
  have htail : L4YAML.Proofs.Acceptance.TrailingOk f.chars := ht (by cases h <;> (have hh := glit_col (show GLit '}' _ f from by assumption); omega))
  obtain ⟨a,ho,hl⟩ := map_inside (embMapping (n':=q.col+1) .key h) htail
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.ordinary (.flowMap h rfl he ht)) hs
  have hch : q.chars.head?=some '{' := by cases ho; rfl
  have hc := Option.some.inj (hh.symm.trans hch)
  subst c
  have hfloor := prepared_floor path hp (native_outside hb.depth hp)
  rw [adOf_preserves_indent,adOf_preserves_col,←hcorr.col_eq] at hfloor
  have hacol := glit_col ho
  exact init_map path hb.depth hp hs hcorr ho hl (by omega) (by omega)

end L4YAML.Tests.Guards.GrammarPropertyLayoutEntry
