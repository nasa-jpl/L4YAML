module
public import L4YAML.Proofs.GrammarEquivalence.StreamShield
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutNativeStep
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutScheduleNative
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutKeyProgram

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarLayoutNativeCut
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarLayoutEntry

lemma owned_prepared_floor {i : String} {s p : ScannerState} {A : Warrant} {o : Owner} {q : SurfPos} {c : Char}
    (hb : AtBoundary i s A q) (ha : A o) (hcu : Custody o q)
    (hc : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    p.currentIndent < (o.floor:Int) := by
  have hf := (prepared_floor_at_custody (hb.env _ ha) hcu hb.aligned hc hp).1
  unfold NativeFloor at hf
  rw [adOf_preserves_indent] at hf
  omega

lemma seq_value {i : String} {s t : ScannerState} {A : Warrant} {o : Owner} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (ha : A o) (hcu : Custody o q)
    (h : TFlowSequence o.floor .flowOut q f ev) (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd f)
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : NativeLayout i t f ∧ StreamShield.Protected t := by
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
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : NativeLayout i t f ∧ StreamShield.Protected t := by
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
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : NativeLayout i t f := by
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
    (ht : TrailingEnd f) (hs : scanNextToken s=.ok (some t)) : NativeLayout i t f := by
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

end L4YAML.Tests.Guards.GrammarLayoutEntry
