module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedBodyCursor

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor

open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
namespace L4YAML.Tests.Guards.GrammarLicensedStreamRun

structure StreamBoundary (i : String) (s : ScannerState) (ready : Bool) (q : SurfPos) : Prop where
  depth : s.flowLevel=0
  aligned : skipSep q=skipSep (surf i s)
  root : ready=true → NativeFloor s=0
  suffix : q.chars <:+ (behindMark i.toList).chars

lemma directive_root {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hs : scanNextToken s=.ok (some t))
    (halign : skipSep q=skipSep (surf i s)) (hm : SLDirective q r)
    (hf : NativeFloor s=0) : NativeFloor t=0 := by
  obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
  subst d
  obtain ⟨p,c,hp,hcorr,hch⟩ := prepared_boundary path hs halign (by rfl)
  simp at hch; subst c
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hd := directive_step hp hs hpz
  have hcol : s.currentIndent≤(p.col:Int) := by
    unfold NativeFloor at hf
    omega
  have hei := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
    (L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hd)
  unfold NativeFloor at hf ⊢
  rw [hei,preprocess_keeps_owner hp hcol]
  exact hf








end L4YAML.Tests.Guards.GrammarLicensedStreamRun
