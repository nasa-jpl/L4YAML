module
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutStreamRun

@[expose] public section
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedHere L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.PreprocessProduction

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutStreamRun L4YAML.Tests.Guards.GrammarLayoutNativeCut
open L4YAML.Tests.Guards.GrammarRoute L4YAML.Tests.Guards.GrammarStreamClosure
open L4YAML.Proofs.FlowSync

namespace L4YAML.Tests.Guards.StreamFusion

/-- Same native state on both sides, including before a failing dispatch. -/
structure Joint (i : String) (s : ScannerState) : Prop where
  reached : ScanPrefix i s
  owner : Inside i s ∨ (s.flowLevel=0 ∧ Outside i s ∧ Gate s)
  layout : RStreamCursor i s

lemma joint {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Joint i s := by
  induction path with
  | seed => exact ⟨.seed, classify_clean hm .seed, stream_seed hm⟩
  | step path hs ih =>
    exact ⟨.step ih.reached hs, classify_clean hm (.step ih.reached hs),
      stream_step hm ih.reached ih.layout hs⟩

lemma Joint.flow {i : String} {s : ScannerState} (j : Joint i s) (hf : s.inFlow=true) :
    Inside i s ∧ ∃ r, NativeLayout i s r := by
  constructor
  · rcases j.owner with h|⟨hz,_⟩
    · exact h
    simp [ScannerState.inFlow,hz] at hf
  cases j.layout with
  | boundary hb _ _ => simp [ScannerState.inFlow,hb.depth] at hf
  | body _ _ _ hcur _ _ _ =>
    cases hcur with
    | block hb _ _ _ _ _ => simp [ScannerState.inFlow,hb.depth] at hf
    | flow _ _ hLayout _ _ _ => exact ⟨_,hLayout.1⟩
    | key _ _ _ hb _ _ _ _ _ _ _ _ => simp [ScannerState.inFlow,hb.depth] at hf
    | keyFlow _ _ _ _ _ hLayout _ _ _ _ _ _ _ _ => exact ⟨_,hLayout⟩

lemma Joint.floor {i : String} {s p : ScannerState} {c : Char} (j : Joint i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hf : p.inFlow=true) :
    p.currentIndent < (p.col:Int) := by
  have hs : s.inFlow=true := by
    simp only [ScannerState.inFlow, preprocess_preserves_flowLevel _ _ _ hp] at hf
    exact hf
  obtain ⟨_,_,h⟩ := j.flow hs
  exact (layout_prepared j.reached hs h hp).2

end L4YAML.Tests.Guards.StreamFusion
