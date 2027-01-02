module
public import L4YAML.Proofs.GrammarEquivalence.NoFlowEndAtStep
public import L4YAML.Proofs.GrammarEquivalence.RefusalEndReceipt

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.RefusalEndReceipt
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.FlowEofLeaf

lemma prefix_keys {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    FlowSync s ∧ KeyUp s := by
  induction path with
  | seed =>
    unfold scanSeed
    split
    · exact ⟨FlowSync.consumeBOM _ (FlowSync.emit _ _ (FlowSync_mk' i)),keyUp_seed_bom i⟩
    · exact ⟨FlowSync.emit _ _ (FlowSync_mk' i),keyUp_seed i⟩
  | step _ h ih =>
    exact ⟨FlowSync_scanNextToken _ _ ih.1 h,keyUp_step ih.1 ih.2 h⟩

open L4YAML.Tests.Guards.NoFlowEndAtStep in
lemma step_no_flow_eof {i : String} {s : ScannerState} {e : ScanError}
    (path : ScanPrefix i s) (h : scanNextToken s = .error e) : e.ctorIdx ≠ 33 := by
  have hp := (scanNextToken_ok (tc := true) s (prefix_keys path).2
      (fun _ _ _ _ _ => inferInstance)).ok e h
  cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl

open L4YAML.Tests.Guards.NoFlowEndAtStep in
lemma end_no_flow_eof {s : ScannerState} {e : ScanError} (h : EndError s e)
    (hf : s.flowLevel = 0) : e.ctorIdx ≠ 33 := by
  rcases h with ⟨h,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,h⟩ | ⟨_,_,_,h⟩
  · omega
  · exact Nat.ne_of_beq_eq_false rfl
  · have hp := (scanLoop_checkDanglingNode_ok (tc := true) s).ok e h
    cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl
  · have hp := (scanLoop_checkFlowValueIndent_ok (tc := true) s).ok e h
    cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl

end L4YAML.Tests.Guards.FlowEofLeaf
