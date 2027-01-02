module
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.RefusalLocal

/-- The actual scanner's four end guards, without reproducing its token emission. -/
def EndError (s : ScannerState) (e : ScanError) : Prop :=
  (s.flowLevel > 0 ∧ e = .unterminatedFlowCollection '[' s.line) ∨
  (s.flowLevel = 0 ∧ s.directivesPresent = true ∧ e = .directiveWithoutDocument s.line) ∨
  (s.flowLevel = 0 ∧ s.directivesPresent = false ∧ scanLoop_checkDanglingNode s = .error e) ∨
  (s.flowLevel = 0 ∧ s.directivesPresent = false ∧ scanLoop_checkDanglingNode s = .ok () ∧
    scanLoop_checkFlowValueIndent s = .error e)

/-- Every real refusal is located exactly on a step or on an end guard.
Fuel exhaustion is separated because ScanRaised already rules it out. -/
def RefusalSite (i : String) (e : ScanError) : Prop :=
  ∃ s, ScanPrefix i s ∧
    (scanNextToken s = .error e ∨ (scanNextToken s = .ok none ∧ EndError s e))

lemma loop_refusal {i : String} {e : ScanError} (hne : e.ctorIdx ≠ 8) :
    ∀ fuel s, ScanPrefix i s → scanLoop s fuel = .error e → RefusalSite i e := by
  intro fuel
  induction fuel with
  | zero =>
    intro s _ h
    simp [scanLoop] at h
    subst e
    exact (hne rfl).elim
  | succ fuel ih =>
    intro s path h
    cases hn : scanNextToken s with
    | error er =>
      simp only [scanLoop, hn] at h
      cases h
      exact ⟨s,path,.inl hn⟩
    | ok opt =>
      cases opt with
      | some t =>
        simp only [scanLoop, hn] at h
        exact ih t (.step path hn) h
      | none =>
        simp only [scanLoop, hn] at h
        refine ⟨s,path,.inr ⟨hn,?_⟩⟩
        by_cases hf : s.flowLevel > 0
        · simp only [if_pos hf] at h
          cases h
          exact .inl ⟨hf,rfl⟩
        · have hz : s.flowLevel = 0 := by omega
          simp only [if_neg hf] at h
          cases hd : s.directivesPresent
          · simp only [hd, Bool.false_eq_true, if_false] at h
            cases hs : scanLoop_checkDanglingNode s with
            | error er =>
              rw [hs] at h
              cases h
              exact .inr (.inr (.inl ⟨hz,hd,hs⟩))
            | ok v =>
              cases v
              rw [hs] at h
              cases ht : scanLoop_checkFlowValueIndent s with
              | error er =>
                rw [ht] at h
                cases h
                exact .inr (.inr (.inr ⟨hz,hd,hs,ht⟩))
              | ok v => cases v; rw [ht] at h; cases h
          · simp [hd] at h
            subst e
            exact .inr (.inl ⟨hz,hd,rfl⟩)

lemma refusal_local {i : String} {e : ScanError} (h : scan i = .error e) :
    RefusalSite i e := by
  have hp := L4YAML.Tests.Guards.ScanRaised.raised h
  have hn : e.ctorIdx ≠ 8 := by
    cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl
  exact loop_refusal hn _ _ ScanPrefix.seed h

def Member (i : String) : Prop := ExactSurfaceLanguage i ∧ TraceWellFormed i



lemma prefix_input {i : String} {s : ScannerState} (path : ScanPrefix i s) : s.input = i := by
  induction path with
  | seed =>
    unfold scanSeed
    split
    · simp [ScannerState.consumeBOM,ScannerState.advance,ScannerState.emit,ScannerState.mk']
      repeat' split
      all_goals rfl
    · rfl
  | step h hn ih =>
    obtain ⟨sp,hcorr⟩ := corr_of_prefix h
    exact (scanNextToken_input hcorr hn).trans ih

lemma prefix_offset {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    s.offset ≤ i.utf8ByteSize := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨pre,hpre,hoff⟩ := hcorr.input_prefix
  rw [← prefix_input path, L4YAML.Proofs.CouplingBridge.utf8ByteSize_eq_listByteSize,
    hpre,L4YAML.Proofs.CouplingBridge.listByteSize_append,hoff]
  omega

/-- The number of successful transitions through any actual prefix is bounded by
its byte offset; replaying that prefix consumes exactly that much loop fuel. -/
lemma prefix_receipt {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    ∃ n, n ≤ s.offset ∧ ∀ fuel, n ≤ fuel →
      scanLoop (scanSeed i) fuel = scanLoop s (fuel - n) := by
  induction path with
  | seed => exact ⟨0,Nat.zero_le _,fun _ _ => by simp⟩
  | @step a b path hstep ih =>
    obtain ⟨n,hn,h⟩ := ih
    have hp := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress a b hstep
    refine ⟨n+1,by omega,?_⟩
    intro fuel hf
    rw [h fuel (by omega : n ≤ fuel)]
    have he : fuel - n = (fuel - (n+1)) + 1 := by omega
    rw [he]
    simp only [scanLoop,hstep]

lemma end_error_propagates {s : ScannerState} {e : ScanError}
    (hn : scanNextToken s = .ok none) (h : EndError s e) (fuel : Nat) :
    scanLoop s (fuel+1) = .error e := by
  rcases h with ⟨hf,rfl⟩ | ⟨hf,hd,rfl⟩ | ⟨hf,hd,hc⟩ | ⟨hf,hd,hc,hv⟩
  · simp [scanLoop,hn,hf]
  · simp [scanLoop,hn,hf,hd]
  · simp [scanLoop,hn,hf,hd,hc]
  · simp [scanLoop,hn,hf,hd,hc,hv]

lemma site_implies_refusal {i : String} {e : ScanError} (h : RefusalSite i e) :
    scan i = .error e := by
  obtain ⟨s,path,h⟩ := h
  obtain ⟨n,hn,hr⟩ := prefix_receipt path
  have hm := prefix_offset path
  change scanLoop (scanSeed i) ((i.utf8ByteSize + 1) * 4) = .error e
  rw [hr _ (by omega : n ≤ (i.utf8ByteSize + 1) * 4)]
  let f := (i.utf8ByteSize + 1) * 4 - n - 1
  have he : (i.utf8ByteSize + 1) * 4 - n = f+1 := by dsimp [f]; omega
  rw [he]
  rcases h with h | ⟨h,hend⟩
  · simp [scanLoop,h]
  · exact end_error_propagates h hend f



end L4YAML.Tests.Guards.RefusalLocal
