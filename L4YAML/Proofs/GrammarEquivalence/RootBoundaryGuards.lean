module
public import L4YAML.Proofs.GrammarEquivalence.SecondPropertyClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.ScalarWalkColFloor
open L4YAML.Tests.Guards.CompletedDanglingColon
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.ExplicitLineClosure
open L4YAML.Proofs.IndentStackBase
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Tests.Guards.PropertyReservation
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.DanglingContentRelay
namespace L4YAML.Tests.Guards.RootBoundaryGuards

/-- Any successful preprocessing step that closes the entire block stack
lands on a document marker, not on a new ordinary root. -/
lemma root_unwind_boundary {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hs : 1 < s.indents.size) (hp : p.indents.size ≤ 1) :
    p.col = 0 ∧ atDocumentBoundary p = true := by
  have hb := (preprocess_base hpre (base_of_prefix path)).currentIndent_of_size_le_one hp
  rcases preprocess_indents_or_boundary hpre with h | h | h
  · rw [h] at hp; omega
  · rw [hb] at h; omega
  · exact ⟨atDocumentBoundary_col h,h⟩

lemma root_unwind_dispatch {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hs : 1 < s.indents.size) (hp : p.indents.size ≤ 1) :
    (atDocumentStart p = true ∧ q = scanDocumentStart p) ∨
      (atDocumentEnd p = true ∧ scanDocumentEnd p = .ok q) := by
  obtain ⟨hcol,hb⟩ := root_unwind_boundary path hpre hs hp
  unfold scanNextToken at hstep
  rw [hpre] at hstep
  simp only [bind,Except.bind] at hstep
  split at hstep
  · contradiction
  · split at hstep
    · contradiction
    · split at hstep
      · contradiction
      · rename_i r hr
        rcases L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.dispatchStructural_of_boundary hcol hb hr with
          ⟨hds,he⟩ | ⟨hde,r',hde',he⟩
        · rw [he] at hstep
          exact .inl ⟨hds,(Option.some.inj (Except.ok.inj hstep)).symm⟩
        · rw [he] at hstep
          obtain rfl := Option.some.inj (Except.ok.inj hstep)
          exact .inr ⟨hde,hde'⟩

/-- A completed scalar or flow node at the sentinel stack cannot begin
another ordinary document after a break. The actual successful step must
take structural dispatch. -/
lemma root_complete_break_structural {input : String} {s p q : ScannerState} {c : Char} {t : YamlToken}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hbase : s.indents.size ≤ 1) (hf : p.inFlow = false)
    (hr : LastTokenReal s.tokens) (hflag : p.simpleKeyAllowed = true)
    (ht : lastRealTokenVal? s.tokens = some t) (hc : t.completesFlowValue = true) :
    scanNextToken_dispatchStructural p c = .ok (some q) := by
  obtain ⟨hl,hi⟩ := preprocess_lastRealTokenVal_of_indents_le_one hbase hr hpre
  have hpb := preprocess_base hpre (base_of_prefix path)
  have hone : p.indents.size = 1 := by
    have hh := hpb.size_pos
    rw [hi] at hh ⊢; omega
  have hind : (p.indents.any fun e => e.column == (p.col : Int)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,hi',he⟩ := Array.any_eq_true.mp h
    have he0 : i = 0 := by omega
    subst i
    have he' : p.indents[0] = {column := -1, isSequence := false} := by
      have hh := hpb
      unfold SentinelBase at hh
      rw [Array.getElem?_eq_getElem hi'] at hh
      exact Option.some.inj hh
    rw [he'] at he
    simp at he
  have hbad : scanNextToken_checkBareDocument p ≠ .ok () := by
    simp [scanNextToken_checkBareDocument,hf,hflag,hind,hl,ht,hc]
  cases hstr : scanNextToken_dispatchStructural p c with
  | error e =>
    unfold scanNextToken at hstep
    rw [hpre] at hstep
    simp only [bind,Except.bind] at hstep
    split at hstep
    · contradiction
    · split at hstep
      · contradiction
      · rw [hstr] at hstep; cases hstep
  | ok r =>
    cases r with
    | none => exact (hbad (block_step_bare hstep hpre hstr)).elim
    | some z =>
      unfold scanNextToken at hstep
      rw [hpre] at hstep
      simp only [bind,Except.bind] at hstep
      split at hstep
      · contradiction
      · split at hstep
        · contradiction
        · rw [hstr] at hstep
          exact congrArg (fun a : ScannerState => Except.ok (some a)) (Option.some.inj (Except.ok.inj hstep))


end L4YAML.Tests.Guards.RootBoundaryGuards
