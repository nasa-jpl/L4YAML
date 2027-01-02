module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
namespace L4YAML.Tests.Guards.GrammarPlainDispatchAccept

lemma first_dispatch {s : ScannerState} {q m : SurfPos} {c : Char}
    (hf : s.inFlow=true) (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c)
    (hg : PlainFirstOk true q m) :
    canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true ∧
    c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  cases hg with
  | nonIndicator ch rest col hSafe hInd =>
    have hp := (peek_of_corr hc).1
    have he := Option.some.inj (hp.symm.trans hpk)
    subst c
    obtain ⟨hnw,hnb,hfi,hpr,hbom⟩ := isPlainSafe_facts hSafe
    have hnd : ¬(ch='-' ∨ ch='?' ∨ ch=':') := by rintro (rfl|rfl|rfl) <;> contradiction
    refine ⟨by simp [hf,canStartPlainScalarBool,hnd,hInd,hnw,hnb,hpr,bne,hbom],?_,?_,?_,?_,?_,?_,?_⟩
    all_goals intro he; subst ch; contradiction
  | indicator ch next rest col hInd hSafe =>
    have hp := (peek_of_corr hc).1
    have he := Option.some.inj (hp.symm.trans hpk)
    subst c
    obtain ⟨hnw,hnb,hfi,hpr,hbom⟩ := isPlainSafe_facts hSafe
    have hpk' : s.peekAt? 1 = some next := by rw [peekAt_of_corr hc]; rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [hf,canStartPlainScalarBool,hInd,hpk',hnw,hnb,hfi,hpr,bne,hbom]
    all_goals rcases hInd with rfl|rfl|rfl <;> decide

/-- Actual native content dispatch for an original flow-key plain scalar,
including its real inline separator (the endpoint may borrow white). -/
lemma native_flow_key_plain {s : ScannerState} {q m : SurfPos} {n : Nat} {c : Char}
    (hf : s.inFlow = true) (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c)
    (hg : SNsPlain n .flowKey q m) (hstop : FStop n .flowKey m)
    (hdoc : s.col=0 → atDocumentBoundary s=false) :
    ∃ t p, GStar SSWhite m p ∧ scanNextToken_dispatchContent s c = .ok t ∧
      ScannerSurfCorr t p ∧ nativeRole t=.yaml ∧ LastTokenReal t.tokens := by
  obtain ⟨p,hsep,hl⟩ := hstop
  have hw := GOpt_sepInLine_to_gstar (show GOpt SSeparateInLine m p from hsep)
  have hder := flow_one_line_ok (Or.inr rfl) hg
  have hfirst := by
    cases hder with | mk _ _ he _ => exact first_dispatch hf hc hpk he
  obtain ⟨hcan,ha,hb,ht,hpipe,hgt,hdq,hsq⟩ := hfirst
  have hder' : PlainOneLineOk s.inFlow q m := by rwa [hf]
  have hl' : PlainStopOk s.inFlow false p.chars := by rw [hf]; exact lit_stop_ok hl
  obtain ⟨t,text,hscan,hcorr,htoks⟩ := scanPlainScalar_accepts s hc hder' hw hl' (by simp) hdoc
  refine ⟨t,p,hw,?_,hcorr,role_after_push htoks (by simp),?_⟩
  · simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,ha,hb,ht,hpipe,hgt,hdq,hsq,hcan,hscan]
  · rw [htoks]; exact lastTokenReal_push (by simp)


end L4YAML.Tests.Guards.GrammarPlainDispatchAccept
