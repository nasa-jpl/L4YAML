module
public import L4YAML.Proofs.GrammarEquivalence.DanglingContentRelay

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.ExplicitLineClosure
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.DanglingStepCases

/-- The exact successful landing from a dangling property park is on its
same line and preserves its token array, indentation and reservation. -/
lemma dangling_stale_landing {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : LastTokenReal s.tokens) (hd : danglingNodePos? s ≠ none) :
    p.line = s.line ∧ s.col ≤ p.col ∧ p.tokens = s.tokens ∧
      p.indents = s.indents ∧ p.simpleKey = s.simpleKey ∧ p.inFlow = false := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hc : 0 < sp.col := by rw [hcorr.col_eq]; exact hcol
  have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hf' : p.inFlow = false := by simpa [ScannerState.inFlow,hlev] using hf
  have hsflag := successful_dangling_next hd hpre hstep
  obtain ⟨mid,ws,land,hcases,_,_,_,_,_⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  rcases hcases with ⟨_,_,_,hland⟩ | ⟨_,hline,hind,hstale,_⟩
  · have hh := (hland (by omega) hf').2.2.1
    rw [hh] at hsflag; cases hsflag
  · have hh := hline hnic hr
    have hst := hstale hnic hska
    exact ⟨hh.1,preprocess_col_same hpre hh.1,hst.2.1,hind hnic,hst.1,hf'⟩

lemma flow_from_block_open_only {s q : ScannerState} {c : Char}
    (hf : s.inFlow = false)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some q)) :
    c = '[' ∨ c = '{' := by
  have hl : s.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals try contradiction
  all_goals simp_all

/-- The scanner's real next step from a dangling property park cannot
introduce a structural marker, block dash, explicit key, or flow closer.
The only alternatives are ordinary content, opening one flow collection,
or the colon's value processing. -/
lemma dangling_property_next_cases {input : String} {s p q : ScannerState} {c : Char} {t : PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : LastTokenReal s.tokens) (hd : danglingNodePos? s ≠ none)
    (ht : lastRealToken? s.tokens = some t) (htp : t.val.isNodeProperty = true) (htl : t.pos.line = s.line) :
    scanNextToken_dispatchContent (adOf p) c = .ok q ∨
    ((c = '[' ∨ c = '{') ∧ scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q)) ∨
    (c = ':' ∧ scanValue (adOf p) = .ok q) := by
  obtain ⟨hline,hc,htok,hind,hkey,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have hadf := hadflow.trans hpf
  have hpLast : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
    rw [hadtok,htok,hadline,hline]
    exact L4YAML.Proofs.PropsRunLineCoupling.lastTokenIsNodePropertyOnLine_of_last ht htp htl
  obtain ⟨p',c',he,harms⟩ := step_arms hstep
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · have hz := structural_some_col hstr
    omega
  · exact .inr (.inl ⟨flow_from_block_open_only hadf hflow,hflow⟩)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,hb⟩ | ⟨_,hb⟩ | ⟨hc,hb⟩
    · have hfalse := scanBlockEntry_ok_sameLine_false hb hadf
      simp [hpLast] at hfalse
    · have hfalse := scanKey_ok_sameLine_false hb hadf
      simp [hpLast] at hfalse
    · exact .inr (.inr ⟨hc,hb⟩)
  · exact .inl hcontent



end L4YAML.Tests.Guards.DanglingStepCases
