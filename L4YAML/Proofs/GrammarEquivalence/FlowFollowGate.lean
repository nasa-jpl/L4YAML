module
public import L4YAML.Proofs.Output.EmitterScannability.ScanSteps
public import L4YAML.Proofs.Scanner.FlowAdjacency
public import L4YAML.Proofs.Scanner.ScannerAllowDirectives
public import L4YAML.Proofs.Scanner.DirectiveReplay
public import L4YAML.Proofs.Scanner.FlowIndentStable

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.EmitterScannability
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerAllowDirectives
namespace L4YAML.Tests.Guards.FlowFollowGate

/-- The only successful next character after a completed flow value:
a comma, matching-close candidate, or a genuine value indicator. -/
def FollowChar (p : ScannerState) (c : Char) : Prop :=
  c = ',' ∨ c = ']' ∨ c = '}' ∨ (c = ':' ∧ isValueCandidate p = true)

lemma follow_char_of_adjacency {p : ScannerState} {c : Char} {t : YamlToken}
    (hf : p.inFlow = true) (hl : lastRealTokenVal? p.tokens = some t)
    (hd : t.completesFlowValue = true)
    (h : scanNextToken_checkFlowAdjacency p c = .ok ()) : FollowChar p c := by
  by_cases h1 : c = ','
  · exact .inl h1
  by_cases h2 : c = ']'
  · exact .inr (.inl h2)
  by_cases h3 : c = '}'
  · exact .inr (.inr (.inl h3))
  by_cases h4 : c = ':'
  · by_cases h5 : isValueCandidate p = true
    · exact .inr (.inr (.inr ⟨h4,h5⟩))
    · have hn := notCompletes_of_checkFlowAdjacency_ok_nodeStart h hf ⟨h1,h2,h3⟩
        (fun _ => by cases hv : isValueCandidate p <;> simp_all) t hl
      rw [hd] at hn
      cases hn
  · have hn := notCompletes_of_checkFlowAdjacency_ok h hf ⟨h1,h4,h2,h3⟩ t hl
    rw [hd] at hn
    cases hn

lemma structural_none_after_flow {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q)) (hf : p.inFlow = true)
    (had : p.allowDirectives = false) :
    scanNextToken_dispatchStructural p c = .ok none := by
  cases hst : scanNextToken_dispatchStructural p c with
  | error e =>
    have hh := hscan
    unfold scanNextToken at hh
    simp only [bind, Except.bind, hpre,
      scanNextToken_ok_checkDanglingNode hpre hscan,
      scanNextToken_ok_checkFlowValueIndent hpre hscan,hst] at hh
    cases hh
  | ok o =>
    cases o with
    | none => rfl
    | some x => exact (dispatchStructural_inFlow_no_success p x c hf had hst).elim

lemma no_pending_of_structural_none {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hst : scanNextToken_dispatchStructural p c = .ok none) :
    p.directivesPresent = false := by
  by_cases hd : p.directivesPresent = true
  · have hh := hscan
    unfold scanNextToken at hh
    simp [bind, Except.bind, hpre,
      scanNextToken_ok_checkDanglingNode hpre hscan,
      scanNextToken_ok_checkFlowValueIndent hpre hscan,hst,scanNextToken_checkNoPendingDirectives,hd] at hh
  · cases he : p.directivesPresent <;> simp_all


open L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum

/-- At a reachable non-directive prefix whose last token completes a flow
value, the directives flag is down. -/
lemma allow_false_of_last_complete {input : String} {s : ScannerState} {t : YamlToken}
    (path : ScanPrefix input s) (hdp : s.directivesPresent = false)
    (ht : lastRealTokenVal? s.tokens = some t) (hcomplete : t.completesFlowValue = true) :
    s.allowDirectives = false := by
  have hr := lastReal_of_prefix path hdp
  have hoff := allowReplay_of_prefix path
  unfold AllowReplay at hoff
  obtain ⟨a,b,he⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by have := hr.1; omega)
  have hb : b.val ≠ .placeholder := by
    have hlast := hr.2
    rw [he] at hlast
    simp only [Array.size_push,Nat.add_sub_cancel] at hlast
    rw [push_getElem!_top] at hlast
    exact hlast
  rw [he,lastRealTokenVal_push hb] at ht
  obtain rfl := Option.some.inj ht
  unfold vals at hoff
  rw [he,show toks (a.push b) = toks a ++ [b.val] from by simp [toks],allowRun_snoc] at hoff
  rw [hoff]
  cases hv : b.val <;> simp_all [allowStep,YamlToken.completesFlowValue]


def FollowToken (t : YamlToken) : Prop :=
  t = .flowEntry ∨ t = .flowSequenceEnd ∨ t = .flowMappingEnd ∨ t = .value

/-- After a completed value in flow the actual successful step ends in a
separator, a flow close or a value marker. It cannot emit a node head. -/
lemma emits_delimiter_of_successful_step {s p q : ScannerState} {c : Char} {t : YamlToken}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hf : p.inFlow = true) (had : p.allowDirectives = false)
    (hl : lastRealTokenVal? p.tokens = some t)
    (hd : t.completesFlowValue = true) :
    ∃ u, (vals q).getLast? = some u ∧ FollowToken u := by
  have hst := structural_none_after_flow hpre hscan hf had
  have hnd := no_pending_of_structural_none hpre hscan hst
  have hcheck := checkFlowAdjacency_ok_of_scanNextToken_ok hpre hst
    (s_ad := p) (by simp [had]) hnd hscan
  have hallowed := follow_char_of_adjacency hf hl hd hcheck
  have hlev : (p.flowLevel == 0) = false := by
    have hp : 0 < p.flowLevel := by simpa [ScannerState.inFlow] using hf
    exact beq_eq_false_iff_ne.mpr (by omega)
  have hh := hscan
  unfold scanNextToken at hh
  simp only [bind,Except.bind,hpre,scanNextToken_ok_checkDanglingNode hpre hscan,
    scanNextToken_ok_checkFlowValueIndent hpre hscan,hst,
    scanNextToken_checkNoPendingDirectives_ok p hnd,
    scanNextToken_checkBareDocument_ok_of_inFlow p hf,had, Bool.false_eq_true, ↓reduceIte] at hh
  rcases hallowed with rfl | rfl | rfl | ⟨rfl,hvc⟩
  · unfold scanNextToken_dispatchFlowIndicators at hh
    simp only [hcheck, bind, Except.bind] at hh
    cases hfe : scanFlowEntry p with
    | error e => simp [hlev,hfe] at hh
    | ok q' =>
      simp [hlev,hfe,pure,Except.pure] at hh
      subst q
      refine ⟨.flowEntry,?_,Or.inl rfl⟩
      rw [show vals q' = vals p ++ [.flowEntry] from by simp [vals,toks,L4YAML.Proofs.StreamAccum.scanFlowEntry_tokens hfe]]
      simp
  · unfold scanNextToken_dispatchFlowIndicators at hh
    simp only [hcheck, bind, Except.bind] at hh
    by_cases hstack : p.flowStack.back? = some true
    · cases hv : validateFlowClose (scanFlowSequenceEnd p) with
      | error e => simp [hlev,hstack,hv] at hh
      | ok _ =>
        simp [hlev,hstack,hv,pure,Except.pure] at hh
        subst q
        refine ⟨.flowSequenceEnd,?_,Or.inr (.inl rfl)⟩
        simp [vals,toks,scanFlowSequenceEnd_tokens]
    · simp [hlev,hstack] at hh
  · unfold scanNextToken_dispatchFlowIndicators at hh
    simp only [hcheck, bind, Except.bind] at hh
    by_cases hstack : p.flowStack.back? = some false
    · cases hv : validateFlowClose (scanFlowMappingEnd p) with
      | error e => simp [hlev,hstack,hv] at hh
      | ok _ =>
        simp [hlev,hstack,hv,pure,Except.pure] at hh
        subst q
        refine ⟨.flowMappingEnd,?_,Or.inr (.inr (.inl rfl))⟩
        simp [vals,toks,scanFlowMappingEnd_tokens]
    · simp [hlev,hstack] at hh
  · unfold scanNextToken_dispatchFlowIndicators at hh
    simp only [hcheck, bind, Except.bind] at hh
    cases hv : scanValue p with
    | error e => simp [scanNextToken_dispatchBlockIndicators,hvc,hv,pure,Except.pure,bind,Except.bind] at hh
    | ok q' =>
      simp [scanNextToken_dispatchBlockIndicators,hvc,hv,pure,Except.pure,bind,Except.bind] at hh
      subst q
      exact ⟨.value,by simp [scanValue_vals p q' hv],Or.inr (.inr (.inr rfl))⟩

lemma emits_delimiter_of_reachable_complete {input : String} {s p q : ScannerState}
    {c : Char} {t : YamlToken} (path : ScanPrefix input s)
    (hdp : s.directivesPresent = false) (hf : s.inFlow = true)
    (hl : lastRealTokenVal? s.tokens = some t) (hd : t.completesFlowValue = true)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q)) :
    ∃ u, (vals q).getLast? = some u ∧ FollowToken u := by
  have ha := allow_false_of_last_complete path hdp hl hd
  have hp := preprocess_preserves_allowDirectives s p c hpre
  have hreal := lastReal_of_prefix path hdp
  have hind := L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow hf hpre
  have hlp := preprocess_lastRealTokenVal_of_indents_eq hind hreal hpre
  have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hfp : p.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hf
  exact emits_delimiter_of_successful_step hpre hscan hfp (hp.trans ha) (hlp.trans hl) hd

end L4YAML.Tests.Guards.FlowFollowGate
