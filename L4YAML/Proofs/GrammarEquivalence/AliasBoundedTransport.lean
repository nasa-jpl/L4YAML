module
public import L4YAML.Proofs.GrammarEquivalence.ContentFrontierClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.ContentFrontierClosure
namespace L4YAML.Tests.Guards.AliasBoundedTransport
set_option maxHeartbeats 4000000

/-- Item 931's bounded token reading is exact on a reachable right landing:
preprocessing kept the stack and appended either zero or exactly two
placeholders. The unbounded surrogate is deliberately not used. -/
lemma propLast_right_bounded {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hr : p.currentIndent < (p.col : Int))
    (hpl : PropLast s) :
    s.allowDirectives = false ∧
      ∃ a, lastRealTokenBefore? p.tokens p.tokens.size = some a ∧ a.val.isNodeProperty = true := by
  have hdp : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.2
  have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
  have hreal := lastReal_of_prefix B.2.2.1 hdp
  obtain ⟨u,hu,hup⟩ := hpl
  have hrreal : lastRealToken? s.tokens = some u := by
    obtain ⟨ts,a,hts⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by
      intro h; rw [Array.eq_empty_of_size_eq_zero h] at hu; cases hu)
    rw [hts,Array.back?_push] at hu
    obtain rfl := Option.some.inj hu
    rw [hts]
    exact lastRealToken_push (by intro h; rw [h] at hup; cases hup)
  refine ⟨hdir,u,?_,hup⟩
  change lastRealToken? p.tokens = some u
  rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
  · rw [he]; exact hrreal
  · rw [he,lastRealToken_push_two_ph_of_real ha ha hreal]
    exact hrreal

/-- This is precisely the new AliasOnProp conjunct proposed in item 931,
stated structurally on the current merged base (#804). -/
def BoundedAliasOnProp (s p : ScannerState) (c : Char) : Prop :=
  s.allowDirectives = false ∧ c = '*' ∧
    ∃ a, lastRealTokenBefore? p.tokens p.tokens.size = some a ∧ a.val.isNodeProperty = true

/-- All old content owed is paid once the bounded alias producer is excluded.
The actual #806 producer can consume this without a new observation or axiom. -/
lemma content_owed_alias_exclusion_complete {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hn : ¬ NodeLast s)
    (ho : ContentOwed ⟨input.toList,0⟩ s p c) :
    BoundedAliasOnProp s p c := by
  obtain ⟨rfl,hpl⟩ := content_owed_only_alias B hp hc hn ho
  have hr : p.currentIndent < (p.col : Int) := by
    rcases ho with ⟨hr,_⟩ | ⟨hle,hres⟩
    · exact hr
    · exact (content_left_residue_refuted B hp hc hle hres).elim
  obtain ⟨hd,h⟩ := propLast_right_bounded B hp hc hr hpl
  exact ⟨hd,rfl,h⟩


end L4YAML.Tests.Guards.AliasBoundedTransport
