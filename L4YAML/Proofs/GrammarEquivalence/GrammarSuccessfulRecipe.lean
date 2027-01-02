module
public import L4YAML.Proofs.GrammarEquivalence.GrammarAcceptancePlan

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarAcceptancePlan
namespace L4YAML.Tests.Guards.GrammarSuccessfulRecipe

/-- Invert the real scanner's successful step into the exact dispatch receipt;
we need not construct successful steps in order to preserve the source cut. -/
lemma recipe_of_success {s : ScannerState} {out : Option ScannerState}
    (h : scanNextToken s = .ok out) : Recipe s out := by
  cases hp : scanNextToken_preprocess s with
  | error e => simp [scanNextToken,bind,Except.bind,hp] at h
  | ok x =>
    cases x with
    | none =>
      simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp] at h
      subst out; exact .endOfInput hp
    | some pc =>
      obtain ⟨p,c⟩ := pc
      cases hd : scanNextToken_checkDanglingNode s p with
      | error e => simp [scanNextToken,bind,Except.bind,hp,hd] at h
      | ok u =>
        cases u
        cases hi : scanNextToken_checkFlowValueIndent s p with
        | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi] at h
        | ok u =>
          cases u
          have landing : LandingGuards s p := ⟨hd,hi⟩
          cases hs : scanNextToken_dispatchStructural p c with
          | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs] at h
          | ok x =>
            cases x with
            | some t =>
              simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hd,hi,hs] at h
              subst out; exact .structural hp landing hs
            | none =>
              cases hn : scanNextToken_checkNoPendingDirectives p with
              | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs,hn] at h
              | ok u =>
                cases u
                cases hb : scanNextToken_checkBareDocument p with
                | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs,hn,hb] at h
                | ok u =>
                  cases u
                  have content : ContentGuards p := ⟨hn,hb⟩
                  cases hf : scanNextToken_dispatchFlowIndicators (adOf p) c with
                  | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs,hn,hb,hf] at h
                  | ok x =>
                    cases x with
                    | some t =>
                      simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hd,hi,hs,hn,hb,hf] at h
                      subst out; exact .flow hp landing hs content hf
                    | none =>
                      cases hk : scanNextToken_dispatchBlockIndicators (adOf p) c with
                      | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs,hn,hb,hf,hk] at h
                      | ok x =>
                        cases x with
                        | some t =>
                          simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hd,hi,hs,hn,hb,hf,hk] at h
                          subst out; exact .indicator hp landing hs content hf hk
                        | none =>
                          cases ha : scanNextToken_checkAdjacentValue (adOf p) c with
                          | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs,hn,hb,hf,hk,ha] at h
                          | ok u =>
                            cases u
                            cases hc : scanNextToken_dispatchContent (adOf p) c with
                            | error e => simp [scanNextToken,bind,Except.bind,hp,hd,hi,hs,hn,hb,hf,hk,ha,hc] at h
                            | ok t =>
                              simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hd,hi,hs,hn,hb,hf,hk,ha,hc] at h
                              subst out; exact .content hp landing hs content hf hk ha hc

/-- The exact original scanner theorem factors along actual successful prefixes.
No preservation proof is required to manufacture scanner success, and local
refusal exclusion has no circular successful-step premise. -/
structure SuccessfulCut (I : String → ScannerState → Prop) : Prop where
  seed : ∀ i, Member i → I i (scanSeed i)
  preserve : ∀ i s t, Member i → ScanPrefix i s → I i s → scanNextToken s = .ok (some t) → I i t
  noStepRefusal : ∀ i s e, Member i → ScanPrefix i s → I i s → scanNextToken s ≠ .error e
  noEndRefusal : ∀ i s e, Member i → ScanPrefix i s → I i s → scanNextToken s = .ok none → ¬ EndError s e




end L4YAML.Tests.Guards.GrammarSuccessfulRecipe
