module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessQuoteUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeAnchor
public import L4YAML.Proofs.Production.NodeProduction
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessfulRecipe
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarSourceQuote

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeQuoteSpan
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe


open L4YAML.Tests.Guards.GrammarSourceQuote
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
namespace L4YAML.Tests.Guards.GrammarSuccessAnchorUntil


lemma anchor_shape_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some '&') :
    a=b ∧ ps=rs ∧ v=.mid ∧ SCNsAnchorProperty q r := by
  cases h with
  | neutral h hn hp hne hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ =>
      obtain ⟨d,hd,he⟩ := hout rfl
      have hdc := Option.some.inj (hd.symm.trans hc)
      subst d; simp at he
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst ch; exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hc
    | quotedSingle h _ _ | quotedDouble h _ => cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc
    | anchor h => cases hp; exact ⟨rfl,rfl,rfl,h⟩
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> simp at hc

/-- Successful native anchor consumes the original grammar span and yields
the correct property role. The anchor name set update cannot move the cursor. -/
lemma native_anchor_span {p t : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some '&') (hg : SCNsAnchorProperty q r)
    (hd : scanNextToken_dispatchContent p '&'=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=.mid ∧ LastTokenReal t.tokens := by
  obtain ⟨z,hz,_,hcorr⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchorProp_prod p q hc hpk hd
  cases anchor_det hg hz
  obtain ⟨name,htok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hd
  refine ⟨hcorr,?_,?_⟩
  · unfold nativeRole; rw [htok,lastRealTokenVal_push (by simp)]; rfl
  · rw [htok]; exact lastTokenReal_push (by simp)


end L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
