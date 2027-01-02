module
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeQuoteSpan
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
namespace L4YAML.Tests.Guards.GrammarSuccessQuoteUntil

lemma quote_structural_no_some {p t : ScannerState} {c : Char}
    (hpk : p.peek?=some c) (hc : QuoteChar c) :
    scanNextToken_dispatchStructural p c ≠ .ok (some t) := by
  have hz : p.peekAt? 0=p.peek? := rfl
  have hmark : atDocumentStart p=false ∧ atDocumentEnd p=false := by
    rcases hc with rfl|rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
  rcases hc with rfl|rfl <;>
    simp [scanNextToken_dispatchStructural,pure,Except.pure,hmark.1,hmark.2] <;>
    split <;> simp

lemma quote_flow_no_some {p t : ScannerState} {c : Char} (hc : QuoteChar c) :
    scanNextToken_dispatchFlowIndicators p c ≠ .ok (some t) := by
  rcases hc with rfl|rfl <;>
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure] <;>
    split <;> simp

lemma quote_block_no_some {p t : ScannerState} {c : Char} (hc : QuoteChar c) :
    scanNextToken_dispatchBlockIndicators p c ≠ .ok (some t) := by
  rcases hc with rfl|rfl <;> simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure]

/-- A successful actual quote step necessarily used the content dispatch,
without assuming any of the earlier scanner guards succeeded independently. -/
lemma successful_quote_dispatch {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (h : scanNextToken s=.ok (some t)) : scanNextToken_dispatchContent (adOf p) c=.ok t := by
  have hpk := preprocess_peek_eq s p c hp
  cases recipe_of_success h with
  | structural hpre _ hstr =>
    rw [hp] at hpre; cases hpre
    exact (quote_structural_no_some hpk hc hstr).elim
  | flow hpre _ _ _ hfl =>
    rw [hp] at hpre; cases hpre
    exact (quote_flow_no_some hc hfl).elim
  | indicator hpre _ _ _ _ hbl =>
    rw [hp] at hpre; cases hpre
    exact (quote_block_no_some hc hbl).elim
  | content hpre _ _ _ _ _ _ he =>
    rw [hp] at hpre; cases hpre; exact he

/-- Successful native quote dispatch returns the exact grammar endpoint and
real token, regardless of the lexical grammar's context and floor index. -/
lemma dispatch_quote_span {p t : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some c) (hg : QuoteLex c q r)
    (hd : scanNextToken_dispatchContent p c=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=.json ∧ LastTokenReal t.tokens := by
  cases hg with
  | double hq =>
    cases hscan : scanDoubleQuoted p with
    | error e => simp [scanNextToken_dispatchContent,bind,Except.bind,hscan] at hd
    | ok u =>
      have hcorr := dq_native_span hc hpk hq hscan
      obtain ⟨v,htok⟩ := L4YAML.Proofs.StreamAccum.scanDoubleQuoted_tokens hscan
      let w := if u.simpleKey.possible then {u with simpleKey := {u.simpleKey with endLine := u.line}} else u
      have he : t=w := by simpa [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,w] using hd.symm
      subst t
      have hw : w.tokens=u.tokens := by unfold w; split <;> rfl
      refine ⟨?_,?_,?_⟩
      · unfold w; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
      · unfold nativeRole; rw [hw,htok,lastRealTokenVal_push (by simp)]; rfl
      · rw [hw,htok]; exact lastTokenReal_push (by simp)
  | single hq hstop =>
    cases hscan : scanSingleQuoted p with
    | error e => simp [scanNextToken_dispatchContent,bind,Except.bind,hscan] at hd
    | ok u =>
      have hcorr := sq_native_span hc hpk hq hstop hscan
      obtain ⟨v,htok⟩ := L4YAML.Proofs.StreamAccum.scanSingleQuoted_tokens hscan
      let w := if u.simpleKey.possible then {u with simpleKey := {u.simpleKey with endLine := u.line}} else u
      have he : t=w := by simpa [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,w] using hd.symm
      subst t
      have hw : w.tokens=u.tokens := by unfold w; split <;> rfl
      refine ⟨?_,?_,?_⟩
      · unfold w; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
      · unfold nativeRole; rw [hw,htok,lastRealTokenVal_push (by simp)]; rfl
      · rw [hw,htok]; exact lastTokenReal_push (by simp)


lemma quote_shape_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some c) (hchar : QuoteChar c) : a=b ∧ ps=rs ∧ v=.json ∧ QuoteLex c q r := by
  cases h with
  | neutral h hn hp hne hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ =>
      obtain ⟨d,hd,he⟩ := hout rfl
      have hdc := Option.some.inj (hd.symm.trans hc)
      subst d
      rcases hchar with rfl | rfl <;> simp at he
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst c
        rcases hchar with rfl|rfl <;> exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => rcases hchar with rfl|rfl <;> simp at hc
    | quotedSingle h hq _ =>
      have hh : q.chars.head?=some '\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; cases hp; exact ⟨rfl,rfl,rfl,.single h hq⟩
    | quotedDouble h _ =>
      have hh : q.chars.head?=some '"' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; cases hp; exact ⟨rfl,rfl,rfl,.double h⟩
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hchar with rfl|rfl <;> simp at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hchar with rfl|rfl <;> simp at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hchar with rfl|rfl <;> simp at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> rcases hchar with rfl|rfl <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hchar with rfl|rfl <;> simp at hc




end L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
