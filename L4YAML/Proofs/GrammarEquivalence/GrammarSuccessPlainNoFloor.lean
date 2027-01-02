module
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainSuccessfulSpan
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainExactMarker
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentTypedStop
public import L4YAML.Proofs.GrammarEquivalence.GrammarNormalizedFold
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentEndCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowFollowTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowLayout
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessfulRecipe

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.FlowAdjacency

open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarDocumentEndCut (plain_strict_any)

open L4YAML.Tests.Guards.GrammarPlainDispatchAccept L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)


open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarFlowGlued
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.FlowPlainSuccessfulSpan
open L4YAML.Tests.Guards.GrammarBorrowedWhite
namespace L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor

/-- The source plain reading and its already aligned predecessor determine the
actual content branch on a successful native step. None of the native floor
or landing guards is supplied as a premise. -/
lemma successful_plain_dispatch {i : String} {s p t : ScannerState} {c : Char} {q r : SurfPos} {n : Nat} {ctx : YamlContext} {u : Role}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hreal : LastTokenReal s.tokens) (hcan : Can true .starter u)
    (hg : SNsPlain n ctx q r) (hctx : FlowCtx ctx)
    (hdoc : atDocumentBoundary p=false) (hs : scanNextToken s=.ok (some t)) :
    scanNextToken_dispatchContent p c=.ok t ∧ scanPlainScalar p=.ok t ∧ ¬ QuestionHead q := by
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  obtain ⟨_,hfgram,_⟩ := plain_steps hg
  have hfirst := first_dispatch hf' hc hpk (flow_first_ok hctx hfgram)
  obtain ⟨hplain,ha,hb,ht,hpipe,hgt,hdq,hsq⟩ := hfirst
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hfa
  have hsource := hrole.resolve_left hn
  have hprep := (role_prepare_preserves hf hreal hp).trans hsource
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hprep]
  have hnotjson : nativeRole s ≠ .json := by
    rw [hsource]
    intro he; rw [he] at hcan; simp [Can] at hcan
  have hplainchar : c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '{' ∧ c ≠ '}' ∧ c ≠ ',' ∧ c ≠ '%' := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals intro he; subst c; simp [canStartPlainScalarBool,isIndicatorBool] at hplain
  obtain ⟨hc1,hc2,hc3,hc4,hc5,hdir⟩ := hplainchar
  have hflow : scanNextToken_dispatchFlowIndicators p c=.ok none := by
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan',hc1,hc2,hc3,hc4,hc5]
  have hfollow : c='?' ∨ c=':' → ∃ x, p.peekAt? 1=some x ∧ (isBlankBool x || isFlowIndicatorBool x)=false := by
    intro h; rcases h with rfl|rfl
    all_goals
      cases he : p.peekAt? 1 with
      | none => simp [canStartPlainScalarBool,he] at hplain
      | some x =>
        refine ⟨x,rfl,?_⟩
        simp [canStartPlainScalarBool,he,hf'] at hplain
        simpa [isBlankBool] using hplain.1.1
  have hkey : c='?' → isKeyCandidate p=false := by
    intro he
    obtain ⟨x,hx,hnot⟩ := hfollow (.inl he)
    simpa [isKeyCandidate,hx,hf'] using hnot
  have hvalue : c=':' → isValueCandidate p=false := by
    intro he; subst c
    obtain ⟨x,hx,hnot⟩ := hfollow (.inr rfl)
    cases hcand : isValueCandidate p with
    | false => rfl
    | true => exact False.elim (hnotjson ((glued_candidate_iff path hf hreal hp hx hnot).mp hcand).1)
  have hblock : scanNextToken_dispatchBlockIndicators p c=.ok none := by
    by_cases hq : c='?'
    · subst c; simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure,hkey rfl,hf']
    · by_cases hc' : c=':'
      · subst c; simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure,hvalue rfl,hf']
      · simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure,hq,hc',hf']
  have hm : atDocumentStart p=false ∧ atDocumentEnd p=false := by simpa [atDocumentBoundary] using hdoc
  have had := adOf_flow_prep path hf hp
  have hd : scanNextToken_dispatchContent p c=.ok t := by
    cases recipe_of_success hs with
    | structural hpre _ hstr =>
      rw [hp] at hpre; cases hpre
      simp [scanNextToken_dispatchStructural,hm.1,hm.2,hdir,pure,Except.pure] at hstr
      split at hstr <;> cases hstr
    | flow hpre _ _ _ hfl => rw [hp] at hpre; cases hpre; rw [had,hflow] at hfl; cases hfl
    | indicator hpre _ _ _ _ hbl => rw [hp] at hpre; cases hpre; rw [had,hblock] at hbl; cases hbl
    | content hpre _ _ _ _ _ _ he => rw [hp] at hpre; cases hpre; simpa [had] using he
  have hscan : scanPlainScalar p=.ok t := by
    cases hres : scanPlainScalar p with
    | error e => simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,ha,hb,ht,hpipe,hgt,hdq,hsq,hplain,hres] at hd
    | ok r => simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,ha,hb,ht,hpipe,hgt,hdq,hsq,hplain,hres] at hd; cases hd; rfl
  have hQuestion : ¬ QuestionHead q := by
    intro hh
    have hhead := (peek_eq_head_of_corr hc).symm.trans hpk
    have he : c='?' := Option.some.inj (hhead.symm.trans hh.1)
    obtain ⟨x,hx,hnot⟩ := hfollow (.inl he)
    have hblank := hh.2
    rw [←peekAt_of_corr hc,hx] at hblank
    simp at hblank
    simp [hblank] at hnot
  exact ⟨hd,hscan,hQuestion⟩



end L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor
