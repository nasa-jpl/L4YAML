module
public import L4YAML.Proofs.GrammarEquivalence.StreamHash
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardWalk

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessQuoteUntil

open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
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
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarFloorUntil
open L4YAML.Tests.Guards.GrammarFloorReplay L4YAML.Tests.Guards.StreamGuardWalk
open L4YAML.Tests.Guards.GrammarStreamClosure L4YAML.Tests.Guards.GrammarRoute
namespace L4YAML.Tests.Guards.StreamIndicators
lemma plain {i : String} {s p : ScannerState} {c : Char} {q r : SurfPos} {n : Nat} {ctx : YamlContext} {u : Role}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hreal : LastTokenReal s.tokens) (hcan : Can true .starter u)
    (hg : SNsPlain n ctx q r) (hctx : FlowCtx ctx)
    : Clear p c := by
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
  exact .inr (.inr (.inr ⟨hflow,hblock,by unfold Known; simp [hplain]⟩))

lemma property {s p : ScannerState} {c : Char} {u : Role}
    (hf : s.inFlow=true) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : s.flowStack.toList.reverse ≠ [])
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hreal : LastTokenReal s.tokens) (hcan : Can true .starter u)
    (hd : c='"' ∨ c='\'' ∨ c='&' ∨ c='*' ∨ c='!') : Clear p c := by
  have hf' : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hprep := (role_prepare_preserves hf hreal hp).trans (hrole.resolve_left hn)
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hprep]
  refine .inr (.inr (.inr ?_))
  rcases hd with rfl|rfl|rfl|rfl|rfl <;>
    simp [Known,scanNextToken_dispatchFlowIndicators,scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan']

lemma classify {i : String} {s p : ScannerState} {c : Char} {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (ha : a≠[])
    (hc : ScannerSurfCorr p q) (hbyte : q.chars.head?=some c)
    (hrole : RoleRel a (nativeRole s) u)
    (path : ScanPrefix i s) (hf0 : s.inFlow=true) (hp0 : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : a=s.flowStack.toList.reverse) (hreal : LastTokenReal s.tokens)
    (hind : Indicator s p c → Clear p c) : Clear p c := by
  have ready : Can true .starter u → (c='"' ∨ c='\'' ∨ c='&' ∨ c='*' ∨ c='!') → Clear p c :=
    property hf0 hp0 (hs ▸ ha) (hs ▸ hrole) hreal
  have hplain : ∀ {n ctx}, Can true .starter u → SNsPlain n ctx q r → FlowCtx ctx → Clear p c :=
    fun hh hg hcx => plain path hf0 hp0 hc (hs ▸ hrole) hreal hh hg hcx
  have hmode : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp hne hout =>
    rw [hmode] at h hn hp
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ => simp [Need] at hn
    | plain h hg hf =>
      rename_i n ctx
      have hctx : FlowCtx ctx := by cases ctx <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hg
      cases hp
      exact hplain hn h hctx
    | quotedSingle h _ _ =>
      have he : c='\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte; exact hbyte.symm
      exact ready hn (by simp [he])
    | quotedDouble h _ =>
      have he : c='"' := by cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte; exact hbyte.symm
      exact ready hn (by simp [he])
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; cases hbyte; exact ready hn (by simp)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; cases hbyte; exact ready hn (by simp)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; cases hbyte; exact ready hn (by simp)
    | question h hf =>
      cases h
      simp at hbyte; subst c
      refine hind (.inr (.inr ⟨rfl,?_⟩))
      rw [peekAt_of_corr hc 1]
      rcases hf with h | h
      · contradiction
      · cases ‹List Char› <;> simp_all [blankHead,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool]
        rcases h with ((h|h)|h)|h <;> simp [h]
    | colon h hf =>
      cases h
      simp at hbyte; subst c
      refine hind (.inr (.inl ⟨rfl,.inl ?_⟩))
      rw [peekAt_of_corr hc 1]
      rcases hf with h | ⟨hf,_,_⟩
      · contradiction
      · cases ‹List Char› with
        | nil => rfl
        | cons x xs =>
          simp only [ColonFollow] at hf
          rcases hf with rfl|rfl|rfl|rfl|hf
          all_goals first | rfl | simp [(isFlowIndicator_iff _).mpr hf]
    | gluedColon h =>
      cases h; simp at hbyte; subst c
      exact hind (.inr (.inl ⟨rfl,.inr ((hrole.resolve_left ha).trans hn.2)⟩))
    | comma h => cases h; simp at hbyte; subst c; exact hind (.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | seqOpen hl _ => cases hl; simp at hbyte; subst c; exact hind (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))
  | seqClose hl _ => cases hl; simp at hbyte; subst c; exact hind (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))
  | mapOpen hl _ => cases hl; simp at hbyte; subst c; exact hind (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))
  | mapClose hl _ => cases hl; simp at hbyte; subst c; exact hind (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))


lemma clear {i : String} {s p : ScannerState} {c : Char} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (he : scanNextToken s=.error e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hst : scanNextToken_dispatchStructural p c=.ok none) : Clear (adOf p) c := by
  rcases classify_prefix hm path with hi | ⟨hz,_⟩
  case inr =>
    left; unfold ScannerState.inFlow
    simp [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp,hz]
  have hc := StreamHash.no_hash path hi hp
  obtain ⟨_,_,_,_,_,_,hcut⟩ := hi
  have hz := collection_depth path hcut
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  rw [adOf_flow_prep path hf hp]
  have hf' : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have floor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent) := by
    intro h
    simp [scanNextToken_dispatchStructural,hf',h.1,h.2] at hst
  have hn : s.flowStack.toList.reverse≠[] := by
    have hsync := (FlowEofLeaf.prefix_keys path).1
    have hh : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    intro hh'; rw [hh'] at hh; simp at hh; omega
  cases hcut with
  | @seq m _ _ hl ht | @map m _ _ hl ht =>
    by_cases heq : skipSep (surf i s)=skipSep m
    · obtain ⟨q,hq⟩ := corr_of_prefix path
      obtain ⟨a,ha,hs⟩ := land_skip hq hp
      rw [surf_of_corr (prefix_input path) hq,hs,prep_noncomment_stop hp ha hc] at heq
      have hh := (peek_eq_head_of_corr ha).symm.trans (preprocess_peek_eq _ _ _ hp)
      rw [heq] at hh
      cases hl
      change some _ = some c at hh
      cases hh
      simp [Clear]
    obtain ⟨src⟩ := floor_source_step path ht hf heq hp hc
    apply classify src.fragment hn src.corr src.byte src.role path hf hp rfl (src.real hf)
    intro h
    obtain ⟨t,hr,_⟩ := accept_floor_indicator path ht hf heq hp h floor
    have := hr.run
    rw [he] at this; cases this

end L4YAML.Tests.Guards.StreamIndicators
