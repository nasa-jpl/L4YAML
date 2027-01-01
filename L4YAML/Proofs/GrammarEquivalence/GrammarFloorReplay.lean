module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBorrowedWhite
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorContent
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorFlow
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorColon
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorQuestion
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedKeyProgram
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
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentEndCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeSuccessAdvance
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessPlainNoFloor
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessPropertyUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentEndCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut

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
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedCut


open L4YAML.Tests.Guards.GrammarOwnedQuestionAccept
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarOwnedDispatch




open L4YAML.Tests.Guards.GrammarDocumentEndCut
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
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorContent
open L4YAML.Tests.Guards.GrammarFloorFlow L4YAML.Tests.Guards.GrammarFloorColon L4YAML.Tests.Guards.GrammarFloorQuestion
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarFlowSuccessfulPart
open L4YAML.Tests.Guards.GrammarLicensedExecution
namespace L4YAML.Tests.Guards.GrammarFloorReplay
lemma borrowed {i : String} {s p t : ScannerState} {c : Char} {q r a : SurfPos} {n : Nat} {ctx : YamlContext}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q) (hg : SNsPlain n ctx q r)
    (ht : ScannerSurfCorr t a) (hw : GStar SSWhite r a) :
    r=a ∨ L4YAML.Proofs.ScannerCoupling.CommentOk t := by
  by_cases he : r=a
  · exact .inl he
  obtain ⟨pre,hpre,_⟩ := hc.input_prefix
  have hi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  rw [hi] at hpre
  apply Or.inr
  apply L4YAML.Tests.Guards.GrammarBorrowedWhite.borrowed_comment_ok ht _ hw he
  rw [prefix_input (.step path hs)]
  exact (L4YAML.Proofs.SurfaceSpan.snsPlain_suffix hg).trans ⟨pre,hpre.symm⟩

lemma preserve_floor_plain {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos} {n : Nat} {ctx : YamlContext}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (src : FloorSourceStep i s p c e endStack endPS minDepth locked)
    (hfree : SForbiddenFree src.landing src.finish)
    (hstk : src.nextStack=s.flowStack.toList.reverse) (hphase : src.nextPhase=src.phase) (hrole : src.after=.yaml)
    (hcan : Can true .starter src.before) (hctx : FlowCtx ctx)
    (hg : SNsPlain n ctx src.landing src.finish) (hstop : FStop n ctx src.finish)
    (hs : scanNextToken s=.ok (some t)) : FloorUntil i t e endStack endPS minDepth locked := by
  have hlt := plain_strict_any hg
  have hboundary := boundary_false src.corr (forbidden_head hfree hlt)
  obtain ⟨hd,hscan,hQuestion⟩ := successful_plain_dispatch path hf hp src.corr src.role (src.real hf) hcan hg hctx hboundary hs
  have hf' : p.inFlow=true := by unfold ScannerState.inFlow at *; rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hrest := src.rest
  rw [hstk,hphase,hrole] at hrest
  rcases hctx with rfl|rfl
  · obtain ⟨landed,content,hcorr,hw,htoks⟩ := scan_plain_original_success p t hf' src.corr hg hstop hfree hscan
    have hout : nativeRole t=.yaml := role_after_push htoks (by simp)
    have hreal' : LastTokenReal t.tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
    exact preserve_floor_content path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
      (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hcorr (gstar_sswhite_skip hw) (borrowed path hp hs src.corr hg hcorr hw) hout hreal' (by decide) hQuestion hs
  · have hh : p.peek?=some c := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
    obtain ⟨u,landed,hw,hd',hcorr,hout,hreal'⟩ := native_flow_key_plain hf' src.corr hh hg hstop (fun _ => hboundary)
    rw [hd] at hd'; cases hd'
    exact preserve_floor_content path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
      (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hcorr (gstar_sswhite_skip hw) (borrowed path hp hs src.corr hg hcorr hw) hout hreal' (by decide) hQuestion hs

lemma preserve_floor_quote {i : String} {s p t : ScannerState} {c : Char} {z : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hq : QuoteChar c)
    (src : FloorSourceStep i s p c z endStack endPS minDepth locked) (hs : scanNextToken s=.ok (some t)) : FloorUntil i t z endStack endPS minDepth locked := by
  have hpk := preprocess_peek_eq s p c hp
  have hqskip := L4YAML.Tests.Guards.GrammarNativeLanding.prep_noncomment_stop hp src.corr (by rcases hq with rfl|rfl <;> decide)
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have ha := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at ha
  obtain ⟨hstk,hphase,hrole,_,hlex⟩ := sig_quote src.fragment hn hqskip src.byte hq
  have hrest := src.rest
  rw [←hstk,←hphase,hrole] at hrest
  have hd := successful_quote_dispatch hp hq hs
  rw [adOf_flow_prep path hf hp] at hd
  obtain ⟨hcorr,hout,hreal⟩ := dispatch_quote_span src.corr hpk hlex hd
  have hquestion : ¬ QuestionHead src.landing := by
    intro hq'
    have he := Option.some.inj (src.byte.symm.trans hq'.1)
    rcases hq with rfl|rfl <;> contradiction
  exact preserve_floor_content path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hcorr rfl (.inl rfl) hout hreal (by decide) hquestion hs

lemma preserve_floor_anchor {i : String} {s p t : ScannerState} {z : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,'&')))
    (src : FloorSourceStep i s p '&' z endStack endPS minDepth locked) (hs : scanNextToken s=.ok (some t)) :
    FloorUntil i t z endStack endPS minDepth locked := by
  obtain ⟨hstk,hphase,hrole,hlex⟩ := anchor_shape_all src.fragment src.byte
  have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
  have hpk := preprocess_peek_eq s p '&' hp
  have hrest := src.rest
  rw [←hstk,←hphase,hrole] at hrest
  rw [adOf_flow_prep path hf hp] at hd
  obtain ⟨hct,hout,hreal⟩ := native_anchor_span src.corr hpk hlex hd
  have hquestion : ¬ QuestionHead src.landing := by
    intro h; have he := Option.some.inj (src.byte.symm.trans h.1); contradiction
  exact preserve_floor_content path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hct rfl (.inl rfl) hout hreal (by decide) hquestion hs

lemma preserve_floor_alias {i : String} {s p t : ScannerState} {z : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (src : FloorSourceStep i s p '*' z endStack endPS minDepth locked) (hs : scanNextToken s=.ok (some t)) :
    FloorUntil i t z endStack endPS minDepth locked := by
  obtain ⟨hstk,hphase,hrole,hlex⟩ := alias_shape_all src.fragment src.byte
  have hd := L4YAML.Tests.Guards.GrammarTapeAlias.native_alias_dispatch hp hs
  have hpk := preprocess_peek_eq s p '*' hp
  have hrest := src.rest
  rw [←hstk,←hphase,hrole] at hrest
  rw [adOf_flow_prep path hf hp] at hd
  obtain ⟨hct,hout,hreal⟩ := native_alias_span src.corr hpk hlex hd
  have hquestion : ¬ QuestionHead src.landing := by
    intro h; have he := Option.some.inj (src.byte.symm.trans h.1); contradiction
  exact preserve_floor_content path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hct rfl (.inl rfl) hout hreal (by decide) hquestion hs

lemma preserve_floor_tag {i : String} {s p t : ScannerState} {z : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,'!')))
    (src : FloorSourceStep i s p '!' z endStack endPS minDepth locked) (hs : scanNextToken s=.ok (some t)) :
    FloorUntil i t z endStack endPS minDepth locked := by
  obtain ⟨hstk,hphase,hrole,hlex,hstop⟩ := tag_shape_all src.fragment src.byte
  have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
  have hpk := preprocess_peek_eq s p '!' hp
  have hrest := src.rest
  rw [←hstk,←hphase,hrole] at hrest
  rw [adOf_flow_prep path hf hp] at hd
  obtain ⟨hct,hout,hreal⟩ := native_tag_span src.corr hpk hlex hstop hd
  have hquestion : ¬ QuestionHead src.landing := by
    intro h; have he := Option.some.inj (src.byte.symm.trans h.1); contradiction
  exact preserve_floor_content path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hct rfl (.inl rfl) hout hreal (by decide) hquestion hs

lemma accept_floor_indicator {i : String} {s p : ScannerState} {c : Char} {e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (ht : FloorUntil i s e endStack endPS minDepth locked) (hf : s.inFlow=true)
    (hnend : skipSep (surf i s)≠skipSep e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hi : Indicator s p c)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t c ∧ FloorUntil i t e endStack endPS minDepth locked := by
  rcases hi with hchar | ⟨rfl,hcolon⟩ | ⟨rfl,hquestion⟩
  · have hf' : p.inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
    have hz : p.peekAt? 0 = p.peek? := rfl
    have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
      intro _
      rcases hchar with rfl | rfl | rfl | rfl | rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
    have hd : p.directivesPresent=false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact prefix_flow_no_directives path hf
    have hne : c ≠ '%' := by rcases hchar with rfl | rfl | rfl | rfl | rfl <;> decide
    exact accept_floor_flow path ht hnend hp hchar (inside_landing_guards _ _ hf)
      (inside_structural_none hf' hfloor hm hne) (inside_content_guards _ hf' hd)
  · exact plan_floor_colon path ht hf hnend hp hcolon hfloor
  · exact accept_floor_question path ht hf hnend hp hquestion hfloor

lemma preserve_floor_inside {i : String} {s t : ScannerState} {b e z : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hcut : FloorUntil i s z endStack endPS minDepth locked)
    (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hinside : (skipSep (surf i s)).chars.length < b.chars.length)
    (hdoc : DocumentWindow i b e) (hend : e.chars.length≤z.chars.length) (hs : scanNextToken s=.ok (some t)) : FloorUntil i t z endStack endPS minDepth locked := by
  obtain ⟨p,c,hp⟩ := successful_preprocess hs
  have hhash : c ≠ '#' := by intro he; subst c; exact no_success_hash hp hs
  obtain ⟨src⟩ := floor_source_step path hcut hf hbefore hp hhash
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse≠[] := by
    intro he
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hh
  cases classify_flow src.fragment hn src.corr src.byte src.role with
  | indicator hi =>
    obtain ⟨u,hr,_,ho⟩ := accept_floor_indicator path hcut hf hbefore hp hi (actual_floor hf hp hs)
    have he := hr.run; rw [hs] at he; cases he; exact ho
  | quote hq => exact preserve_floor_quote path hf hp hq src hs
  | anchor he => subst c; exact preserve_floor_anchor path hf hp src hs
  | alias he => subst c; exact preserve_floor_alias path hf hp src hs
  | tag he => subst c; exact preserve_floor_tag path hf hp src hs
  | plain hstk hphase hrole hcan hctx hg hstop =>
    have hland : skipSep (surf i s)=src.landing := by
      obtain ⟨sp,hs'⟩ := corr_of_prefix path
      obtain ⟨a,hca,hskip⟩ := land_skip hs' hp
      have he := ScannerSurfCorr_unique hca src.corr
      rw [surf_of_corr (prefix_input path) hs',hskip,he,prep_noncomment_stop hp src.corr hhash]
    rw [hland] at hinside
    have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    have hfree := native_inside_free hdoc hip src.corr hinside (plain_strict_any hg)
      (Nat.le_trans hend (floor_selected_within src))
    exact preserve_floor_plain path hf hp src hfree hstk hphase hrole hcan hctx hg hstop hs


end L4YAML.Tests.Guards.GrammarFloorReplay
