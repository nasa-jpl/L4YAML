module
public import L4YAML.Proofs.GrammarEquivalence.StreamLast

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.GrammarBlockKeyParkedStep L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Proofs.DirectiveReplay
open L4YAML.Tests.Guards.StreamSites L4YAML.Tests.Guards.StreamGuardWalk
open L4YAML.Tests.Guards.PositionalStepProofs L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.StreamLast

open L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowAdjacency

lemma fresh {i : String} {s p : ScannerState} (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hz : p.inFlow=false) (hi : p.indents=s.indents)
    (hpos : p.simpleKey.possible=true) (he : p.simpleKey.pos.offset=p.offset) :
    p.simpleKeyAllowed=true ∧ p.simpleKey.tokenIndex=s.tokens.size ∧
    ∃ q, p.tokens=(s.tokens.push q).push q := by
  obtain ⟨u,v,hsk,hs,hu⟩ := preprocess_save_elim hp
  have ht := skipToContent_preserves_tokens _ _ hsk
  have hk := skipToContent_preserves_simpleKey _ _ hsk
  have hu' : u.tokens=s.tokens ∧ u.simpleKey=s.simpleKey := by
    rcases hu with rfl|rfl
    · exact ⟨ht,hk⟩
    · have hv : (unwindIndents v v.col).indents=v.indents := by
        rw [skipToContent_preserves_indents _ _ hsk,← hi,hs,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
      rw [unwindIndents_of_indents_eq hv]
      exact ⟨ht,hk⟩
  have hf : u.inFlow=false := by
    rw [← saveSimpleKey_inFlow u,← closeStaleExplicitKey_inFlow,← hs]; exact hz
  have ha : u.simpleKeyAllowed=true := by
    cases h : u.simpleKeyAllowed with
    | true => rfl
    | false =>
      have hkey : p.simpleKey=s.simpleKey := by
        rw [hs,closeStaleExplicitKey_simpleKey,saveSimpleKey_id_of_not_allowed h,hu'.2]
      rw [hkey] at hpos he
      have := (behind path).1 hpos
      have := preprocess_offset_ge _ _ _ hp
      omega
  rw [hs,closeStaleExplicitKey_simpleKey,closeStaleExplicitKey_tokens,closeStaleExplicitKey_simpleKeyAllowed]
  simp only [saveSimpleKey,hf,ha,Bool.false_and,Bool.false_eq_true,ite_false,ite_true,hu'.1]
  exact ⟨trivial,trivial,_,rfl⟩

lemma no_phantom {i : String} {s p : ScannerState} (path : ScanPrefix i s)
    (hr : Reach s p ':') (hz : p.inFlow=false) (h : Phantom p) : False := by
  obtain ⟨hp,_,_,_,_,hb,_⟩ := hr
  obtain ⟨hk,he,hn,hlt,l,hl,_⟩ := h
  have h0 : s.flowLevel=0 := by
    simp [ScannerState.inFlow,FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at hz; omega
  have hpe : p.peekAt? 0=some ':' := preprocess_peek_eq _ _ _ hp
  have hi : p.indents=s.indents := by
    rcases preprocess_indents_or_boundary hp with h|h|h
    · exact h
    · omega
    · simp [atDocumentBoundary,atDocumentStart,atDocumentEnd,hpe] at h
  obtain ⟨ha,ht,q,hq⟩ := fresh path hp hz hi hk he
  have hex : s.explicitKeyLine≠none := by
    intro h
    rw [ExplicitKeyCoupling.preprocess_explicitKeyLine_none _ _ _ hp h] at hl
    cases hl
  obtain ⟨ts,t,hs,ho⟩ := face path h0 hex
  rcases ho with ho|ho
  · rw [hs] at ht hq
    have hget : p.tokens[p.simpleKey.tokenIndex-1]?=some t := by
      rw [ht,hq]
      simp [Array.size_push,Array.getElem?_push]; omega
    unfold emptyKeyNested at hn
    rw [hget] at hn
    simp [hz,hlt,ho,ht] at hn
  · have hnp : t.val≠.placeholder := by intro h; rw [h] at ho; contradiction
    have hreal : LastTokenReal s.tokens := by
      rw [hs]
      simp [LastTokenReal,Array.size_push,push_getElem!_top,hnp]
    have hlast := preprocess_lastRealTokenVal_of_indents_eq hi hreal hp
    rw [hs,lastRealTokenVal_push hnp] at hlast
    have hcol := no_open_level_right_of_top (IndentStackMono.preprocess_mono hp (bundle_of_prefix path).mono) hlt
    simp [scanNextToken_checkBareDocument,hz,ha,hcol,hlast,ho] at hb

open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarStreamClosure L4YAML.Tests.Guards.StreamGuardSource
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Tests.Guards.GrammarBlockOwnerNative

lemma scansAt42 : ScansAt 42 := by
  intro i e herr he hm
  obtain ⟨s,path,hx⟩ := refusal_local herr
  rcases hx with hx|⟨hn,hx⟩
  · have hi : IndicatorError e := .inr (.inr he)
    obtain ⟨p,c,hr,hb⟩ := (step_split hm path hx).2.2 hi
    have hz := block_depth hm path hx hr hb
    rcases site hi hb hz with ⟨hk,_⟩|⟨rfl,hv,⟨hk,_⟩|⟨_,hs⟩⟩
    · omega
    · omega
    have hline := ((marker hm path hr.1 hr.2.2.2.1 hz rfl).1 hv).2
    have hp : p.inFlow=false := by unfold adOf at hz; split at hz <;> exact hz
    have hh := phantom hz (saved_dispatch hr.1 (FlowEofLeaf.prefix_keys path).2).2 hline
        (prepared_floor path hr.1 hp) hs
    apply no_phantom path hr hp
    unfold adOf at hh
    split at hh <;> exact hh
  · have := end_support hm path (stream_eof hm path hn) hn hx
    omega

end L4YAML.Tests.Guards.StreamLast
