module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedFlowSeek
public import L4YAML.Proofs.GrammarEquivalence.GrammarDualFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment PhaseAction)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedCut (NativeLiteralReceipt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut

open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Proofs.ScannerEkStack
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarSpanQuestionAccept (fragment_seek)

open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal

open L4YAML.Tests.Guards.GrammarOwnedQuestionAccept
open L4YAML.Tests.Guards.GrammarFloorUntil
namespace L4YAML.Tests.Guards.GrammarFloorQuestion
lemma accept_floor_question {i : String} {s p : ScannerState} {e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (ht : FloorUntil i s e endStack endPS minDepth locked) (hf : s.inFlow = true)
    (hnend : skipSep (surf i s)≠skipSep e)
    (hp : scanNextToken_preprocess s = .ok (some (p,'?')))
    (hb : (p.peekAt? 1).all isBlankBool = true)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t '?' ∧ FloorUntil i t e endStack endPS minDepth locked := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,⟨hq,_⟩,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '?' hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hb' : landing.chars[1]?.all isBlankBool = true := by
    rwa [peekAt_of_corr hcl] at hb
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hnonempty : s.flowStack.toList.reverse ≠ [] := by
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    intro he
    simp [he,hf] at hh
  rcases tape_seek hTape hnonempty hland hhead hb' with ⟨hzero,_,_,hempty,_,_⟩ | ⟨r,nextLive,nextEx,hu,hpiece,hblank,hmark,hrest,hdelta,hex⟩
  · exact (hnend (hq.symm.trans (hland.trans hempty.symm))).elim
  · have hprev := (hrole.resolve_left hnonempty).trans hu
    have hprep := (role_prepare_preserves hf (hreal hnonempty) hp).trans hprev
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hstack : agrees p s.flowStack.toList.reverse := by
      unfold agrees
      rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have had := adOf_flow_prep path hf hp
    obtain ⟨t,hd,hcorr,hstk,hnrole,hrreal⟩ := question_receipt hcl hpiece hpf hprep hblank hstack
    have hdp : p.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact prefix_flow_no_directives path hf
    have hmarker : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false := by
      intro hz
      have hzero : p.peekAt? 0 = p.peek? := rfl
      simp [atDocumentStart,atDocumentEnd,hzero,hpk]
    have hstruct := inside_structural_none hpf hfloor hmarker (c:='?') (by decide)
    have hfa := flow_other_none (s:=p) (Or.inl rfl)
      (role_adjacency_start (by rw [hprep]; exact Or.inr (Or.inl rfl)))
    have hrecipe : Recipe s (some t) :=
      .indicator hp (inside_landing_guards _ _ hf) hstruct
        (inside_content_guards _ hpf hdp) (by simpa [had] using hfa) (by simpa [had] using hd)
    have hpSync := prep_sync path hphase (fun _ => hreal hnonempty) hp
    have hkeyMark : keyMark p.tokens p.simpleKey = false := by
      have hh := hpSync.active hpf
      rw [hmark] at hh
      exact (Option.some.inj hh).symm
    have hscan : scanKey p = .ok t := by
      rcases question_candidates hcl hpiece hpf hblank with ⟨h1,h2⟩
      have h3 := role_question_predecessor hprep
      simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,h1,h2,h3] at hd
      split at hd <;> simp_all
    have htSync := flow_question_sync hpSync hpf hkeyMark hscan
    have halen : s.flowStack.toList.reverse.length = s.flowLevel := by
      have h := agreesSize hstack (FlowSync_preprocess s p '?' hp hsync)
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at h
      exact h.symm
    have hd' := hdelta
    rw [halen] at hd'
    have hallowed := (hfresh hf hprev).1
    have hbound : ∀ n ∈ nextLive, n.depth < s.flowLevel := by
      intro n hn
      have hle := (hrest.erase.erase.live_bounds n hn).2.2.1
      have hmem := no_new_at_indicator hd' (fun he => key_head_no_question he hhead hb') n hn
      have hne : n.depth ≠ s.flowLevel := by
        intro he
        have hh := hAlign.ledger.held n.start (hAlign.active n hmem he)
        have hf' := hh.2.2.1
        rw [hallowed] at hf'
        contradiction
      omega
    have hpLevel := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
    have ha := aligned_reset hAlign hd' hbound
      ((scanKey_preserves_flowLevel _ _ hscan).trans hpLevel)
      ((scanKey_preserves_simpleKeyStack _ _ hscan).trans (preprocess_preserves_simpleKeyStack _ _ _ hp))
      ((scanKey_preserves_explicitKeyStack _ _ hscan).trans (preprocess_preserves_explicitKeyStack _ _ _ hp))
      ((prefix_input (.step path hrecipe.run)).trans (prefix_input path).symm)
    have hex' := hex
    rw [halen] at hex'
    have heAligned := L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.aligned_question hExplicit hex' hp hscan
    refine ⟨t,hrecipe,?_,r,.mid,v,ps,nextLive,nextEx,ks,none,?_,Or.inr hnrole,?_,htSync,ha,heAligned,fun _ => hrreal,?_⟩
    · exact ⟨landing,r,hcl,hpiece,hcorr,
        L4YAML.Proofs.FlowIndentStable.dispatchBlockIndicators_preserves_indents hpf hd⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) hcorr]; exact ⟨rfl,.inl rfl⟩
    · rw [hstk]; exact hrest
    · intro _ he; rw [hnrole] at he; contradiction



end L4YAML.Tests.Guards.GrammarFloorQuestion
