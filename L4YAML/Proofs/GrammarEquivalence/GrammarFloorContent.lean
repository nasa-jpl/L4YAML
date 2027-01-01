module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment

open L4YAML.Tests.Guards.GrammarTrackedSpanCut

open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.Acceptance L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarPlainDispatchAccept
open L4YAML.Tests.Guards.GrammarFlowGlued

open L4YAML.Tests.Guards.GrammarFloorUntil
namespace L4YAML.Tests.Guards.GrammarFloorContent

/-- Preserve the actual original source cut on a successful native content
step. Refusal exclusion is separate; no floor or guard acceptance needs to be
proved to replay a step already known to succeed. -/
lemma preserve_floor_content {i : String} {s p t : ScannerState} {c : Char} {q r landed e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    {u v y : Role} {ps : List Bool} {live nextLive ex nextEx : List Origin} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hrole : RoleRel s.flowStack.toList.reverse (nativeRole s) u)
    (hphase : Sync s ps (activeMark s)) (hAlign : Aligned s ks o live) (hExplicit : ExplicitAligned s ex)
    (hreal : LastTokenReal s.tokens)
    (hfresh : nativeRole s = .fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hrest : Tape r e s.flowStack.toList.reverse endStack y v ps endPS nextLive nextEx minDepth locked)
    (hdelta : Delta s.flowLevel q u live nextLive) (hex : ExplicitDelta s.flowLevel q u ex nextEx)
    (hd : scanNextToken_dispatchContent p c = .ok t)
    (hcorr : ScannerSurfCorr t landed) (hskip : skipSep r = skipSep landed)
    (hcom : r=landed ∨ L4YAML.Proofs.ScannerCoupling.CommentOk t) (hout : nativeRole t=y) (hreal' : LastTokenReal t.tokens)
    (hnot : y ≠ .fresh) (hQuestion : ¬ QuestionHead q)
    (hs : scanNextToken s=.ok (some t)) : FloorUntil i t e endStack endPS minDepth locked := by
  have hf' : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hfa
  have hentry : u=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none := by
    intro hu
    exact hfresh ((hrole.resolve_left hn).trans hu)
  obtain ⟨active,ha⟩ := L4YAML.Tests.Guards.GrammarOriginAlignment.aligned_content hAlign hdelta hf hp hc hentry hd
  have hpsync := prep_sync path hphase (fun _ => hreal) hp
  have htsync := flow_content_sync hpsync hf' hd
  have hstk : t.flowStack = s.flowStack :=
    (L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack _ _ _ hd).trans
      (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp)
  have heAligned := L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.aligned_content hExplicit hex hQuestion hf hp hd
  refine ⟨r,y,v,ps,nextLive,nextEx,ks,active,?_,Or.inr hout,?_,htsync,ha,heAligned,fun _ => hreal',?_⟩
  · rw [surf_of_corr (prefix_input (.step path hs)) hcorr]; exact ⟨hskip,hcom⟩
  · rwa [hstk]
  · intro _ he
    exact False.elim (hnot (hout.symm.trans he))

end L4YAML.Tests.Guards.GrammarFloorContent
