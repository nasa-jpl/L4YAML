module
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan (FlowReceipt)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar read_seek_flow)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarExplicitSpanTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment

open L4YAML.Tests.Guards.GrammarTrackedFlowAccept (aligned_piece)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut


open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarOriginLedger
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarPhaseFlowAccept (Piece piece_sync)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)

open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarDualFlowAccept

lemma aligned_explicit_piece {i : String} {s p t : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {x y : Role} {c : Char}
    {old new : List Origin}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hpiece : Piece c q r a b x y ps rs)
    (ha : a.length=s.flowLevel) (hAlign : ExplicitAligned s old)
    (hOld : ∀ n ∈ old, n.depth≤a.length) (hNew : ∀ n ∈ new, 0<n.depth ∧ n.depth≤b.length)
    (hdelta : ExplicitDelta a.length q x old new) (hquiet : ∀ n ∈ new, QuietAt n.depth a b x y ps rs)
    (hd : scanNextToken_dispatchFlowIndicators (adOf p) c=.ok (some t)) : ExplicitAligned t new := by
  rw [ha] at hdelta
  have hbound : ∀ n ∈ old, n.depth≤s.flowLevel := by simpa [ha] using hOld
  have hpd := preprocess_preserves_flowLevel _ _ _ hp
  have hps := preprocess_preserves_explicitKeyStack _ _ _ hp
  have hq : ¬ QuestionHead q := by
    intro hh
    have hhead := hh.1
    cases hpiece with
    | openSeq h _ | openMap h _ | closeSeq h _ | closeMap h _ | comma h _ _ => cases h <;> simp at hhead
  replace hd := peel_flowAdj hd
  cases hpiece with
  | openSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hf : s.inFlow=true
    · rw [adOf_flow_prep path hf hp]
      exact GrammarExplicitOriginAlignment.push hAlign hdelta hq hbound hf hp (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel p) (scanFlowSequenceStart_ek_pushed p)
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hf; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          have hle := hbound n (no_new_nonquestion hdelta hq n hm)
          omega
      subst new
      apply ExplicitAligned.seed
      rw [scanFlowSequenceStart_ek_pushed,Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,adOf_flowLevel,hpd]
      have he : (adOf p).explicitKeyStack=p.explicitKeyStack := by unfold adOf; split <;> rfl
      rw [he,hps,hAlign.size]
  | openMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hf : s.inFlow=true
    · rw [adOf_flow_prep path hf hp]
      exact GrammarExplicitOriginAlignment.push hAlign hdelta hq hbound hf hp (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel p) (scanFlowMappingStart_ek_pushed p)
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hf; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          have hle := hbound n (no_new_nonquestion hdelta hq n hm)
          omega
      subst new
      apply ExplicitAligned.seed
      rw [scanFlowMappingStart_ek_pushed,Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,adOf_flowLevel,hpd]
      have he : (adOf p).explicitKeyStack=p.explicitKeyStack := by unfold adOf; split <;> rfl
      rw [he,hps,hAlign.size]
  | closeSeq _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    exact GrammarExplicitOriginAlignment.pop hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp
      (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos p (by omega)) (scanFlowSequenceEnd_ekstack_popped p) (scanFlowSequenceEnd_ek_restored p)
  | closeMap _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    exact GrammarExplicitOriginAlignment.pop hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp
      (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos p (by omega)) (scanFlowMappingEnd_ekstack_popped p) (scanFlowMappingEnd_ek_restored p)
  | comma _ hn hr =>
    have hpos : 0<s.flowLevel := by cases a <;> simp_all <;> omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    rename_i t ht
    have hlt : ∀ n ∈ new, n.depth<s.flowLevel := by
      intro n hn'
      have hnle := (hNew n hn').2
      have hne := no_live_after_comma hquiet hr n hn'
      omega
    exact GrammarExplicitOriginAlignment.reset hAlign hdelta hlt
      ((scanFlowEntry_preserves_flowLevel _ _ ht).trans hpd)
      ((scanFlowEntry_preserves_explicitKeyStack _ _ ht).trans hps)






end L4YAML.Tests.Guards.GrammarDualFlowAccept
