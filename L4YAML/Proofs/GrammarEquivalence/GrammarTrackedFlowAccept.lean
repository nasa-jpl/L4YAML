module
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment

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
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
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
namespace L4YAML.Tests.Guards.GrammarTrackedFlowAccept

lemma aligned_piece {i : String} {s p t : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {x y : Role} {c : Char}
    {ks : Array (Option SurfPos)} {o : Option SurfPos} {old new : List Origin}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hpiece : Piece c q r a b x y ps rs)
    (ha : a.length=s.flowLevel) (hAlign : Aligned s ks o old)
    (hOld : ∀ n ∈ old, n.depth ≤ a.length)
    (hNew : ∀ n ∈ new, 0 < n.depth ∧ n.depth ≤ b.length)
    (hdelta : Delta a.length q x old new) (hquiet : ∀ n ∈ new, QuietAt n.depth a b x y ps rs)
    (hentry : s.inFlow=true → x=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hd : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some t)) :
    ∃ ks' o', Aligned t ks' o' new ∧ (y=.fresh → t.simpleKeyAllowed=true ∧ t.explicitKeyLine=none) := by
  rw [ha] at hdelta
  have hbound : ∀ n ∈ old, n.depth ≤ s.flowLevel := by simpa [ha] using hOld
  have hpd := preprocess_preserves_flowLevel _ _ _ hp
  replace hd := peel_flowAdj hd
  cases hpiece with
  | openSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hflow : s.inFlow=true
    · rw [adOf_flow_prep path hflow hp]
      obtain ⟨active,h⟩ := aligned_open_seq hAlign hdelta hbound hflow hp hc (hentry hflow)
      exact ⟨_,_,h,fun _ => by simp [scanFlowSequenceStart]⟩
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hflow; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          rcases hdelta.1 n hm with h | ⟨h,_,_,_⟩
          · have := hbound n h; omega
          · omega
      subst new
      have hz' : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpd,hz]
      have hseed := Ledger.seed hz'
      exact ⟨#[none],none,⟨open_seq hseed.size hseed.sound (PreparedOrigin.none _),by simp,by simp⟩,fun _ => by simp [scanFlowSequenceStart]⟩
  | openMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hflow : s.inFlow=true
    · rw [adOf_flow_prep path hflow hp]
      obtain ⟨active,h⟩ := aligned_open_map hAlign hdelta hbound hflow hp hc (hentry hflow)
      exact ⟨_,_,h,fun _ => by simp [scanFlowMappingStart]⟩
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hflow; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          rcases hdelta.1 n hm with h | ⟨h,_,_,_⟩
          · have := hbound n h; omega
          · omega
      subst new
      have hz' : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpd,hz]
      have hseed := Ledger.seed hz'
      exact ⟨#[none],none,⟨open_map hseed.size hseed.sound (PreparedOrigin.none _),by simp,by simp⟩,fun _ => by simp [scanFlowMappingStart]⟩
  | closeSeq _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    have hks : ks ≠ #[] := by intro e; have hh := hAlign.ledger.size; simp [e] at hh; omega
    obtain ⟨ks',active,rfl⟩ := Array.exists_push_of_ne_empty hks
    exact ⟨ks',active,aligned_close_seq hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp,by simp⟩
  | closeMap _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    have hks : ks ≠ #[] := by intro e; have hh := hAlign.ledger.size; simp [e] at hh; omega
    obtain ⟨ks',active,rfl⟩ := Array.exists_push_of_ne_empty hks
    exact ⟨ks',active,aligned_close_map hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp,by simp⟩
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
    have hinput : t.input=p.input := by
      unfold scanFlowEntry at ht
      simp only [bind,Except.bind] at ht
      repeat' split at ht
      all_goals first | contradiction | (cases ht; simp [advance_input,ScannerState.emit])
    refine ⟨ks,none,aligned_reset hAlign hdelta hlt ?_ ?_ ?_ ?_,?_⟩
    · rw [scanFlowEntry_preserves_flowLevel _ _ ht,hpd]
    · rw [scanFlowEntry_preserves_simpleKeyStack _ _ ht,preprocess_preserves_simpleKeyStack _ _ _ hp]
    · rw [scanFlowEntry_preserves_explicitKeyStack _ _ ht,preprocess_preserves_explicitKeyStack _ _ _ hp]
    · rw [hinput,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
    · intro _
      unfold scanFlowEntry at ht
      simp only [bind,Except.bind] at ht
      repeat' split at ht
      all_goals first | contradiction | (cases ht; exact ⟨rfl,rfl⟩)





end L4YAML.Tests.Guards.GrammarTrackedFlowAccept
