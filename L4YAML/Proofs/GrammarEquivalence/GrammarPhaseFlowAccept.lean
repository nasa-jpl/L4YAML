module
public import L4YAML.Proofs.GrammarEquivalence.GrammarAlignedEntryPhase

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan (FlowReceipt)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar read_seek_flow)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarPhaseFlowAccept

inductive Piece : Char → SurfPos → SurfPos → List Bool → List Bool → Role → Role →
    List Bool → List Bool → Prop where
  | openSeq {s m stack before ps} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Piece '[' s m stack (true::stack) before .fresh ps (false::ps)
  | closeSeq {s m stack before p ps} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Piece ']' s m (true::stack) stack before .json (p::ps) ps
  | openMap {s m stack before ps} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Piece '{' s m stack (false::stack) before .fresh ps (false::ps)
  | closeMap {s m stack before p ps} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Piece '}' s m (false::stack) stack before .json (p::ps) ps
  | comma {s m stack before p ps} : GLit ',' s m → (!stack.isEmpty) = true → before ≠ .fresh →
      Piece ',' s m stack stack before .fresh (p::ps) (false::ps)

lemma Piece.erase {c s m a b u v ps rs} (h : Piece c s m a b u v ps rs) :
    L4YAML.Tests.Guards.GrammarRoleFlowSeek.Piece c s m a b u v := by
  cases h with
  | openSeq h hr => exact .openSeq h hr
  | closeSeq h ht => exact .closeSeq h ht
  | openMap h hr => exact .openMap h hr
  | closeMap h ht => exact .closeMap h ht
  | comma h hm hr => exact .comma h hm hr

lemma fragment_seek {s m q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Fragment s m a b u v ps rs) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) :
    (a = b ∧ ps = rs ∧ RoleRel a u v ∧ skipSep m = q) ∨ Piece c q m a b u v ps rs := by
  cases h with
  | @neutral a u act p z ps h hn hp =>
    rcases read_seek_flow h hn hc hq hch with ⟨hs,hact⟩ | ⟨rfl,rfl,hl⟩
    · rcases hact with rfl | he
      · cases hp
        exact .inl ⟨rfl,rfl,Or.inr rfl,hs⟩
      · have hnil : a = [] := by cases a <;> simp_all
        have hsame : z = p := by
          subst a
          cases h <;> simp_all [Need,PhaseAction]
        cases hsame
        exact .inl ⟨rfl,rfl,Or.inl hnil,hs⟩
    · cases hp
      exact .inr (.comma hl hn.1 hn.2)
  | seqOpen h hr =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.openSeq (.mk _ _) hr)
  | seqClose h ht =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.closeSeq (.mk _ _) ht)
  | mapOpen h hr =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.openMap (.mk _ _) hr)
  | mapClose h ht =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.closeMap (.mk _ _) ht)


lemma piece_sync {s t : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    {c : Char} (h : Piece c q r a b u v ps rs)
    (hp : Sync s ps (keyMark s.tokens s.simpleKey))
    (hf : FlowSync s) (hd : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    Sync t rs (activeMark t) := by
  have hsize := hf.2.trans hf.1.symm
  replace hd := peel_flowAdj hd
  cases h with
  | openSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    exact seq_open_sync hp hsize
  | openMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    exact map_open_sync hp hsize
  | closeSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t; apply seq_close_sync hp (by omega) hsize)
  | closeMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t; apply map_close_sync hp (by omega) hsize)
  | comma _ _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t; exact comma_sync hp (by simp [ScannerState.inFlow]; omega) (by assumption))



end L4YAML.Tests.Guards.GrammarPhaseFlowAccept
