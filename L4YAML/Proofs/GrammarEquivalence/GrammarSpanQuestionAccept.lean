module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSpanColonAccept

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


open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSpanQuestionAccept

lemma fragment_seek {s m q : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps rs) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all isBlankBool = true) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep m=q) ∨
    (a=b ∧ ps=rs ∧ u=.fresh ∧ v=.mid ∧ GLit '?' q m ∧ blankHead m.chars=true ∧ ps.head?=some false) := by
  have he : (skipSep s).chars.head? = some '?' := hq ▸ hc
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp =>
    rcases read_seek_question h hn hq hc hb with ⟨hs,hact⟩ | ⟨rfl,hl,hblank⟩
    · rcases hact with rfl | hm
      · cases hp
        exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,hs⟩
      · simp [hflow] at hm
    · simp [Need,hflow] at hn
      simp [hflow] at hblank
      simp [PhaseAction,hflow] at hp
      obtain ⟨h1,h2⟩ := hp
      simp [h1,h2,hn,hblank]
      exact .inr ⟨rfl,hl⟩
  | seqOpen h _ => cases h; simp [skipSep,skip] at he
  | seqClose h _ => cases h; simp [skipSep,skip] at he
  | mapOpen h _ => cases h; simp [skipSep,skip] at he
  | mapClose h _ => cases h; simp [skipSep,skip] at he



end L4YAML.Tests.Guards.GrammarSpanQuestionAccept
