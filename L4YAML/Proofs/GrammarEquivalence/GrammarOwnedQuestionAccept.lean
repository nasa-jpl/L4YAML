module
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
namespace L4YAML.Tests.Guards.GrammarOwnedQuestionAccept

lemma tape_seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role} {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps rs live ex floor lock) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all isBlankBool = true) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=q ∧ live=[] ∧ ex=[]) ∨
    ∃ r nextLive nextEx, u=.fresh ∧ GLit '?' q r ∧ blankHead r.chars=true ∧ ps.head?=some false ∧
      Tape r f a b .mid v ps rs nextLive nextEx floor lock ∧ Delta a.length q .fresh live nextLive ∧ ExplicitDelta a.length q .fresh ex nextEx := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl,rfl⟩
  | atom h ha hb' hquiet _ =>
    rcases fragment_seek h hf hq hc hb with ⟨rfl,rfl,hrole,hs⟩ | ⟨rfl,rfl,rfl,rfl,hl,hblank,hp⟩
    · exact .inl ⟨rfl,rfl,hrole,hs,rfl,rfl⟩
    · exact .inr ⟨_,[],[],rfl,hl,hblank,hp,.nil hb',Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · rcases ih2 hf hskip with ⟨rfl,rfl,hr',hf',_,_⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf',rfl,rfl⟩
      · exact .inr ⟨r,ls,es,(hrole.resolve_left hf).trans hu,hlit,hblank,hp,ht,hd,hex⟩
    · exact .inr ⟨r,ls,es,hu,hlit,hblank,hp,.append ht hr,hd,hex⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    exact False.elim (key_head_no_question ((hhead.symm.trans hq) ▸ hkey) hc hb)
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some '?' := hskip ▸ hc
      cases hcol; simp at hh
    · exact .inr ⟨r,_,es,hu,hlit,hblank,hp,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,hex⟩

  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hf hq with ⟨_,_,_,hskip,_,_⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head?=some '?' := hskip ▸ hc
      cases hcol; simp at hh
    · let n : Origin := ⟨owner.length,origin,k⟩
      have he := hhead.symm.trans hq
      exact .inr ⟨r,ls,n::es,hu,hlit,hblank,hp,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,
        ExplicitDelta.start hex n rfl he rfl (he ▸ hkey)⟩
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head?=some '?' := hskip ▸ hc
      cases hcol; simp at hh
    · exact .inr ⟨r,ls,_,hu,hlit,hblank,hp,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,ExplicitDelta.keep hex _⟩




end L4YAML.Tests.Guards.GrammarOwnedQuestionAccept
