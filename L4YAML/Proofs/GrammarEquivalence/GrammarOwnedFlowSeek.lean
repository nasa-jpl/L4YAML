module
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept

@[expose] public section
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarPhaseFlowAccept (Piece fragment_seek)
namespace L4YAML.Tests.Guards.GrammarOwnedFlowSeek

lemma seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps rs live ex floor lock) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) :
    (a = b ∧ ps = rs ∧ RoleRel a u v ∧ skipSep f = q ∧ live=[] ∧ ex=[]) ∨
    ∃ r k x y qs nextLive nextEx, RoleRel a u x ∧ Piece c q r a k x y ps qs ∧
      Tape r f k b y v qs rs nextLive nextEx floor lock ∧ Delta a.length q x live nextLive ∧ ExplicitDelta a.length q x ex nextEx ∧
      (lock=true → QuietAt floor a k x y ps qs) ∧ (∀ n ∈ nextLive, QuietAt n.depth a k x y ps qs) ∧ (∀ n ∈ nextEx, QuietAt n.depth a k x y ps qs) := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl,rfl⟩
  | atom h ha hb hquiet _ =>
    rcases fragment_seek h hc hq hch with ⟨rfl,rfl,hr,hs⟩ | hp
    · exact .inl ⟨rfl,rfl,hr,hs,rfl,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],[],Or.inr rfl,hp,.nil hb,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,hquiet,by simp,by simp⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,k,x,y,qs,ls,es,hrel,hp,ht,hd,hex,hquiet,hnotes,henotes⟩
    · rcases ih2 hskip with ⟨rfl,rfl,hr',hf,_,_⟩ | ⟨r,k,x,y,qs,ls,es,hr',hp,ht,hd,hex,hquiet,hnotes,henotes⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf,rfl,rfl⟩
      · exact .inr ⟨r,k,x,y,qs,ls,es,hrole.trans hr',hp,ht,hd,hex,hquiet,hnotes,henotes⟩
    · exact .inr ⟨r,k,x,y,qs,ls,es,hrel,hp,.append ht hr,hd,hex,hquiet,hnotes,henotes⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hq with ⟨_,_,_,hskip,_,_⟩ | ⟨r,d,x,y,zs,ls,es,hrel,hp,ht,hd,hex,hquiet,hnotes,henotes⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some c := hskip ▸ hch
      cases hcol
      simp at hh; subst c; simp [FlowChar] at hc
    · let n : Origin := ⟨owner.length,origin,k⟩
      have he := hhead.symm.trans hq
      exact .inr ⟨r,d,x,y,zs,n::ls,es,hrel,hp,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.start hd n rfl he ((hrel.resolve_left hne).symm.trans hrole) (he ▸ hkey),hex,
        by intro h he; have := hlock h; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl | hm; exact hquiet rfl; exact hnotes m hm,henotes⟩
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,d,x,y,zs,ls,es,hrel,hp,ht,hd,hex,hquiet,hnotes,henotes⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some c := hskip ▸ hch
      cases hcol
      simp at hh; subst c; simp [FlowChar] at hc
    · exact .inr ⟨r,d,x,y,zs,_,es,hrel,hp,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,hex,
        by intro h he; have := hlock h; have := hl.erase.bounds.1; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl | hm; exact hquiet rfl; exact hnotes m hm,henotes⟩

  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    have he := hhead.symm.trans hq
    have hh := hkey.1
    rw [he,hch] at hh
    cases hh
    simp [FlowChar] at hc
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,d,x,y,zs,ls,es,hrel,hp,ht,hd,hex,hquiet,hnotes,henotes⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some c := hskip ▸ hch
      cases hcol
      simp at hh; subst c; simp [FlowChar] at hc
    · exact .inr ⟨r,d,x,y,zs,ls,_,hrel,hp,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,ExplicitDelta.keep hex _,
        by intro h he; have := hlock h; have := hl.erase.bounds.1; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm⟩

end L4YAML.Tests.Guards.GrammarOwnedFlowSeek
