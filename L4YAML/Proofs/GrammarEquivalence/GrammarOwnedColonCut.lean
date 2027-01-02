module
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonGrammar
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitSpanCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarSignificant

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarRoleTape (Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower)
open L4YAML.Tests.Guards.GrammarEntryPhaseCut (flow_colon_phase)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead QuietAt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut (Delta colon_not_idle)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut (ExplicitDelta)
open L4YAML.Tests.Guards.GrammarSignificant (Significant fragment_next)
namespace L4YAML.Tests.Guards.GrammarOwnedColonCut

open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)

lemma colon_sig {k f : SurfPos} {a : List Bool} {v w : Role} {qs rs : List Bool}
    (hc : GLit ':' k f) (hr : Fragment k f a a v w qs rs) :
    (skipSep k).chars ≠ [] ∧ Significant (skipSep k) f a a v w qs rs := by
  have hk : skipSep k=k := by cases hc; simp [skipSep,skip]
  have hn : k.chars ≠ [] := by cases hc; simp
  rcases fragment_next hr with h | ⟨_,_,hs⟩
  · exact False.elim (colon_not_idle hc h.2.2.2)
  · exact ⟨hk.symm ▸ hn,hk.symm ▸ hs⟩

/-- Exact ownership: an unpaired false-to-true entry transition at a
sequence must begin with a fresh key; otherwise an original note owns it. -/
def OwnerReceipt (a b : List Bool) (x : Role) (ps rs : List Bool) (q : SurfPos) (live ex : List Origin) : Prop :=
  a.head?=some true → a=b → ps.head?=some false → rs.head?=some true →
  x=.fresh ∨ (∃ n ∈ live, n.depth=a.length ∧ n.colon=q) ∨ (∃ n ∈ ex, n.depth=a.length ∧ n.colon=q)

/-- The exact source zipper preserves both kinds of outstanding key. The
explicit and implicit notes are disjoint and both carry their own quiet
body at their own owner depth. -/
lemma next {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs live ex floor lock) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep f ∧ live=[] ∧ ex=[]) ∨
    ∃ r k x y rs nextLive nextEx, RoleRel a u x ∧ (skipSep s).chars≠[] ∧
      Significant (skipSep s) r a k x y ps rs ∧ Tape r f k b y v rs qs nextLive nextEx floor lock ∧
      Delta a.length (skipSep s) x live nextLive ∧ ExplicitDelta a.length (skipSep s) x ex nextEx ∧
      (lock=true → QuietAt floor a k x y ps rs) ∧
      (∀ n ∈ nextLive, QuietAt n.depth a k x y ps rs) ∧ (∀ n ∈ nextEx, QuietAt n.depth a k x y ps rs) ∧ OwnerReceipt a k x ps rs (skipSep s) live ex := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,rfl,rfl,rfl⟩
  | atom h ha hb hquiet hsafe =>
    rcases fragment_next h with h0 | ⟨hf,hn,hsig⟩
    · exact .inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2,rfl,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],[],Or.inr rfl,by rw [hf]; exact hn,by rw [hf]; exact hsig,.nil hb,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,hquiet,by simp,by simp,fun h1 h2 h3 h4 => .inl (hsafe h1 h2 h3 h4)⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh,_,_⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh,rfl,rfl⟩
      · rw [←hskip] at hn hf hd hex hown
        exact .inr ⟨r,k,x,y,rs,ls,es,hsync.trans hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
    · exact .inr ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,.append ht hr,hd,hex,hquiet,hnotes,henotes,hown⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
    · have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      have hrel := hsync.resolve_left hne
      obtain ⟨hn,hf⟩ := colon_sig hcol hr
      rw [←hskip] at hn hf
      exact .inr ⟨f,owner,v,w,rs,[],[],hsync,hn,hf,.nil hfloor,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,
        by intro h he; have := hlock h; omega,by simp,by simp,fun _ _ _ _ => .inl (hrel.symm.trans hrole)⟩
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,n::ls,es,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.start hd n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),hex,
        by intro h he; have := hlock h; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact hnotes m hm,henotes,by simpa [OwnerReceipt] using hown⟩
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
    · have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      obtain ⟨hn,hf⟩ := colon_sig hcol hr
      rw [←hskip] at hn hf
      exact .inr ⟨f,a,v,w,rs,[],[],hsync,hn,hf,.nil hfloor,
        Delta.finish (Delta.same _ _ _ []) ⟨a.length,origin,k⟩ rfl (hk.symm.trans hskip.symm),ExplicitDelta.same _ _ _ [],
        by intro h he; have := hlock h; omega,by simp,by simp,fun _ _ _ _ => .inr (.inl ⟨⟨a.length,origin,k⟩,by simp,rfl,hk.symm.trans hskip.symm⟩)⟩
    · exact .inr ⟨r,d,x,y,ts,_,es,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,hex,
        by intro h he; have := hlock h; have := hl.erase.bounds.1; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact hnotes m hm,henotes,by intro h1 h2 h3 h4; rcases hown h1 h2 h3 h4 with h|h|h; exact .inl h; obtain ⟨n,hm,hdep,hcol'⟩ := h; exact .inr (.inl ⟨n,by simp [hm],hdep,hcol'⟩); exact .inr (.inr h)⟩
  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [hhead,he] at hskip
      have hh := hkey.1
      rw [hskip] at hh
      cases hcol; simp at hh
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,ls,n::es,hrel,hn,hf,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,
        ExplicitDelta.start hex n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),
        by intro h he; have := hlock h; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm,by simpa [OwnerReceipt] using hown⟩
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown⟩
    · have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      obtain ⟨hn,hf⟩ := colon_sig hcol hr
      rw [←hskip] at hn hf
      exact .inr ⟨f,a,v,w,rs,[],[],hsync,hn,hf,.nil hfloor,
        Delta.same _ _ _ [],ExplicitDelta.finish (ExplicitDelta.same _ _ _ []) ⟨a.length,origin,k⟩ rfl (hk.symm.trans hskip.symm),
        by intro h he; have := hlock h; omega,by simp,by simp,fun _ _ _ _ => .inr (.inr ⟨⟨a.length,origin,k⟩,by simp,rfl,hk.symm.trans hskip.symm⟩)⟩
    · exact .inr ⟨r,d,x,y,ts,ls,_,hrel,hn,hf,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,ExplicitDelta.keep hex _,
        by intro h he; have := hlock h; have := hl.erase.bounds.1; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm,by intro h1 h2 h3 h4; rcases hown h1 h2 h3 h4 with h|h|h; exact .inl h; exact .inr (.inl h); obtain ⟨n,hm,hdep,hcol'⟩ := h; exact .inr (.inr ⟨n,by simp [hm],hdep,hcol'⟩)⟩

lemma significant_colon {s m : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant s m a b u v ps rs)
    (hf : a ≠ []) (hc : s.chars.head? = some ':')
    (hselect : SourceColonFollower s ∨ u = .json)
    :
    ∃ tail, ps = false::tail ∧ rs = true::tail ∧ a=b ∧ v=.mid ∧
      GLit ':' s m ∧ (OrdinaryColonFollow m.chars ∨ u=.json) := by
  have hm : (!a.isEmpty) = true := by cases a <;> simp_all
  cases h with
  | seqOpen h _ => cases h; simp at hc
  | seqClose h _ => cases h; simp at hc
  | mapOpen h _ => cases h; simp at hc
  | mapClose h _ => cases h; simp at hc
  | neutral h hn hp hsig hout =>
    cases h with
    | sep h => exact False.elim (hsig rfl)
    | inlineSep h => exact False.elim (hsig rfl)
    | indent h => exact False.elim (hsig rfl)
    | comments h => exact False.elim (hsig rfl)
    | lineComment h => exact False.elim (hsig rfl)
    | emptyNode h => exact False.elim (hsig rfl)
    | docPrefix h => simp [Need,hm] at hn
    | directive h => simp [Need,hm] at hn
    | docStart h => simp [Need,hm] at hn
    | docEnd h => simp [Need,hm] at hn
    | literal h _ => simp [Need,hm] at hn
    | folded h _ => simp [Need,hm] at hn
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc
    | quotedSingle h _ _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | quotedDouble h _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | dash h => cases h; simp at hc
    | question h _ => cases h; simp at hc
    | comma h => cases h; simp at hc
    | plain h hctx _ =>
      rcases hselect with hs | hj
      · obtain ⟨_,hf',_⟩ := plain_steps h
        cases hf' with
        | nonIndicator ch rest col _ hi =>
          simp at hc; subst ch; exact (hi (by decide)).elim
        | dashSafe _ _ _ _ => simp at hc
        | questionSafe _ _ _ _ => simp at hc
        | colonSafe next rest col hs' =>
          simp [SourceColonFollower] at hs
          rcases hs with hblank | hflow
          · exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hblank (plainSafe_nsChar hs')).elim
          · have hc' : inside _ = true := hctx.symm.trans hm
            cases ‹YamlContext› <;> simp [inside] at hc'
            all_goals exact (hs'.2 ((isFlowIndicator_iff next).mp hflow)).elim
      · rw [hj] at hn
        simp [Need,Can,hm] at hn
    | colon h ho =>
      obtain ⟨hp1,hp2⟩ := flow_colon_phase hm (Or.inl rfl) hp
      refine ⟨_,by rw [hp1],by rw [hp2],rfl,rfl,h,Or.inl ?_⟩
      exact ho.resolve_left (by simp [hm])
    | gluedColon h =>
      obtain ⟨hp1,hp2⟩ := flow_colon_phase hm (Or.inr rfl) hp
      exact ⟨_,by rw [hp1],by rw [hp2],rfl,rfl,h,Or.inr hn.2⟩


end L4YAML.Tests.Guards.GrammarOwnedColonCut
