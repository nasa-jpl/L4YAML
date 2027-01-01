module
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitSpanTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleIndicators

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.Acceptance (TrailingOk)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction Fragment Effect Rel Domain comp comp_domain_left comp_domain_right comp_rel)
namespace L4YAML.Tests.Guards.GrammarOwnedColonTape

open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead QuietAt)

/-- Explicit entry start is the real separated `?`, never a plain `?x`. -/
def QuestionHead (s : SurfPos) : Prop :=
  s.chars.head? = some '?' ∧ s.chars[1]?.all isBlankBool = true

def BareSafe (a b : List Bool) (u : Role) (ps qs : List Bool) : Prop :=
  a.head? = some true → a=b → ps.head?=some false → qs.head?=some true → u=.fresh

inductive Tape : SurfPos → SurfPos → List Bool → List Bool → Role → Role →
    List Bool → List Bool → List Origin → List Origin → Nat → Bool → Prop where
  | nil {s stack r ps floor lock} (hf : floor ≤ stack.length := by simp) : Tape s s stack stack r r ps ps [] [] floor lock
  | atom {s m a b r u ps qs floor lock} : Fragment s m a b r u ps qs →
      (ha : floor ≤ a.length := by simp) → (hb : floor ≤ b.length := by simp) →
      (hq : lock = true → QuietAt floor a b r u ps qs := by simp [QuietAt]) →
      (hc : BareSafe a b r ps qs := by simp [BareSafe] <;> intro <;> simp_all) → Tape s m a b r u ps qs [] [] floor lock
  | append {s m f a b c r u v ps qs rs live explicit floor lock} :
      Tape s m a b r u ps qs live explicit floor lock → Tape m f b c u v qs rs [] [] floor lock → Tape s f a c r v ps rs live explicit floor lock
  | pending {origin k f : SurfPos} {owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {floor : Nat} {lock : Bool} :
      u = .fresh → owner ≠ [] → KeyHead origin → skipSep origin = origin → k.chars <:+ origin.chars → KeyOneLine origin k → GLit ':' k f →
      Tape origin k owner owner u v ps qs [] [] owner.length true →
      Fragment k f owner owner v w qs rs →
      (hf : floor ≤ owner.length := by simp) → (hq : lock = true → floor < owner.length := by simp) →
      Tape origin f owner owner u w ps rs [] [] floor lock
  | started {origin s k f : SurfPos} {stack owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {live explicit : List Origin} {floor : Nat} {lock : Bool} :
      owner ≠ [] → skipSep origin = origin → k.chars <:+ origin.chars → KeyOneLine origin k → GLit ':' k f →
      Tape s k stack owner u v ps qs live explicit owner.length true →
      Fragment k f owner owner v w qs rs →
      (hf : floor ≤ owner.length := by simp) → (hq : lock = true → floor < owner.length := by simp) →
      Tape s f stack owner u w ps rs (⟨owner.length,origin,k⟩::live) explicit floor lock

  | explicitPending {origin k f : SurfPos} {owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {floor : Nat} {lock : Bool} :
      u=.fresh → owner≠[] → QuestionHead origin → skipSep origin=origin → GLit ':' k f →
      Tape origin k owner owner u v ps qs [] [] owner.length true →
      Fragment k f owner owner v w qs rs →
      (hf : floor ≤ owner.length := by simp) → (hq : lock=true → floor < owner.length := by simp) →
      Tape origin f owner owner u w ps rs [] [] floor lock
  | explicitStarted {origin s k f : SurfPos} {stack owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {live explicit : List Origin} {floor : Nat} {lock : Bool} :
      owner≠[] → QuestionHead origin → skipSep origin=origin → GLit ':' k f →
      Tape s k stack owner u v ps qs live explicit owner.length true →
      Fragment k f owner owner v w qs rs →
      (hf : floor ≤ owner.length := by simp) → (hq : lock=true → floor < owner.length := by simp) →
      Tape s f stack owner u w ps rs live (⟨owner.length,origin,k⟩::explicit) floor lock

lemma Tape.lower {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {ls ex : List Origin} {floor low : Nat} {lock lock' : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) (hf : low ≤ floor)
    (hq : lock' = true → lock = true ∨ low < floor) : Tape s f a b u v ps qs ls ex low lock' := by
  induction h with
  | nil h => exact .nil (Nat.le_trans hf h)
  | atom h ha hb hq0 hc =>
    refine .atom h (Nat.le_trans hf ha) (Nat.le_trans hf hb) ?_ hc
    intro hl heq hab
    rcases hq hl with hlock | hlt
    · exact hq0 hlock (by omega) hab
    · omega
  | append _ _ ih1 ih2 => exact .append (ih1 hf hq) (ih2 hf hq)
  | pending hrole hne hkey h1 h2 h3 h4 hl hr hfloor hquiet _ =>
    refine .pending hrole hne hkey h1 h2 h3 h4 hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega
  | started hne h1 h2 h3 h4 hl hr hfloor hquiet _ =>
    refine .started hne h1 h2 h3 h4 hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega

  | explicitPending hrole hne hkey hhead hcol hl hr hfloor hquiet _ =>
    refine .explicitPending hrole hne hkey hhead hcol hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega
  | explicitStarted hne hkey hhead hcol hl hr hfloor hquiet _ =>
    refine .explicitStarted hne hkey hhead hcol hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega

lemma Tape.erase {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) :
    L4YAML.Tests.Guards.GrammarExplicitSpanTape.Tape s f a b u v ps qs ls ex floor lock := by
  induction h with
  | nil h => exact .nil h
  | atom h ha hb hq _ => exact .atom h ha hb hq
  | append _ _ ih1 ih2 => exact .append ih1 ih2
  | pending hrole hne hkey hhead hspan hline hcol _ hr hf hq ih1 =>
    exact .pending hrole hne hkey hhead hspan hline hcol ih1 (.atom hr) hf hq
  | started hne hhead hspan hline hcol _ hr hf hq ih1 =>
    exact .started hne hhead hspan hline hcol ih1 (.atom hr) hf hq
  | explicitPending hrole hne hkey hhead hcol _ hr hf hq ih1 =>
    exact .explicitPending hrole hne hkey hhead hcol ih1 (.atom hr) hf hq
  | explicitStarted hne hkey hhead hcol _ hr hf hq ih1 =>
    exact .explicitStarted hne hkey hhead hcol ih1 (.atom hr) hf hq

abbrev Balanced (mode : Bool) (e : Effect) (pre post : Demand) (s m : SurfPos) (kind : Option Bool := none) :=
  ∀ stack, (!stack.isEmpty) = mode → (∀ b, kind=some b → stack.head?=some b) → ∀ before, Can mode pre before →
    ∀ p ps, Domain e p →
    ∃ after q, Tape s m stack stack before after (p::ps) (q::ps) [] [] stack.length (e == .quiet) ∧ Can mode post after ∧ Rel e p q

abbrev ColonPiece (pre : Demand) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty)=true → ∀ before, Can true pre before →
    ∀ ps, ∃ after, Fragment s m stack stack before after (false::ps) (true::ps) ∧ Can true .mid after

lemma pieceWeaken {P Q : Demand} {s m : SurfPos} (h : ColonPiece P s m)
    (hp : ∀ r, Can true Q r → Can true P r := by intro r hr; cases r <;> simp_all [Can]) :
    ColonPiece Q s m := by
  intro a ha r hr ps
  exact h a ha r (hp _ hr) ps

lemma ownColon {s m : SurfPos} (h : Read true s m .colon) : ColonPiece .any s m := by
  intro a ha r _ ps
  exact ⟨.mid,.neutral (stack:=a) (before:=r) (act:=.colon) (ha.symm ▸ h) trivial (by simp [PhaseAction,ha]),rfl⟩

lemma ownGlued {s m : SurfPos} (h : Read true s m .gluedColon) : ColonPiece .json s m := by
  intro a ha r hr ps
  exact ⟨.mid,.neutral (stack:=a) (before:=r) (act:=.gluedColon) (ha.symm ▸ h) ⟨ha,hr⟩ (by simp [PhaseAction,ha]),rfl⟩

lemma weaken {kind : Option Bool} {mode : Bool} {e : Effect} {P Q R S : Demand} {s m : SurfPos}
    (h : Balanced mode e P Q s m kind)
    (hp : ∀ r, Can mode R r → Can mode P r := by intro r hr; cases r <;> simp_all [Can])
    (hq : ∀ r, Can mode Q r → Can mode S r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced mode e R S s m kind := by
  intro stack hm hk r hr p ps hd
  obtain ⟨t,q,ht,hqt,hrel⟩ := h stack hm hk r (hp _ hr) p ps hd
  exact ⟨t,q,ht,hq _ hqt,hrel⟩

lemma seq {kind : Option Bool} {mode : Bool} {e₁ e₂ : Effect} {P Q R : Demand} {s m f : SurfPos}
    (h : Balanced mode e₁ P Q s m kind) (h' : Balanced mode e₂ Q R m f kind) :
    Balanced mode (comp e₁ e₂) P R s f kind := by
  intro stack hm hk r hr p ps hd
  obtain ⟨u,q,hu,hqu,hrel⟩ := h stack hm hk r hr p ps (comp_domain_left _ _ _ hd)
  obtain ⟨v,t,hv,hsv,hrel'⟩ := h' stack hm hk u hqu q ps (comp_domain_right _ _ _ _ hd hrel)
  have hq : (comp e₁ e₂ == .quiet) = true → (e₁ == .quiet) = true ∧ (e₂ == .quiet) = true := by
    cases e₁ <;> cases e₂ <;> decide
  exact ⟨v,t,.append (hu.lower (Nat.le_refl _) (fun h => .inl (hq h).1)) (hv.lower (Nat.le_refl _) (fun h => .inl (hq h).2)),hsv,comp_rel _ _ _ _ _ hd hrel hrel'⟩

/-- Composition of the original key grammar and the colon grammar records
the exact original key-start witness; no scanner result is used. -/
lemma seqKeySpan {kind : Option Bool} {P : Demand} {s k m : SurfPos}
    (h : Balanced true .quiet .fresh P s k kind)
    (hkey : KeyHead s) (hhead : skipSep s = s) (hspan : k.chars <:+ s.chars) (hl : KeyOneLine s k) (hcol : GLit ':' k m)
    (h' : ColonPiece P k m) : Balanced true .colon .fresh .mid s m kind := by
  intro stack hm hk before hb p ps hp
  obtain ⟨u,q,ht,hu,hq⟩ := h stack hm hk before hb p ps trivial
  have hq' : q = p := hq
  subst q
  have hpf : p=false := hp
  subst p
  obtain ⟨v,ht',hv⟩ := h' stack hm u hu ps
  have hb' : before = .fresh := by simpa [Can] using hb
  have hn : stack ≠ [] := by intro hz; simp [hz] at hm
  exact ⟨v,true,.pending hb' hn hkey hhead hspan hl hcol ht ht',hv,⟨rfl,rfl⟩⟩

/-- The explicit sequence key begins with the original `?` and may span
lines. The question sets no value phase, and the key body is quiet at its
owner until its own colon; nested collections are still unconstrained. -/
lemma seqExplicitSpan {kind : Option Bool} {P : Demand} {s a k m : SurfPos}
    (hquestion : GLit '?' s a) (hblank : blankHead a.chars=true)
    (hbody : Balanced true .quiet .mid P a k kind) (hcol : GLit ':' k m)
    (h' : ColonPiece P k m) : Balanced true .colon .fresh .mid s m kind := by
  intro stack hm hk before hb p ps hp
  have he : p=false := hp
  subst p
  have hb' : before=.fresh := by simpa [Can] using hb
  subst before
  have hne : stack≠[] := by intro hz; simp [hz] at hm
  obtain ⟨u,q,ht,hu,hq⟩ := hbody stack hm hk .mid rfl false ps trivial
  have hq' : q=false := hq
  subst q
  obtain ⟨v,ht',hv⟩ := h' stack hm u hu ps
  have hhead : QuestionHead s := by
    cases hquestion
    refine ⟨rfl,?_⟩
    simpa [List.getElem?_cons_succ, List.head?_eq_getElem?] using L4YAML.Tests.Guards.GrammarRoleIndicators.blankHead_native hblank
  have hskip : skipSep s=s := by cases hquestion; simp [skipSep,skip]
  have hqread : Read (!stack.isEmpty) s a .question := .question hquestion (.inr hblank)
  have htq : Tape s a stack stack .fresh .mid (false::ps) (false::ps) [] [] stack.length true := by
    exact .atom (.neutral hqread (.inr rfl) (by simp [PhaseAction,hm]))
  exact ⟨v,true,.explicitPending rfl hne hhead hskip hcol (.append htq ht) ht',hv,⟨rfl,rfl⟩⟩

lemma entryify {kind : Option Bool} {mode : Bool} {e : Effect} {P Q : Demand} {s m : SurfPos}
    (h : Balanced mode e P Q s m kind) (he : Domain e false := by simp [Domain,comp]) :
    Balanced mode .entry P Q s m kind := by
  intro stack hm hk r hr p ps hd
  have hp : p = false := hd
  subst p
  obtain ⟨v,q,hv,hsv,_⟩ := h stack hm hk r hr false ps he
  exact ⟨v,q,hv.lower (Nat.le_refl _) (by intro h; contradiction),hsv,rfl⟩

lemma oneSep {kind : Option Bool} {mode : Bool} {P : Demand} {s m : SurfPos} (h : Read mode s m .trivia) :
    Balanced mode .quiet P P s m kind := by
  intro stack hm hk r hr p ps _
  exact ⟨r,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.trivia) (hm.symm ▸ h) trivial rfl),hr,rfl⟩
lemma oneOutside {kind : Option Bool} {s m : SurfPos} (h : Read false s m .outside) :
    Balanced false .quiet .any .mid s m kind := by
  intro stack hm hk r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.outside) (hm.symm ▸ h) hm rfl),rfl,rfl⟩
lemma onePlain {kind : Option Bool} {mode : Bool} {s m : SurfPos} (h : Read mode s m .plain) :
    Balanced mode .quiet .starter .node s m kind := by
  intro stack hm hk r hr p ps _
  refine ⟨.yaml,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.plain) (hm.symm ▸ h) ?_ rfl),by simp [Can],rfl⟩
  simpa [Need,hm] using hr
lemma oneJson {kind : Option Bool} {mode : Bool} {s m : SurfPos} (h : Read mode s m .json) :
    Balanced mode .quiet .starter .json s m kind := by
  intro stack hm hk r hr p ps _
  refine ⟨.json,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.json) (hm.symm ▸ h) ?_ rfl),rfl,rfl⟩
  simpa [Need,hm] using hr
lemma oneProp {kind : Option Bool} {mode : Bool} {s m : SurfPos} (h : Read mode s m .prop) :
    Balanced mode .quiet .starter .mid s m kind := by
  intro stack hm hk r hr p ps _
  refine ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.prop) (hm.symm ▸ h) ?_ rfl),rfl,rfl⟩
  simpa [Need,hm] using hr
lemma oneQuestion {kind : Option Bool} {mode : Bool} {s m : SurfPos} (h : Read mode s m .question) :
    Balanced mode (if mode then .fresh else .quiet) .fresh .mid s m kind := by
  cases mode
  · intro stack hm hk r hr p ps _
    exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h)
      (Or.inr hr) (by simp [PhaseAction,hm])),rfl,rfl⟩
  · intro stack hm hk r hr p ps hd
    exact ⟨.mid,false,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h)
      (Or.inr hr) (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma oneQuestionBlock {kind : Option Bool} {s m : SurfPos} (h : Read false s m .question) :
    Balanced false .quiet .any .mid s m kind := by
  intro stack hm hk r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h) (Or.inl hm) (by simp [PhaseAction,hm])),rfl,rfl⟩
lemma oneColon  {mode : Bool} {s m : SurfPos} (h : Read mode s m .colon) :
    Balanced mode (if mode then .colon else .quiet) .any .mid s m (some false) := by
  cases mode
  · intro stack hm hk r _ p ps _
    exact ⟨.mid,p,.atom (hc:=by simp [BareSafe,hk false rfl]) (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial
      (by simp [PhaseAction,hm])),rfl,rfl⟩
  · intro stack hm hk r _ p ps hd
    exact ⟨.mid,true,.atom (hc:=by simp [BareSafe,hk false rfl]) (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial
      (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma oneGluedColon  {s m : SurfPos} (h : Read true s m .gluedColon) :
    Balanced true .colon .json .mid s m (some false) := by
  intro stack hm hk r hr p ps hd
  exact ⟨.mid,true,.atom (hc:=by simp [BareSafe,hk false rfl]) (.neutral (stack:=stack) (before:=r) (act:=.gluedColon) (hm.symm ▸ h) ⟨hm,hr⟩
    (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma emptyColon {kind : Option Bool} {s m : SurfPos} (h : Read true s m .colon) :
    Balanced true .colon .fresh .mid s m kind := by
  intro stack hm hk r hr p ps hd
  have he : r=.fresh := hr
  exact ⟨.mid,true,.atom (hc:=by simp [BareSafe,he]) (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial
      (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma blockColon {kind : Option Bool} {s m : SurfPos} (h : Read false s m .colon) :
    Balanced false .quiet .any .mid s m kind := by
  intro stack hm hk r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial
      (by simp [PhaseAction,hm])),rfl,rfl⟩

lemma restrictKind {mode : Bool} {e : Effect} {P Q : Demand} {s m : SurfPos} {kind : Option Bool}
    (h : Balanced mode e P Q s m none) : Balanced mode e P Q s m kind :=
  fun a ha _ r hr p ps hd => h a ha (by simp) r hr p ps hd

lemma oneComma {kind : Option Bool} {s m : SurfPos} (h : Read true s m .comma) :
    Balanced true .reset .node .fresh s m kind := by
  intro stack hm hk r hr p ps _
  exact ⟨.fresh,false,.atom (.neutral (stack:=stack) (before:=r) (act:=.comma) (hm.symm ▸ h) ⟨hm,hr⟩ rfl),rfl,rfl⟩
lemma oneDash {kind : Option Bool} {s m : SurfPos} (h : Read false s m .dash) :
    Balanced false .quiet .any .mid s m kind := by
  intro stack hm hk r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.dash) (hm.symm ▸ h) hm rfl),rfl,rfl⟩

lemma surroundSeq {kind : Option Bool} {mode : Bool} {e : Effect} {s a b f : SurfPos} (l : GLit '[' s a)
    (h : Balanced true e .fresh .any a b none) (r : GLit ']' b f) (htrail : OuterEnd mode f)
    (he : Domain e false := by simp [Domain,comp]) :
    Balanced mode .quiet .starter .json s f kind := by
  intro stack hm hk before hbefore p ps _
  obtain ⟨after,q,ha,_,_⟩ := h (true::stack) rfl (by simp) .fresh rfl false (p::ps) he
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,p,.append (.atom (.seqOpen l (hm.symm ▸ hbefore))) (.append (ha.lower (by simp) (fun _ => .inr (by simp))) (.atom (.seqClose r ht))),rfl,rfl⟩
lemma surroundMap {kind : Option Bool} {mode : Bool} {e : Effect} {s a b f : SurfPos} (l : GLit '{' s a)
    (h : Balanced true e .fresh .any a b (some false)) (r : GLit '}' b f) (htrail : OuterEnd mode f)
    (he : Domain e false := by simp [Domain,comp]) :
    Balanced mode .quiet .starter .json s f kind := by
  intro stack hm hk before hbefore p ps _
  obtain ⟨after,q,ha,_,_⟩ := h (false::stack) rfl (by intro b hb; cases hb; rfl) .fresh rfl false (p::ps) he
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,p,.append (.atom (.mapOpen l (hm.symm ▸ hbefore))) (.append (ha.lower (by simp) (fun _ => .inr (by simp))) (.atom (.mapClose r ht))),rfl,rfl⟩

lemma optSep {kind : Option Bool} {mode : Bool} {P : Demand} {Q : SurfPos → SurfPos → Prop}
    (liftP : ∀ {s m}, Q s m → Balanced mode .quiet P P s m kind) {s m} (h : GOpt Q s m) :
    Balanced mode .quiet P P s m kind := by
  cases h with
  | none => exact fun _ _ _ r hr p _ _ => ⟨r,p,.nil,hr,rfl⟩
  | some _ h => exact liftP h

lemma flowcast {kind : Option Bool} {c : YamlContext} {P Q : Demand} {e : Effect} {s m : SurfPos}
    (h : L4YAML.Tests.Guards.GrammarContextTape.inside c = true)
    (p : Balanced (L4YAML.Tests.Guards.GrammarContextTape.inside c) e P Q s m none) : Balanced true e P Q s m kind :=
  restrictKind (h ▸ p)
lemma bcast {kind : Option Bool} {P Q : Demand} {s m : SurfPos} (h : Balanced false .quiet P Q s m kind)
    (hp : ∀ r, Can false .any r → Can false P r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced false .quiet .any .any s m kind := weaken h hp (fun _ _ => trivial)
lemma empty {kind : Option Bool} {mode : Bool} {P : Demand} {s : SurfPos} : Balanced mode .quiet P P s s kind :=
  fun _ _ _ r hr p _ _ => ⟨r,p,.nil,hr,rfl⟩
end L4YAML.Tests.Guards.GrammarOwnedColonTape
