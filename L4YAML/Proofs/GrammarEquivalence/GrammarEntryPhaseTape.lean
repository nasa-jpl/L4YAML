module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleTape

@[expose] public section
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.Acceptance (TrailingOk)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read)
namespace L4YAML.Tests.Guards.GrammarEntryPhaseTape

/-- The bit records whether a value indicator has already occurred in this
entry. Every flow opener saves the parent's bit and seeds a fresh child. -/
def PhaseAction (mode : Bool) (act : Action) (prior next : Bool) : Prop :=
  match act with
  | .colon | .gluedColon => if mode then prior = false ∧ next = true else next = prior
  | .question => if mode then prior = false ∧ next = false else next = prior
  | .comma => next = false
  | _ => next = prior

inductive Fragment : SurfPos → SurfPos → List Bool → List Bool → Role → Role →
    List Bool → List Bool → Prop where
  | neutral {s m stack before act p q ps} :
      Read (!stack.isEmpty) s m act → Need (!stack.isEmpty) before act →
      PhaseAction (!stack.isEmpty) act p q →
      Fragment s m stack stack before (After before act) (p::ps) (q::ps)
  | seqOpen {s m stack before ps} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Fragment s m stack (true::stack) before .fresh ps (false::ps)
  | seqClose {s m stack before p ps} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Fragment s m (true::stack) stack before .json (p::ps) ps
  | mapOpen {s m stack before ps} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Fragment s m stack (false::stack) before .fresh ps (false::ps)
  | mapClose {s m stack before p ps} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Fragment s m (false::stack) stack before .json (p::ps) ps

inductive Tape : SurfPos → SurfPos → List Bool → List Bool → Role → Role →
    List Bool → List Bool → Prop where
  | nil {s stack r ps} : Tape s s stack stack r r ps ps
  | atom {s m a b r u ps qs} : Fragment s m a b r u ps qs → Tape s m a b r u ps qs
  | append {s m f a b c r u v ps qs rs} :
      Tape s m a b r u ps qs → Tape m f b c u v qs rs → Tape s f a c r v ps rs

/-- Finite abstract transfer functions: the phase at one collection level
can be preserved, consumed by a colon, reset by an entry separator, or
summarized over a nonempty entry list. No grammar control flow is inferred
from scanner success. -/
inductive Effect where
  | quiet | colon | reset | fresh | entry | any | setTrue | dead
  deriving DecidableEq, Repr

def Rel (e : Effect) (p q : Bool) : Prop :=
  match e with
  | .quiet => q = p
  | .colon => p = false ∧ q = true
  | .reset => q = false
  | .fresh => p = false ∧ q = false
  | .entry => p = false
  | .any => True
  | .setTrue => q = true
  | .dead => False

def Domain (e : Effect) (p : Bool) : Prop :=
  match e with
  | .colon | .fresh | .entry => p = false
  | .dead => False
  | _ => True

def comp : Effect → Effect → Effect
  | .quiet, e => e
  | e, .quiet => e
  | .dead, _ | _, .dead => .dead
  | .colon, .reset | .entry, .reset | .fresh, .reset => .fresh
  | .fresh, .entry => .entry
  | .fresh, .colon => .colon
  | .fresh, .fresh => .fresh
  | .reset, .entry => .any
  | .reset, .colon => .setTrue
  | .reset, .fresh | .reset, .reset => .reset
  | .colon, .setTrue | .entry, .setTrue | .fresh, .setTrue => .colon
  | .colon, .any | .entry, .any | .fresh, .any => .entry
  | .reset, .setTrue | .any, .setTrue | .setTrue, .setTrue => .setTrue
  | .any, .reset | .setTrue, .reset => .reset
  | .reset, .any | .any, .any | .setTrue, .any => .any
  | _, _ => .dead

lemma comp_domain_left (a b : Effect) (p : Bool) :
    Domain (comp a b) p → Domain a p := by cases a <;> cases b <;> cases p <;> simp [Domain,Rel,comp]
lemma comp_domain_right (a b : Effect) (p q : Bool) :
    Domain (comp a b) p → Rel a p q → Domain b q := by
  cases a <;> cases b <;> cases p <;> cases q <;> simp [Domain,Rel,comp]
lemma comp_rel (a b : Effect) (p q r : Bool) :
    Domain (comp a b) p → Rel a p q → Rel b q r → Rel (comp a b) p r := by
  cases a <;> cases b <;> cases p <;> cases q <;> cases r <;> simp [Domain,Rel,comp]

abbrev Balanced (mode : Bool) (e : Effect) (pre post : Demand) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty) = mode → ∀ before, Can mode pre before →
    ∀ p ps, Domain e p →
    ∃ after q, Tape s m stack stack before after (p::ps) (q::ps) ∧ Can mode post after ∧ Rel e p q

lemma weaken {mode : Bool} {e : Effect} {P Q R S : Demand} {s m : SurfPos}
    (h : Balanced mode e P Q s m)
    (hp : ∀ r, Can mode R r → Can mode P r := by intro r hr; cases r <;> simp_all [Can])
    (hq : ∀ r, Can mode Q r → Can mode S r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced mode e R S s m := by
  intro stack hm r hr p ps hd
  obtain ⟨t,q,ht,hqt,hrel⟩ := h stack hm r (hp _ hr) p ps hd
  exact ⟨t,q,ht,hq _ hqt,hrel⟩

lemma seq {mode : Bool} {e₁ e₂ : Effect} {P Q R : Demand} {s m f : SurfPos}
    (h : Balanced mode e₁ P Q s m) (h' : Balanced mode e₂ Q R m f) :
    Balanced mode (comp e₁ e₂) P R s f := by
  intro stack hm r hr p ps hd
  obtain ⟨u,q,hu,hqu,hrel⟩ := h stack hm r hr p ps (comp_domain_left _ _ _ hd)
  obtain ⟨v,t,hv,hsv,hrel'⟩ := h' stack hm u hqu q ps (comp_domain_right _ _ _ _ hd hrel)
  exact ⟨v,t,.append hu hv,hsv,comp_rel _ _ _ _ _ hd hrel hrel'⟩


lemma oneSep {mode : Bool} {P : Demand} {s m : SurfPos} (h : Read mode s m .trivia) :
    Balanced mode .quiet P P s m := by
  intro stack hm r hr p ps _
  exact ⟨r,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.trivia) (hm.symm ▸ h) trivial rfl),hr,rfl⟩
lemma oneOutside {s m : SurfPos} (h : Read false s m .outside) :
    Balanced false .quiet .any .mid s m := by
  intro stack hm r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.outside) (hm.symm ▸ h) hm rfl),rfl,rfl⟩
lemma oneProp {mode : Bool} {s m : SurfPos} (h : Read mode s m .prop) :
    Balanced mode .quiet .starter .mid s m := by
  intro stack hm r hr p ps _
  refine ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.prop) (hm.symm ▸ h) ?_ rfl),rfl,rfl⟩
  simpa [Need,hm] using hr
lemma oneQuestionBlock {s m : SurfPos} (h : Read false s m .question) :
    Balanced false .quiet .any .mid s m := by
  intro stack hm r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h) (Or.inl hm) (by simp [PhaseAction,hm])),rfl,rfl⟩
lemma oneDash {s m : SurfPos} (h : Read false s m .dash) :
    Balanced false .quiet .any .mid s m := by
  intro stack hm r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.dash) (hm.symm ▸ h) hm rfl),rfl,rfl⟩



lemma bcast {P Q : Demand} {s m : SurfPos} (h : Balanced false .quiet P Q s m)
    (hp : ∀ r, Can false .any r → Can false P r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced false .quiet .any .any s m := weaken h hp (fun _ _ => trivial)
lemma empty {mode : Bool} {P : Demand} {s : SurfPos} : Balanced mode .quiet P P s s :=
  fun _ _ r hr p _ _ => ⟨r,p,.nil,hr,rfl⟩
end L4YAML.Tests.Guards.GrammarEntryPhaseTape
