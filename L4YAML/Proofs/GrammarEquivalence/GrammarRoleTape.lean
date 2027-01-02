module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowFollowTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarOuterTrailing

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarContextTape (inside inside_inFlowCtx)
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.Acceptance (TrailingOk)
namespace L4YAML.Tests.Guards.GrammarRoleTape

inductive Role where
  | fresh | mid | yaml | json
  deriving DecidableEq, Repr
inductive Demand where
  | any | starter | fresh | mid | node | json
  deriving DecidableEq, Repr

def Can (mode : Bool) (d : Demand) (r : Role) : Prop :=
  match d with
  | .any => True
  | .starter => mode = false ∨ r = .fresh ∨ r = .mid
  | .fresh => r = .fresh
  | .mid => r = .mid
  | .node => r ≠ .fresh
  | .json => r = .json

inductive Action where
  | trivia | outside | plain | json | prop | question | colon | gluedColon | comma | dash

def Need (mode : Bool) (r : Role) (a : Action) : Prop :=
  match a with
  | .trivia | .colon => True
  | .gluedColon => mode = true ∧ r = .json
  | .outside | .dash => mode = false
  | .plain | .json | .prop => Can mode .starter r
  | .question => mode = false ∨ r = .fresh
  | .comma => mode = true ∧ r ≠ .fresh

def After (r : Role) : Action → Role
  | .trivia => r
  | .plain => .yaml
  | .json => .json
  | .comma => .fresh
  | _ => .mid

def OrdinaryColonFollow (cs : List Char) : Prop :=
  ColonFollow cs ∧ cs.head? ≠ some '[' ∧ cs.head? ≠ some '{'

inductive Read (mode : Bool) : SurfPos → SurfPos → Action → Prop where
  | sep {n c s m} : SSeparate n c s m → Read mode s m .trivia
  | inlineSep {s m} : SSeparateInLine s m → Read mode s m .trivia
  | indent {n s m} : SIndent n s m → Read mode s m .trivia
  | comments {s m} : SSLComments s m → Read mode s m .trivia
  | lineComment {s m} : SLComment s m → Read mode s m .trivia
  | docPrefix {s m} : SLDocumentPrefix s m → Read mode s m .outside
  | directive {s m} : SLDirective s m → Read mode s m .outside
  | docStart {s m} : SCDirectivesEnd s m → Read mode s m .outside
  | docEnd {s m} : SCDocumentEnd s m → Read mode s m .outside
  | emptyNode {s m} : SENode s m → Read mode s m .trivia
  | plain {n c s m} : SNsPlain n c s m → mode = inside c → FlowGuard n c s m → Read mode s m .plain
  | quotedSingle {n c s m} : SCSingleQuoted n c s m → NotQuote m → OuterEnd mode m → Read mode s m .json
  | quotedDouble {n c s m} : SCDoubleQuoted n c s m → OuterEnd mode m → Read mode s m .json
  | literal {n s m} : SCLLiteral n s m → BlockScalarEnd (SCLLiteral n) n s m → Read mode s m .outside
  | folded {n s m} : SCLFolded n s m → BlockScalarEnd (SCLFolded n) n s m → Read mode s m .outside
  | tag {s m} : SCNsTagProperty s m → TagStop m → Read mode s m .prop
  | anchor {s m} : SCNsAnchorProperty s m → Read mode s m .prop
  | alias {s m} : SCNsAliasNode s m → OuterEnd mode m → Read mode s m .plain
  | dash {s m} : GLit '-' s m → Read mode s m .dash
  | question {s m} : GLit '?' s m → (mode = false ∨ blankHead m.chars = true) → Read mode s m .question
  | colon {s m} : GLit ':' s m → (mode = false ∨ OrdinaryColonFollow m.chars) → Read mode s m .colon
  | gluedColon {s m} : GLit ':' s m → Read mode s m .gluedColon
  | comma {s m} : GLit ',' s m → Read mode s m .comma

inductive Fragment : SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | neutral {s m stack before act} : Read (!stack.isEmpty) s m act →
      Need (!stack.isEmpty) before act → Fragment s m stack stack before (After before act)
  | seqOpen {s m stack before} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Fragment s m stack (true::stack) before .fresh
  | seqClose {s m stack before} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Fragment s m (true::stack) stack before .json
  | mapOpen {s m stack before} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Fragment s m stack (false::stack) before .fresh
  | mapClose {s m stack before} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Fragment s m (false::stack) stack before .json

inductive Tape : SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | nil {s stack r} : Tape s s stack stack r r
  | atom {s m a b r u} : Fragment s m a b r u → Tape s m a b r u
  | append {s m f a b c r u v} : Tape s m a b r u → Tape m f b c u v → Tape s f a c r v

abbrev Balanced (mode : Bool) (pre post : Demand) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty) = mode → ∀ before, Can mode pre before →
    ∃ after, Tape s m stack stack before after ∧ Can mode post after

lemma weaken {mode : Bool} {P Q R S : Demand} {s m : SurfPos}
    (h : Balanced mode P Q s m)
    (hp : ∀ r, Can mode R r → Can mode P r := by intro r hr; cases r <;> simp_all [Can])
    (hq : ∀ r, Can mode Q r → Can mode S r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced mode R S s m := by
  intro stack hm r hr
  obtain ⟨t,ht,hqt⟩ := h stack hm r (hp _ hr)
  exact ⟨t,ht,hq _ hqt⟩

lemma join {mode : Bool} {P Q R S : Demand} {s m f : SurfPos}
    (h : Balanced mode P Q s m) (h' : Balanced mode R S m f)
    (hs : ∀ r, Can mode Q r → Can mode R r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced mode P S s f := by
  intro stack hm r hr
  obtain ⟨u,hu,hqu⟩ := h stack hm r hr
  obtain ⟨v,hv,hsv⟩ := h' stack hm u (hs _ hqu)
  exact ⟨v,.append hu hv,hsv⟩

lemma oneSep {mode : Bool} {P : Demand} {s m : SurfPos} (h : Read mode s m .trivia) :
    Balanced mode P P s m := by
  intro stack hm r hr
  exact ⟨r,.atom (.neutral (stack:=stack) (before:=r) (act:=.trivia) (hm.symm ▸ h) trivial),hr⟩
lemma oneOutside {s m : SurfPos} (h : Read false s m .outside) :
    Balanced false .any .mid s m := by
  intro stack hm r _
  exact ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.outside) (hm.symm ▸ h) hm),rfl⟩
lemma oneProp {mode : Bool} {s m : SurfPos} (h : Read mode s m .prop) :
    Balanced mode .starter .mid s m := by
  intro stack hm r hr
  refine ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.prop) (hm.symm ▸ h) ?_),rfl⟩
  simpa [Need,hm] using hr
lemma oneQuestionBlock {s m : SurfPos} (h : Read false s m .question) :
    Balanced false .any .mid s m := by
  intro stack hm r hr
  exact ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h) (Or.inl hm)),rfl⟩
lemma oneDash {s m : SurfPos} (h : Read false s m .dash) :
    Balanced false .any .mid s m := by
  intro stack hm r _
  exact ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.dash) (hm.symm ▸ h) hm),rfl⟩


end L4YAML.Tests.Guards.GrammarRoleTape

namespace L4YAML.Tests.Guards.GrammarRoleTape
lemma seq {mode : Bool} {P Q R : Demand} {s m f : SurfPos}
    (h : Balanced mode P Q s m) (h' : Balanced mode Q R m f) : Balanced mode P R s f :=
  join h h' (fun _ hr => hr)
lemma bcast {P Q : Demand} {s m : SurfPos} (h : Balanced false P Q s m)
    (hp : ∀ r, Can false .any r → Can false P r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced false .any .any s m := weaken h hp (fun _ _ => trivial)
lemma empty {mode : Bool} {P : Demand} {s : SurfPos} : Balanced mode P P s s :=
  fun _ _ r hr => ⟨r,.nil,hr⟩
end L4YAML.Tests.Guards.GrammarRoleTape
