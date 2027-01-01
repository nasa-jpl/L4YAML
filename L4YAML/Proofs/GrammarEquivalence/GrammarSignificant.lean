module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept

@[expose] public section
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need Read Action After)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment PhaseAction)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
namespace L4YAML.Tests.Guards.GrammarSignificant

/-- Significant outside fragments are introduced only at their own physical
indicator (or BOM), never at a transparent empty document prefix. -/
def OutsideHead (s : SurfPos) : Prop :=
  ∃ c, s.chars.head?=some c ∧ (c='%' ∨ c='-' ∨ c='.' ∨ c='|' ∨ c='>' ∨ c='\uFEFF')

/-- A selected fragment is not a transparent separator. The constructor
retains exactly the grammar's classification, so a native dispatcher can
be proved from the selected production rather than guessed from a byte. -/
inductive Significant : SurfPos → SurfPos → List Bool → List Bool → Role → Role → List Bool → List Bool → Prop where
  | neutral {s m stack before act p q ps} :
      Read (!stack.isEmpty) s m act → Need (!stack.isEmpty) before act →
      PhaseAction (!stack.isEmpty) act p q → act ≠ .trivia → (act=.outside → OutsideHead s) →
      Significant s m stack stack before (After before act) (p::ps) (q::ps)
  | seqOpen {s m stack before ps} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Significant s m stack (true::stack) before .fresh ps (false::ps)
  | seqClose {s m stack before p ps} : GLit ']' s m → (stack=[] → L4YAML.Proofs.Acceptance.TrailingOk m.chars) →
      Significant s m (true::stack) stack before .json (p::ps) ps
  | mapOpen {s m stack before ps} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Significant s m stack (false::stack) before .fresh ps (false::ps)
  | mapClose {s m stack before p ps} : GLit '}' s m → (stack=[] → L4YAML.Proofs.Acceptance.TrailingOk m.chars) →
      Significant s m (false::stack) stack before .json (p::ps) ps

lemma Significant.fragment {s m : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Significant s m a b u v ps qs) : Fragment s m a b u v ps qs := by
  cases h with
  | neutral h hn hp _ _ => exact .neutral h hn hp
  | seqOpen h hn => exact .seqOpen h hn
  | seqClose h ht => exact .seqClose h ht
  | mapOpen h hn => exact .mapOpen h hn
  | mapClose h ht => exact .mapClose h ht

lemma fragment_next {s m : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps qs) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep m) ∨
    (skipSep s=s ∧ s.chars ≠ [] ∧ Significant s m a b u v ps qs) := by
  cases h with
  | seqOpen h hn => refine .inr ⟨?_,?_,.seqOpen h hn⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
  | seqClose h ht => refine .inr ⟨?_,?_,.seqClose h ht⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
  | mapOpen h hn => refine .inr ⟨?_,?_,.mapOpen h hn⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
  | mapClose h ht => refine .inr ⟨?_,?_,.mapClose h ht⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
  | neutral h hn hp =>
    cases h with
    | sep h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sep_skip h⟩
    | inlineSep h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sepInLine_skip h⟩
    | indent h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sindent_skip h⟩
    | comments h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sslComments_skip h⟩
    | lineComment h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,slComment_skip h⟩
    | emptyNode h => cases h; cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,rfl⟩
    | docPrefix h =>
      cases h with
      | comments _ _ hg =>
        have hnil : a=[] := by cases a <;> simp_all [Need]
        cases hp; exact .inl ⟨rfl,rfl,.inl hnil,gstar_slComment_skip hg⟩
      | bom _ _ _ hg => exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.docPrefix (.bom _ _ _ hg)) hn hp (by intro he; cases he) (by intro _; exact ⟨_,rfl,by simp⟩)⟩
    | plain h hm hg =>
      have he := L4YAML.Tests.Guards.GrammarTapeNext.content_starts (plain_contentHead h)
      exact .inr ⟨he.1,he.2,.neutral (.plain h hm hg) hn hp (by intro he; cases he) (by intro he; cases he)⟩
    | quotedSingle h hq ht =>
      have he := L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead h)
      exact .inr ⟨he.1,he.2,.neutral (.quotedSingle h hq ht) hn hp (by intro he; cases he) (by intro he; cases he)⟩
    | quotedDouble h ht =>
      have he := L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead h)
      exact .inr ⟨he.1,he.2,.neutral (.quotedDouble h ht) hn hp (by intro he; cases he) (by intro he; cases he)⟩
    | directive h => refine .inr ⟨?_,?_,.neutral (.directive h) hn hp (by intro he; cases he) ?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | docStart h => refine .inr ⟨?_,?_,.neutral (.docStart h) hn hp (by intro he; cases he) ?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | docEnd h => refine .inr ⟨?_,?_,.neutral (.docEnd h) hn hp (by intro he; cases he) ?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | literal h ht => refine .inr ⟨?_,?_,.neutral (.literal h ht) hn hp (by intro he; cases he) ?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | folded h ht => refine .inr ⟨?_,?_,.neutral (.folded h ht) hn hp (by intro he; cases he) ?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | tag h ht =>
      obtain ⟨_,_,rfl⟩ := tag_head h
      exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.tag h ht) hn hp (by intro he; cases he) (by intro he; cases he)⟩
    | anchor h =>
      obtain ⟨_,_,rfl⟩ := anchor_head h
      exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.anchor h) hn hp (by intro he; cases he) (by intro he; cases he)⟩
    | alias h ht =>
      obtain ⟨_,_,rfl⟩ := alias_head h
      exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.alias h ht) hn hp (by intro he; cases he) (by intro he; cases he)⟩
    | dash h => refine .inr ⟨?_,?_,.neutral (.dash h) hn hp (by intro he; cases he) (by intro he; cases he)⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | question h ht => refine .inr ⟨?_,?_,.neutral (.question h ht) hn hp (by intro he; cases he) (by intro he; cases he)⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | colon h ht => refine .inr ⟨?_,?_,.neutral (.colon h ht) hn hp (by intro he; cases he) (by intro he; cases he)⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | gluedColon h => refine .inr ⟨?_,?_,.neutral (.gluedColon h) hn hp (by intro he; cases he) (by intro he; cases he)⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])
    | comma h => refine .inr ⟨?_,?_,.neutral (.comma h) hn hp (by intro he; cases he) (by intro he; cases he)⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead])



end L4YAML.Tests.Guards.GrammarSignificant
