module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutRole
public import L4YAML.Proofs.GrammarEquivalence.GrammarBorrowedWhite
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentEndCut

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarFlowLayout (Path Edge)
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarLayoutRoleNext

lemma read_edge {n : Nat} {mode : Bool} {q r : SurfPos} {a : Action} (h : Read n mode q r a) : Edge n q r := by
  cases h with
  | sep h => exact .sep h
  | plain h _ _ => exact .plain h
  | quotedSingle h _ _ => exact .sq h
  | quotedDouble h _ => exact .dq h
  | tag h _ => exact .tag h
  | anchor h => exact .anchor h
  | alias h _ => exact .alias h
  | question h _ => exact .lit h (by decide)
  | colon h _ => exact .lit h (by decide)
  | gluedColon h => exact .lit h (by decide)
  | comma h => exact .lit h (by decide)

lemma fragment_edge {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : Fragment n q r a b u v) : Edge n q r := by
  cases h with
  | neutral h _ => exact read_edge h
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => exact .lit h (by decide)

lemma tape_path {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : Tape n q r a b u v) : Path n q r := by
  induction h with
  | nil => exact .nil _
  | atom h => exact GrammarFlowLayout.atom (fragment_edge h)
  | append _ _ ih1 ih2 => exact GrammarFlowLayout.append ih1 ih2

/-- Significant source fragments retain their actual lexical action and
the one common indentation floor. Separators do not consume a native token. -/
inductive Significant (n : Nat) : SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | neutral {q r stack u a} : Read n (!stack.isEmpty) q r a → Need (!stack.isEmpty) u a →
      a≠.trivia → Significant n q r stack stack u (After u a)
  | seqOpen {q r stack u} : GLit '[' q r → Can (!stack.isEmpty) .starter u →
      Significant n q r stack (true::stack) u .fresh
  | seqClose {q r stack u} : GLit ']' q r → (stack=[] → L4YAML.Proofs.Acceptance.TrailingOk r.chars) →
      Significant n q r (true::stack) stack u .json
  | mapOpen {q r stack u} : GLit '{' q r → Can (!stack.isEmpty) .starter u →
      Significant n q r stack (false::stack) u .fresh
  | mapClose {q r stack u} : GLit '}' q r → (stack=[] → L4YAML.Proofs.Acceptance.TrailingOk r.chars) →
      Significant n q r (false::stack) stack u .json

lemma significant_edge {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : Significant n q r a b u v) : Edge n q r := by
  cases h with
  | neutral h _ _ => exact read_edge h
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => exact .lit h (by decide)

lemma fragment_next {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : Fragment n q r a b u v) :
    (a=b ∧ u=v ∧ skipSep q=skipSep r) ∨ (skipSep q=q ∧ Significant n q r a b u v) := by
  cases h with
  | seqOpen h hn => exact .inr ⟨by cases h; rfl,.seqOpen h hn⟩
  | seqClose h hn => exact .inr ⟨by cases h; rfl,.seqClose h hn⟩
  | mapOpen h hn => exact .inr ⟨by cases h; rfl,.mapOpen h hn⟩
  | mapClose h hn => exact .inr ⟨by cases h; rfl,.mapClose h hn⟩
  | neutral h hn =>
    cases h with
    | sep h => exact .inl ⟨rfl,rfl,sep_skip h⟩
    | plain h hm hg =>
      exact .inr ⟨skipSep_stop (contentHead_sepStop (plain_contentHead h)),.neutral (.plain h hm hg) hn (by intro he; cases he)⟩
    | quotedSingle h hq ht => exact .inr ⟨skipSep_stop (contentHead_sepStop (sq_contentHead h)),.neutral (.quotedSingle h hq ht) hn (by intro he; cases he)⟩
    | quotedDouble h ht => exact .inr ⟨skipSep_stop (contentHead_sepStop (dq_contentHead h)),.neutral (.quotedDouble h ht) hn (by intro he; cases he)⟩
    | tag h ht => exact .inr ⟨by obtain ⟨_,_,rfl⟩ := tag_head h; rfl,.neutral (.tag h ht) hn (by intro he; cases he)⟩
    | anchor h => exact .inr ⟨by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl,.neutral (.anchor h) hn (by intro he; cases he)⟩
    | alias h ht => exact .inr ⟨by obtain ⟨_,_,rfl⟩ := alias_head h; rfl,.neutral (.alias h ht) hn (by intro he; cases he)⟩
    | question h ht => exact .inr ⟨by cases h; rfl,.neutral (.question h ht) hn (by intro he; cases he)⟩
    | colon h ht => exact .inr ⟨by cases h; rfl,.neutral (.colon h ht) hn (by intro he; cases he)⟩
    | gluedColon h => exact .inr ⟨by cases h; rfl,.neutral (.gluedColon h) hn (by intro he; cases he)⟩
    | comma h => exact .inr ⟨by cases h; rfl,.neutral (.comma h) hn (by intro he; cases he)⟩

lemma next {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : Tape n q r a b u v) (hf : n≤q.col) :
    (a=b ∧ u=v ∧ skipSep q=skipSep r) ∨
    ∃ m k x, n≤(skipSep q).col ∧ Significant n (skipSep q) m a k u x ∧ Tape n m r k b x v := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | atom h =>
    rcases fragment_next h with he|⟨he,hs⟩
    · exact .inl he
    · exact .inr ⟨_,_,_,he.symm ▸ hf,he.symm ▸ hs,.nil⟩
  | append h1 h2 ih1 ih2 =>
    rcases ih1 hf with ⟨rfl,rfl,he⟩|⟨m,k,x,hcol,hfrag,ht⟩
    · rcases ih2 (GrammarFlowLayout.path_end (tape_path h1) hf) with ⟨rfl,rfl,he'⟩|⟨m,k,x,hcol,hfrag,ht⟩
      · exact .inl ⟨rfl,rfl,he.trans he'⟩
      · rw [he]; exact .inr ⟨m,k,x,hcol,hfrag,ht⟩
    · exact .inr ⟨m,k,x,hcol,hfrag,.append ht h2⟩

lemma read_erase {n : Nat} {mode : Bool} {q r : SurfPos} {a : Action} (h : Read n mode q r a) :
    L4YAML.Tests.Guards.GrammarRoleTape.Read mode q r a := by
  cases h with
  | sep h => exact .sep h
  | plain h hm hf => exact .plain h hm hf
  | quotedSingle h hn ht => exact .quotedSingle h hn ht
  | quotedDouble h ht => exact .quotedDouble h ht
  | tag h ht => exact .tag h ht
  | anchor h => exact .anchor h
  | alias h ht => exact .alias h ht
  | question h ht => exact .question h ht
  | colon h ht => exact .colon h ht
  | gluedColon h => exact .gluedColon h
  | comma h => exact .comma h

lemma significant_progress {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role}
    (h : Significant n q r a b u v) (ha : a≠[]) : r.chars.length<q.chars.length := by
  have hm : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hs =>
    rw [hm] at h hn
    exact L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (read_erase h) hn hs
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp

/-- The outer flow span still contains one real significant source byte
until the original closer. -/
lemma tape_nonempty_end {n : Nat} {q r : SurfPos} {a : List Bool} {u v : Role}
    (h : Tape n q r a [] u v) (ha : a≠[]) (hf : n≤q.col) : skipSep q≠skipSep r := by
  rcases next h hf with ⟨he,_,_⟩|⟨m,k,x,_,hfrag,ht⟩
  · exact (ha he).elim
  · have hlt := significant_progress hfrag ha
    have htail := (GrammarFlowLayout.path_suffix (tape_path ht)).length_le
    have hs := (skip_suffix false r.chars r.col).length_le
    change (skipSep r).chars.length≤r.chars.length at hs
    intro he
    rw [←he] at hs
    omega

end L4YAML.Tests.Guards.GrammarLayoutRoleNext
