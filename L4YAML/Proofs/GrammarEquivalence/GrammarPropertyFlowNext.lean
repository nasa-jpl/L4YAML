module
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalFlowNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFlowPhase
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutRoleNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarBorrowedWhite
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentEndCut

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarPropertyFlowPhase
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarFlowLayout (Path Edge)
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarPropertyFlowNext

lemma read_edge {n : Nat} {mode : Bool} {q r : SurfPos} {a : Action} {ev : List Event} {ph ph' : Phase} (h : Read n mode q r a ev ph ph') : Edge n q r := by
  cases h with
  | sep h => exact .sep h
  | plain h _ _ => exact .plain h
  | quotedSingle h _ _ => exact .sq h
  | quotedDouble h _ => exact .dq h
  | tag h _ _ _ => exact .tag h
  | anchor h _ _ => exact .anchor h
  | alias h _ _ => exact .alias h
  | question h _ => exact .lit h (by decide)
  | colon h _ => exact .lit h (by decide)
  | gluedColon h => exact .lit h (by decide)
  | comma h => exact .lit h (by decide)

lemma fragment_edge {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Fragment n q r a b u v ev ph ph') : Edge n q r := by
  cases h with
  | neutral h _ => exact read_edge h
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => exact .lit h (by decide)

lemma tape_path {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Tape n q r a b u v ev ph ph') : Path n q r := by
  induction h with
  | nil => exact .nil _
  | atom h => exact GrammarFlowLayout.atom (fragment_edge h)
  | append _ _ ih1 ih2 => exact GrammarFlowLayout.append ih1 ih2

/-- Significant source fragments retain their actual lexical action and
the one common indentation floor. Separators do not consume a native token. -/
inductive Significant (n : Nat) : SurfPos → SurfPos → List Bool → List Bool → Role → Role → List Event → Phase → Phase → Prop where
  | neutral {q r stack u a ev ph ph'} : Read n (!stack.isEmpty) q r a ev ph ph' → Need (!stack.isEmpty) u a →
      a≠.trivia → Significant n q r stack stack u (After u a) ev ph ph'
  | seqOpen {q r stack u ph} : GLit '[' q r → Can (!stack.isEmpty) .starter u →
      Significant n q r stack (true::stack) u .fresh [] ph .empty
  | seqClose {q r stack u ph} : GLit ']' q r → (stack=[] → L4YAML.Proofs.Acceptance.TrailingOk r.chars) →
      Significant n q r (true::stack) stack u .json [] ph .empty
  | mapOpen {q r stack u ph} : GLit '{' q r → Can (!stack.isEmpty) .starter u →
      Significant n q r stack (false::stack) u .fresh [] ph .empty
  | mapClose {q r stack u ph} : GLit '}' q r → (stack=[] → L4YAML.Proofs.Acceptance.TrailingOk r.chars) →
      Significant n q r (false::stack) stack u .json [] ph .empty

lemma significant_edge {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Significant n q r a b u v ev ph ph') : Edge n q r := by
  cases h with
  | neutral h _ _ => exact read_edge h
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => exact .lit h (by decide)

lemma fragment_next {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Fragment n q r a b u v ev ph ph') :
    (a=b ∧ u=v ∧ skipSep q=skipSep r ∧ ev=[] ∧ ph=ph') ∨ (skipSep q=q ∧ Significant n q r a b u v ev ph ph') := by
  cases h with
  | seqOpen h hn => exact .inr ⟨by cases h; rfl,.seqOpen h hn⟩
  | seqClose h hn => exact .inr ⟨by cases h; rfl,.seqClose h hn⟩
  | mapOpen h hn => exact .inr ⟨by cases h; rfl,.mapOpen h hn⟩
  | mapClose h hn => exact .inr ⟨by cases h; rfl,.mapClose h hn⟩
  | neutral h hn =>
    cases h with
    | sep h => exact .inl ⟨rfl,rfl,sep_skip h,rfl,rfl⟩
    | plain h hm hg =>
      exact .inr ⟨skipSep_stop (contentHead_sepStop (plain_contentHead h)),.neutral (.plain h hm hg) hn (by intro he; cases he)⟩
    | quotedSingle h hq ht => exact .inr ⟨skipSep_stop (contentHead_sepStop (sq_contentHead h)),.neutral (.quotedSingle h hq ht) hn (by intro he; cases he)⟩
    | quotedDouble h ht => exact .inr ⟨skipSep_stop (contentHead_sepStop (dq_contentHead h)),.neutral (.quotedDouble h ht) hn (by intro he; cases he)⟩
    | tag h ht hend hph => exact .inr ⟨by obtain ⟨_,_,rfl⟩ := tag_head h; rfl,.neutral (.tag h ht hend hph) hn (by intro he; cases he)⟩
    | anchor h hend hph => exact .inr ⟨by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl,.neutral (.anchor h hend hph) hn (by intro he; cases he)⟩
    | alias h ht hend => exact .inr ⟨by obtain ⟨_,_,rfl⟩ := alias_head h; rfl,.neutral (.alias h ht hend) hn (by intro he; cases he)⟩
    | question h ht => exact .inr ⟨by cases h; rfl,.neutral (.question h ht) hn (by intro he; cases he)⟩
    | colon h ht => exact .inr ⟨by cases h; rfl,.neutral (.colon h ht) hn (by intro he; cases he)⟩
    | gluedColon h => exact .inr ⟨by cases h; rfl,.neutral (.gluedColon h) hn (by intro he; cases he)⟩
    | comma h => exact .inr ⟨by cases h; rfl,.neutral (.comma h) hn (by intro he; cases he)⟩

lemma next {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Tape n q r a b u v ev ph ph') (hf : n≤q.col) :
    (a=b ∧ u=v ∧ skipSep q=skipSep r ∧ ev=[] ∧ ph=ph') ∨
    ∃ m k x now later phase, n≤(skipSep q).col ∧ ev=now++later ∧ Significant n (skipSep q) m a k u x now ph phase ∧ Tape n m r k b x v later phase ph' := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  | atom h =>
    rcases fragment_next h with he|⟨he,hs⟩
    · exact .inl he
    · exact .inr ⟨_,_,_,_,[],_,he.symm ▸ hf,by simp,he.symm ▸ hs,.nil⟩
  | append h1 h2 ih1 ih2 =>
    rcases ih1 hf with ⟨rfl,rfl,he,rfl,rfl⟩|⟨m,k,x,now,later,phase,hcol,hev,hfrag,ht⟩
    · rcases ih2 (GrammarFlowLayout.path_end (tape_path h1) hf) with ⟨rfl,rfl,he',rfl,rfl⟩|⟨m,k,x,now,later,phase,hcol,hev,hfrag,ht⟩
      · exact .inl ⟨rfl,rfl,he.trans he',rfl,rfl⟩
      · rw [he]; exact .inr ⟨m,k,x,now,later,phase,hcol,by simpa using hev,hfrag,ht⟩
    · exact .inr ⟨m,k,x,now,_,phase,hcol,by rw [hev,List.append_assoc],hfrag,.append ht h2⟩

lemma read_erase {n : Nat} {mode : Bool} {q r : SurfPos} {a : Action} {ev : List Event} {ph ph' : Phase}
    (h : Read n mode q r a ev ph ph') : GrammarJournalFlow.Read n mode q r a ev := by
  cases h with
  | sep h => exact .sep h
  | plain h hm hf => exact .plain h hm hf
  | quotedSingle h hn ht => exact .quotedSingle h hn ht
  | quotedDouble h ht => exact .quotedDouble h ht
  | tag h ht _ _ => exact .tag h ht
  | anchor h _ _ => exact .anchor h
  | alias h ht hend => exact .alias h ht
  | question h ht => exact .question h ht
  | colon h ht => exact .colon h ht
  | gluedColon h => exact .gluedColon h
  | comma h => exact .comma h

lemma fragment_erase {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Fragment n q r a b u v ev ph ph') : GrammarJournalFlow.Fragment n q r a b u v ev := by
  cases h with
  | neutral h hn => exact .neutral (read_erase h) hn
  | seqOpen h hn => exact .seqOpen h hn
  | seqClose h hn => exact .seqClose h hn
  | mapOpen h hn => exact .mapOpen h hn
  | mapClose h hn => exact .mapClose h hn

lemma significant_erase {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Significant n q r a b u v ev ph ph') : GrammarJournalFlowNext.Significant n q r a b u v ev := by
  cases h with
  | neutral h hn hs => exact .neutral (read_erase h) hn hs
  | seqOpen h hn => exact .seqOpen h hn
  | seqClose h hn => exact .seqClose h hn
  | mapOpen h hn => exact .mapOpen h hn
  | mapClose h hn => exact .mapClose h hn

lemma tape_erase {n : Nat} {q r : SurfPos} {a b : List Bool} {u v : Role} {ev : List Event} {ph ph' : Phase}
    (h : Tape n q r a b u v ev ph ph') : GrammarJournalFlow.Tape n q r a b u v ev := by
  induction h with
  | nil => exact .nil
  | atom h => exact .atom (fragment_erase h)
  | append _ _ ih1 ih2 => exact .append ih1 ih2

end L4YAML.Tests.Guards.GrammarPropertyFlowNext
