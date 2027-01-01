module
public import L4YAML.Proofs.GrammarEquivalence.OwedSeedClosure
public import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
public import L4YAML.Proofs.Foundation.SurfaceSpanSupply

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
namespace L4YAML.Tests.Guards.GrammarAtomicPlan

lemma blank_native {cs : List Char} (h : blankHead cs=true) :
    cs.head?.all isBlankBool=true := by
  cases cs with
  | nil => rfl
  | cons x xs =>
    simp [blankHead, isBlankBool, isWhiteSpaceBool, isSpaceBool, isTabBool,
      isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at h ⊢
    rcases h with ((h|h)|h)|h <;> simp [h]

/-- A physical marker needs the following source byte, not just the three
characters of the grammar literal. The explicit body or suffix provides it. -/
lemma comments_blank {q r : SurfPos} (h : SSLComments q r) (hc : q.col≠0) :
    q.chars.head?.all isBlankBool=true := by
  have hb := sepHead_blank (comments_sepHead' h (by omega)) (by omega)
  exact blank_native hb

lemma explicit_blank {q r : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev)
    (hc : q.col≠0) : q.chars.head?.all isBlankBool=true := by
  have hb := sepHead_blank (body_sepHead h (by omega)) (by omega)
  exact blank_native hb

/-- The only non-body productive parts are single markers or directives;
all whitespace/comment material is transparent to the actual logical cut. -/
inductive Atom : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Atom q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → Atom q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → Atom q r
  | directive {q r} : SLDirective q r → Atom q r
  | body {q r ev} : TLBareDocument q r ev → Atom q r











end L4YAML.Tests.Guards.GrammarAtomicPlan
