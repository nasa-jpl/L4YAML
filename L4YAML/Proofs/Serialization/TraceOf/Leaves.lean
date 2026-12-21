/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Surface.Document
public import L4YAML.Proofs.Serialization.EventsOf

public meta import L4YAML.Proofs.Serialization.EventsOf
public meta import L4YAML.Proofs.Serialization.SerializationWellFormed

/-!
# Event-annotated grammar — combinators and leaves (EVENTSOF-CONCEPT §10)

`TraceOf/Node.lean` (generated) is the copy of `Surface/Node.lean`'s mutual
block with one more index, the trace.  This file supplies what the copy refers
to: the annotated combinators (`TSeq`, `TOpt`, …, mirroring `GSeq`, `GOpt`, …),
`Lift` for the productions that carry no event, and the leaves where events
arise — tag and anchor properties, and aliases.  A leaf's events are a
*function of the span of that one lexeme* (`tagEvents`, `anchorEvents`,
`aliasEvents`), never of a wider text: the `s-separate` between two properties
may hold a comment, and a verbatim URI may hold anything, so the whole
`c-ns-properties` span is not scanned (review of the first cut).  Leaf traces
are unique by construction; uniqueness of the whole is the grammar's business.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

@[expose] public section

open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.EventsOf (handleOf isTagCharBool)
open L4YAML.Proofs.Serialization.SourceEvents (isAnchorCharBool)

abbrev TRel := SurfPos → SurfPos → List Event → Prop

/-- A production without events, as an annotated relation. -/
def Lift (P : SurfPos → SurfPos → Prop) : TRel := fun s s' ev => P s s' ∧ ev = []

inductive TSeq (P Q : TRel) : TRel where
  | mk (s₁ s₂ s₃ : SurfPos) (e₁ e₂ : List Event) :
      P s₁ s₂ e₁ → Q s₂ s₃ e₂ → TSeq P Q s₁ s₃ (e₁ ++ e₂)

inductive TSeq3 (P Q R : TRel) : TRel where
  | mk (s₁ s₂ s₃ s₄ : SurfPos) (e₁ e₂ e₃ : List Event) :
      P s₁ s₂ e₁ → Q s₂ s₃ e₂ → R s₃ s₄ e₃ → TSeq3 P Q R s₁ s₄ (e₁ ++ e₂ ++ e₃)

inductive TAlt (P Q : TRel) : TRel where
  | left (s s' : SurfPos) (e : List Event) : P s s' e → TAlt P Q s s' e
  | right (s s' : SurfPos) (e : List Event) : Q s s' e → TAlt P Q s s' e

inductive TStar (P : TRel) : TRel where
  | nil (s : SurfPos) : TStar P s s []
  | cons (s₁ s₂ s₃ : SurfPos) (e₁ e₂ : List Event) :
      P s₁ s₂ e₁ → TStar P s₂ s₃ e₂ → TStar P s₁ s₃ (e₁ ++ e₂)

inductive TPlus (P : TRel) : TRel where
  | mk (s₁ s₂ s₃ : SurfPos) (e₁ e₂ : List Event) :
      P s₁ s₂ e₁ → TStar P s₂ s₃ e₂ → TPlus P s₁ s₃ (e₁ ++ e₂)

inductive TOpt (P : TRel) : TRel where
  | none (s : SurfPos) : TOpt P s s []
  | some (s s' : SurfPos) (e : List Event) : P s s' e → TOpt P s s' e

/-- The characters a derivation from `s` to `s'` consumed. -/
def span (s s' : SurfPos) : List Char := s.chars.take (s.chars.length - s'.chars.length)

/-- The span ends in a whole line prefix (the `s'.col` characters before `s'`) that is white and
    holds a TAB. -/
def lineTabLed (s s' : SurfPos) : Bool :=
  let last := (span s s').drop ((span s s').length - s'.col)
  decide (s'.col ≤ (span s s').length) && last.all (fun c => c == ' ' || c == '\t') &&
    last.contains '\t'

/-- What may follow a tab-led line at the stream level: the end of input, a `#`, or one of the
    scanner's `streamTabNext` characters. -/
def tabNextOk : List Char → Bool
  | c :: _ => c == '#' || (c == '{' || c == '[' || c == '}' || c == ']' || c == '"' || c == '\'' ||
      c == '!' || c == '&' || c == '*')
  | [] => true

/-- **Declared deviation (§6.1 at the stream level).**  The scanner refuses a tab-led line before a
    plain or block scalar where no block is open; YAML 1.2.2 allows it.  The trace grammar's
    document-level nodes (`n = 0`) carry the scanner's reading. -/
def TopTabOk (n : Nat) (s s' : SurfPos) : Prop :=
  n = 0 → lineTabLed s s' = true → tabNextOk s'.chars = true

lemma TopTabOk.of_next {n : Nat} {s s' : SurfPos} (h : tabNextOk s'.chars = true) : TopTabOk n s s' :=
  fun _ _ => h

instance (n : Nat) (s s' : SurfPos) : Decidable (TopTabOk n s s') := by unfold TopTabOk; infer_instance

lemma TopTabOk.of_same {n : Nat} {s : SurfPos} : TopTabOk n s s := fun _ h => by
  simp [lineTabLed, span] at h

lemma TopTabOk.of_succ {n : Nat} {s s' : SurfPos} : TopTabOk (n + 1) s s' :=
  fun h => absurd h (Nat.succ_ne_zero n)

/-- **Declared deviation (§6.1 behind the block `?` and its `:`).**  The scanner refuses a tab
    directly behind the explicit-key indicator outside flow, and behind the explicit value
    indicator at the mapping's column; YAML 1.2.2 allows both as separation.  The trace grammar's
    explicit block entries carry the scanner's reading at the position behind each indicator. -/
def NoTabAt (s : SurfPos) : Prop := s.chars.head? ≠ some '\t'

instance (s : SurfPos) : Decidable (NoTabAt s) := by unfold NoTabAt; infer_instance

/-- The scanner's block-scalar loop stops at the end of input or at a line of spaces and then a
    character that is neither white nor a break. -/
def BlockScalarStopAt (s : SurfPos) : Prop :=
  (s.chars.dropWhile (· == ' ')).head?.all
    (fun c => c != '\t' && !L4YAML.CharPredicates.isLineBreakBool c) = true

instance (s : SurfPos) : Decidable (BlockScalarStopAt s) := by
  unfold BlockScalarStopAt
  infer_instance

/-- **Declared deviation (§6.1 behind a block scalar).**  The scanner refuses a tab-led line behind
    a block scalar's content and blank lines; YAML 1.2.2 reads it as a comment line.  The trace
    grammar's block scalars end at a stop `p` of the scanner's loop, then trailing comments. -/
def BlockScalarEnd (P : SurfPos → SurfPos → Prop) (s s' : SurfPos) : Prop :=
  ∃ p, P s p ∧ L4YAML.Surface.SSLComments p s' ∧ BlockScalarStopAt p

/-- [190]: a block key indicator is followed by separation or EOF.
    Retain the existing direct-tab refusal in the trace grammar. -/
def BlockQuestionAt (s : SurfPos) : Prop :=
  NoTabAt s ∧ s.chars.head?.all L4YAML.CharPredicates.isBlankBool = true

instance (s : SurfPos) : Decidable (BlockQuestionAt s) := by
  unfold BlockQuestionAt
  infer_instance

/-- [197]: a block explicit value uses the scanner's separation lookahead.
    Keep the existing direct-tab restriction at the mapping's column. -/
def BlockExplicitValueAt (s : SurfPos) : Prop :=
  NoTabAt s ∧ s.chars.head?.all L4YAML.CharPredicates.isBlankBool = true

instance (s : SurfPos) : Decidable (BlockExplicitValueAt s) := by
  unfold BlockExplicitValueAt
  infer_instance

/-- **Declared deviation (§6.1 behind the `:` of a later entry on an empty key).**  The scanner refuses
    a tab directly behind a block `:` standing at the open mapping's column; YAML 1.2.2 allows it as
    separation.  A mapping's entries behind its first carry the scanner's reading at their start. -/
def LaterColonOk (s : SurfPos) : Prop := s.chars.take 2 ≠ [':', '\t']

instance (s : SurfPos) : Decidable (LaterColonOk s) := by
  unfold LaterColonOk
  infer_instance

/-- `LaterColonOk` at the entry `n` spaces behind `s` (the start of `[187]`'s remaining entries). -/
def LaterColonAt (n : Nat) (s : SurfPos) : Prop := ∀ s₁, SIndent n s s₁ → LaterColonOk s₁

/-- Events of a tag lexeme: a verbatim `!<…>` names no handle (§6 Q4); a
shorthand or non-specific tag uses its handle. Applied to the exact span of one
`SCNsTagProperty`, never to a wider text. -/
def tagEvents (chars : List Char) : List Event :=
  if chars.take 2 = ['!', '<'] then [] else [.useTag (handleOf chars)]

/-- Events of an anchor lexeme `&name`. -/
def anchorEvents : List Char → List Event
  | '&' :: cs => [.defineAnchor (String.ofList (cs.takeWhile isAnchorCharBool))]
  | _ => []

/-- Events of a `c-ns-alias-node` span. -/
def aliasEvents : List Char → List Event
  | '*' :: cs => [.useAlias (String.ofList (cs.takeWhile isAnchorCharBool))]
  | _ => []

#guard tagEvents "!t".toList = [.useTag "!"]
#guard tagEvents "!!str".toList = [.useTag "!!"]
#guard tagEvents "!e!x".toList = [.useTag "!e!"]
#guard tagEvents "!<tag:a,b!h!>".toList = []
#guard anchorEvents "&a".toList = [.defineAnchor "a"]
#guard aliasEvents "*a".toList = [.useAlias "a"]

/-- Annotated `[97] c-ns-tag-property`: the surface relation, trace read off
its own span. -/
def TCNsTagProperty : TRel :=
  fun s s' ev => SCNsTagProperty s s' ∧ ev = tagEvents (span s s')

/-- Annotated `[101] c-ns-anchor-property`. -/
def TCNsAnchorProperty : TRel :=
  fun s s' ev => SCNsAnchorProperty s s' ∧ ev = anchorEvents (span s s')

/-- Annotated `[96] c-ns-properties`, constructor for constructor: each event
comes from the span of its own property premise, so the `s-separate` between
them (which may hold a comment) contributes nothing. -/
inductive TCNsProperties (n : Nat) (c : YamlContext) : TRel where
  | tagFirst (s s₁ s' : SurfPos) (e₁ e₂ : List Event) :
      TCNsTagProperty s s₁ e₁ →
      TOpt (TSeq (Lift (SSeparate n c)) TCNsAnchorProperty) s₁ s' e₂ →
      TCNsProperties n c s s' (e₁ ++ e₂)
  | anchorFirst (s s₁ s' : SurfPos) (e₁ e₂ : List Event) :
      TCNsAnchorProperty s s₁ e₁ →
      TOpt (TSeq (Lift (SSeparate n c)) TCNsTagProperty) s₁ s' e₂ →
      TCNsProperties n c s s' (e₁ ++ e₂)

/-- Annotated `[104] c-ns-alias-node`. -/
def TCNsAliasNode : TRel :=
  fun s s' ev => SCNsAliasNode s s' ∧ ev = aliasEvents (span s s')

end

end L4YAML.Proofs.Serialization.TraceOf
