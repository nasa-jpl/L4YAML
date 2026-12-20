/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.Node
public import L4YAML.Proofs.Production.Acceptance.BlockScalar

/-!
# Event-annotated documents and stream (EVENTSOF-CONCEPT §10)

Hand-written twins of `Surface/Document.lean`'s productions.  Two orderings
are fixed here rather than read off the text: a document's `beginDocument`
precedes the `declareTag`s of the `%TAG` directives that textually precede its
`---` (`RuntimeScopes.documentEvents`), and `...` is `endDocument`.
`SLYamlStream.scannerDrop` has no twin: the annotated stream is the intended
grammar, so `scan ok → TLYamlStream …` (S3) is available only once Row 12
retires the drop.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

@[expose] public section

open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.EventsOf (declaredHandle)

/-- Annotated `[82] l-directive`: a `%TAG` declares its handle. -/
def TLDirective : TRel :=
  fun s s' ev => SLDirective s s' ∧ ev = (declaredHandle (span s s')).toList.map .declareTag

/-- A `%YAML` directive starts here: `%YAML` and no further `ns-char` of the name (`[86]`; any other
name is `[83]` or `%TAG`). -/
def YamlHead (s : SurfPos) : Prop :=
  ∃ rest, s.chars = '%' :: 'Y' :: 'A' :: 'M' :: 'L' :: rest ∧ ∀ c ∈ rest.head?, ¬ isNsChar c

/-- `[82] l-directive` whose body is `[86] ns-yaml-directive`. -/
def TLYamlDirective : TRel := fun s s' ev => TLDirective s s' ev ∧ YamlHead s

/-- `[82] l-directive` whose body is not `[86]`. -/
def TLOtherDirective : TRel := fun s s' ev => TLDirective s s' ev ∧ ¬ YamlHead s

/-- `[82]+` with at most one `%YAML` (YAML 1.2.2 §6.8.1: "It is an error to specify more than one
YAML directive for the same document"): a run with none, or one between two runs with none. -/
inductive TLDirectiveRun : TRel where
  | plain (s s' : SurfPos) (ev : List Event) :
      TPlus TLOtherDirective s s' ev → TLDirectiveRun s s' ev
  | yaml (s a b s' : SurfPos) (e₁ e₂ e₃ : List Event) :
      TStar TLOtherDirective s a e₁ → TLYamlDirective a b e₂ → TStar TLOtherDirective b s' e₃ →
      TLDirectiveRun s s' (e₁ ++ e₂ ++ e₃)

/-- Annotated `[207] l-bare-document`. -/
inductive TLBareDocument : TRel where
  | mk (s s' : SurfPos) (ev : List Event) :
      TBlockNode 0 .blockIn s s' ev →
      SForbiddenFree s s' →
      TLBareDocument s s' ev

/-- The part of `[208] l-explicit-document` after `---`. -/
def TLExplicitBody : TRel :=
  TAlt TLBareDocument (TSeq (Lift SENode) (Lift SSLComments))

/-- Annotated `[208] l-explicit-document`: `---` opens the document. -/
inductive TLExplicitDocument : TRel where
  | withContent (s s₁ s' : SurfPos) (ev : List Event) :
      SCDirectivesEnd s s₁ →
      TLExplicitBody s₁ s' ev →
      TLExplicitDocument s s' (.beginDocument :: ev)

/-- Annotated `[209] l-directive-document`: the directives' declarations are
emitted after the `beginDocument` of the document they belong to; the run holds at most one `%YAML`
(item 675; the surface twin `SLDirectiveDocument` keeps `GPlus SLDirective`). -/
inductive TLDirectiveDocument : TRel where
  | mk (s s₁ s₂ s' : SurfPos) (evDirs ev : List Event) :
      TLDirectiveRun s s₁ evDirs →
      SCDirectivesEnd s₁ s₂ →
      TLExplicitBody s₂ s' ev →
      TLDirectiveDocument s s' (.beginDocument :: evDirs ++ ev)

/-- Annotated `[210] l-any-document`. -/
inductive TLAnyDocument : TRel where
  | directive (s s' : SurfPos) (ev : List Event) : TLDirectiveDocument s s' ev → TLAnyDocument s s' ev
  | explicit (s s' : SurfPos) (ev : List Event) : TLExplicitDocument s s' ev → TLAnyDocument s s' ev
  | bare (s s' : SurfPos) (ev : List Event) : TLBareDocument s s' ev → TLAnyDocument s s' ev

/-- Annotated `[205] l-document-suffix`: `...` ends the document. -/
inductive TLDocumentSuffix : TRel where
  | mk (s s₁ s' : SurfPos) :
      SCDocumentEnd s s₁ → SSLComments s₁ s' →
      TLDocumentSuffix s s' [.endDocument]

/-- Annotated `[211] l-yaml-stream` — the three grammar constructors of
`SLYamlStream`, without `scannerDrop`.  `implicitContinue` (a document that follows one with no
`...` between) takes an explicit document only, as `[211]` states; `SLYamlStream`'s twin still
takes any document.  A byte order mark is read at the stream's start only: `single` takes one
`[202]`, the other two `l-comment*`.  This departs from YAML 1.2.2 `[202]`, `[211]` and §5.2 (a
mark may start any document): a declared deviation, the scanner refusing a mark anywhere else. -/
inductive TLYamlStream : TRel where
  | single (s s₁ s₂ s' : SurfPos) (e₁ e₂ : List Event) :
      SLDocumentPrefix s s₁ →
      TOpt TLAnyDocument s₁ s₂ e₁ →
      TStar TLDocumentSuffix s₂ s' e₂ →
      TLYamlStream s s' (e₁ ++ e₂)
  | suffixContinue (s s₁ s₂ s₃ s₄ s' : SurfPos) (e₀ e₁ e₂ e₃ : List Event) :
      TLYamlStream s s₁ e₀ →
      TPlus TLDocumentSuffix s₁ s₂ e₁ →
      GStar SLComment s₂ s₃ →
      TOpt TLAnyDocument s₃ s₄ e₂ →
      TStar TLDocumentSuffix s₄ s' e₃ →
      TLYamlStream s s' (e₀ ++ e₁ ++ e₂ ++ e₃)
  | implicitContinue (s s₁ s₂ s₃ s' : SurfPos) (e₀ e₁ e₂ : List Event) :
      TLYamlStream s s₁ e₀ →
      GStar SLComment s₁ s₂ →
      TOpt TLExplicitDocument s₂ s₃ e₁ →
      TStar TLDocumentSuffix s₃ s' e₂ →
      TLYamlStream s s' (e₀ ++ e₁ ++ e₂)

open L4YAML.Scanner L4YAML.Grammar L4YAML.Proofs.Acceptance in
/-- After any number of complete lines of a root literal or folded block with
explicit indicator d, a tab following k spaces is content only if d ≤ k + 1.
The root's parent column is -1. Neither the scanner nor its verdict occurs here. -/
def RootBlockIndent (input : String) : Prop :=
  ∀ {a b body line tab : SurfPos} {chomp : ChompStyle} {d k : Nat},
    (GLit '|' ⟨input.toList, 0⟩ a ∨ GLit '>' ⟨input.toList, 0⟩ a) →
    HeaderIndicatorsOk chomp (some d) a b → HeaderTailOk b body →
    GStar (BlockLineOk (d - 1)) body line →
    SIndent k line tab → tab.chars.head? = some '\t' → d ≤ k + 1

/-- A different leading character leaves the stream rule unchanged. -/
lemma RootBlockIndent.other {input : String}
    (h : input.toList.head? ≠ some '|' ∧ input.toList.head? ≠ some '>') :
    RootBlockIndent input := by
  intro a b body line tab chomp d k mark
  generalize input.toList = xs at h mark
  rcases mark with m | m
  · cases m; exact (h.1 rfl).elim
  · cases m; exact (h.2 rfl).elim

/-- The serialization trace of a whole input, by the annotated grammar. -/
def TraceOf (input : String) (ev : List Event) : Prop :=
  RootBlockIndent input ∧ ∃ col, TLYamlStream ⟨input.toList, 0⟩ ⟨[], col⟩ ev

/-- The capstone's second conjunct, grammar-side (replaces
`SerializationWellFormedInput` on the proof path; see §10). -/
def TraceWellFormed (input : String) : Prop :=
  ∀ ev, TraceOf input ev → SerializationWellFormed ev

/-- Rule 2, smallest instance: the empty stream has the empty trace. -/
lemma traceOf_empty : TraceOf "" [] :=
  ⟨RootBlockIndent.other (by decide), 0, .single _ _ _ _ [] [] (.comments _ _ (.nil _)) (.none _) (.nil _)⟩

end

end L4YAML.Proofs.Serialization.TraceOf
