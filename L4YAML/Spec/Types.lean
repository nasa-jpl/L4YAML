/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Init

@[expose] public section Blanket

/-!
# YAML Value Types

Core AST types for representing YAML documents.

These types are intentionally identical to `LeanYaml.YamlValue` from lean4-yaml,
enabling the Schema/FromToYaml/Deriving/Emitter layers to be shared between
the original (unverified) and verified parser implementations.
-/

namespace L4YAML

/-! ## Scalar Styles -/

/--
The five scalar styles defined in YAML 1.2.2
§7 (https://yaml.org/spec/1.2.2/#chapter-7-flow-style-productions) and
§8 (https://yaml.org/spec/1.2.2/#chapter-8-block-style-productions).

- **Plain**: Unquoted scalars determined by context
- **Single-quoted**: Literal strings with `''` escape only
- **Double-quoted**: Strings with full escape sequence support
- **Literal**: Block scalar preserving line breaks (`|`)
- **Folded**: Block scalar folding line breaks to spaces (`>`)
-/
inductive ScalarStyle where
  | plain
  | singleQuoted
  | doubleQuoted
  | literal
  | folded
  deriving Repr, BEq, Hashable, Inhabited, DecidableEq

/-! ## Chomp Style -/

/--
Chomping behavior for block scalars.

**YAML 1.2.2**: [164] c-chomping-indicator(t)
(§8.1.1.2, https://yaml.org/spec/1.2.2/#8112-block-chomping-indicator)

- **Strip** (`-`): remove all trailing newlines
- **Clip** (default): keep the last content line’s break, if present (none for an empty scalar)
- **Keep** (`+`): keep all trailing newlines

Canonical definition — imported by both `Grammar.lean` and `Parser/Scalar.lean`.
-/
inductive ChompStyle where
  | strip
  | clip
  | keep
  deriving Repr, BEq, Hashable, Inhabited, DecidableEq

/--
Block scalar header metadata, preserved for round-trip serialization.

Stores the chomping indicator and optional explicit indentation level
from the block scalar header (`|2-`, `>+`, etc.).
Only meaningful when `ScalarStyle` is `.literal` or `.folded`.
-/
structure BlockScalarMeta where
  /-- Chomping behavior: strip, clip (default), or keep -/
  chomp : ChompStyle := .clip
  /-- Explicit indentation indicator (`1`–`9`), or `none` for auto-detect -/
  explicitIndent : Option Nat := none
  deriving Repr, BEq, Inhabited, DecidableEq

/-! ## Comments -/

/--
Relative position of a comment with respect to its associated node.

Used for round-trip preservation — the serializer emits comments
at the same relative position where they were parsed.
-/
inductive CommentPosition where
  /-- Comment on a line before the node -/
  | before
  /-- Comment at the end of the same line as the node -/
  | inline
  /-- Comment on a line after the node -/
  | after
  deriving Repr, BEq, Inhabited, DecidableEq

/--
A YAML comment captured during parsing.

YAML 1.2.2 §6.6 / §3.2.3.3: comments are presentation details with
no effect on the serialization tree. We preserve them for round-trip
fidelity: `parse → serialize` can reconstruct comments at their
original positions.
-/
structure Comment where
  /-- The comment text (excluding the leading `#` and any whitespace) -/
  text : String
  /-- Where the comment appeared relative to the associated node -/
  position : CommentPosition
  deriving Repr, BEq, Inhabited, DecidableEq

/-! ## Stream Position

Position in a YAML stream, used by the tokenized parser pipeline.
Relocated from `Stream.lean` during P10.6 (old parser deletion) so that
position tracking survives without the lean4-parser dependency.
-/

/--
Position in a YAML stream.

Tracks byte offset (for efficient save/restore), line number, and column number.
Line and column are 0-based to match YAML spec conventions.
-/
structure YamlPos where
  /-- Byte offset into the source string -/
  offset : Nat
  /-- Current line number (0-based) -/
  line : Nat
  /-- Current column number (0-based) -/
  col : Nat
  deriving Repr, BEq, Inhabited, Hashable, DecidableEq

instance : Ord YamlPos where
  compare a b := compare a.offset b.offset

instance : LT YamlPos where
  lt a b := a.offset < b.offset

instance : LE YamlPos where
  le a b := a.offset ≤ b.offset

/-! ## YAML Context (§3.2.3, §7, §8)

The six grammatical contexts defined in YAML 1.2.2 that control parsing
behavior for indicator interpretation, allowed content, and indentation rules.
Productions reference these as the `c` parameter in `n-s-properties(n,c)`,
`ns-flow-node(n,c)`, `s-l+block-node(n,c)`, etc.
-/

/-- The six YAML 1.2.2 grammatical contexts.

    - **block-out**: Content within a block sequence entry (§8.2.1 [183]).
    - **block-in**: Content within a block mapping value (§8.2.2 [195]).
    - **block-key**: Content used as a block mapping key (§8.2.2 [194]).
    - **flow-out**: Flow content outside a flow collection (§7.4 [134]).
    - **flow-in**: Flow content inside a flow collection (§7.4 [135]).
    - **flow-key**: Flow content in a key position (§7.4 [136]). -/
inductive YamlContext where
  | blockOut
  | blockIn
  | blockKey
  | flowOut
  | flowIn
  | flowKey
  deriving Repr, BEq, Inhabited, DecidableEq

namespace YamlContext

/-- Whether this context is a flow context (`flowOut`, `flowIn`, or `flowKey`).
    Bridges to the scanner's `Bool`-based `ScannerState.inFlow`. -/
def inFlow : YamlContext → Bool
  | .flowOut | .flowIn | .flowKey => true
  | _ => false

/-- Whether this context is a block context (`blockOut`, `blockIn`, or `blockKey`). -/
def inBlock : YamlContext → Bool
  | .blockOut | .blockIn | .blockKey => true
  | _ => false

/-- Whether this is a key context (`blockKey` or `flowKey`). -/
def isKey : YamlContext → Bool
  | .blockKey | .flowKey => true
  | _ => false

end YamlContext

/-! ## YAML Span -/

/-- A source span over the input, giving start and end positions.
    Used by `Positioned`, `nodePositions`, and future production predicates. -/
structure YamlSpan where
  /-- Position where the spanned region starts (inclusive) -/
  start : YamlPos
  /-- Position where the spanned region ends (exclusive — first byte after) -/
  stop : YamlPos
  deriving Repr, BEq, Inhabited

namespace YamlSpan

/-- The byte length of the span. -/
def byteSize (s : YamlSpan) : Nat := s.stop.offset - s.start.offset

/-- Whether the span is empty (zero bytes). -/
def isEmpty (s : YamlSpan) : Bool := s.stop.offset ≤ s.start.offset

/-- Whether a position falls within this span (start ≤ pos < stop). -/
def contains (s : YamlSpan) (pos : YamlPos) : Bool :=
  s.start.offset ≤ pos.offset && pos.offset < s.stop.offset

end YamlSpan

/-- Store a resolved local tag such as `!!int` in verbatim form so it stays
    distinct from the default secondary shorthand for a standard YAML tag.
    The raw lexical resolver has already combined any declared prefix and suffix. -/
def storedNodeTag (handles : Array (String × String)) (handle resolved : String) : String :=
  if resolved.startsWith "!!" && (handle != "!!" || handles.any (·.1 == "!!")) then
    "!<" ++ resolved ++ ">"
  else resolved

/--
A YAML scalar with style information.

We preserve style to support round-trip serialization.
The `tag` field supports explicit typing (e.g., `!!str`, `!!int`).
The `anchor` field preserves the anchor name (`&name`) for round-trip.
The `blockMeta` field preserves chomp/indent for literal/folded scalars.
-/
structure Scalar where
  content : String
  style : ScalarStyle
  tag : Option String := none
  anchor : Option String := none
  blockMeta : Option BlockScalarMeta := none
  deriving Repr, Inhabited, DecidableEq

/-- Transparent boolean equality for `Scalar`.

The auto-derived `BEq` uses `Decidable.rec` internally for `String` fields,
which blocks dependent elimination in proofs (needed for `LawfulBEq`).
This explicit definition avoids `Decidable.rec`. -/
def beqScalar (a b : Scalar) : Bool :=
  a.content == b.content && a.style == b.style &&
  a.tag == b.tag && a.anchor == b.anchor && a.blockMeta == b.blockMeta

instance : BEq Scalar := ⟨beqScalar⟩

/-! ## Collection Styles -/

/--
Block vs flow style for collections.

- **Block**: Indentation-based (`- item` or `key: value`)
- **Flow**: Bracketed JSON-like (`[item]` or `{key: value}`)
-/
inductive CollectionStyle where
  | block
  | flow
  deriving Repr, BEq, Hashable, Inhabited, DecidableEq

/-! ## Core YAML Values -/

/--
Core YAML value types.

YAML 1.2.2 §3.2.1 (https://yaml.org/spec/1.2.2/#3211-nodes) defines three node kinds:
- **Scalar**: Opaque data (strings, numbers, booleans, null, etc.)
- **Sequence**: Ordered collection of nodes
- **Mapping**: Collection of key-value pairs

Each node can carry an optional tag for explicit type annotation.
-/
inductive YamlValue where
  | scalar (s : Scalar)
  | sequence (style : CollectionStyle) (items : Array YamlValue)
      (tag : Option String := none) (anchor : Option String := none)
  | mapping (style : CollectionStyle) (pairs : Array (YamlValue × YamlValue))
      (tag : Option String := none) (anchor : Option String := none)
  | alias (name : String)
  deriving Repr, Inhabited

/-- Transparent boolean equality for `YamlValue`.

The auto-derived `BEq` for recursive inductives with `Array` fields generates
an **opaque** function (`instBEqYamlValue.beq`), which cannot be unfolded in
proofs, blocking `LawfulBEq`. This explicit definition uses structural recursion
on lists (via `.toList`) so the function body is a transparent `def`. -/
def beqYamlValue : YamlValue → YamlValue → Bool
  | .scalar s₁, .scalar s₂ => s₁ == s₂
  | .sequence st₁ items₁ tag₁ anc₁, .sequence st₂ items₂ tag₂ anc₂ =>
    st₁ == st₂ && beqYamlValue.beqList items₁.toList items₂.toList
      && tag₁ == tag₂ && anc₁ == anc₂
  | .mapping st₁ pairs₁ tag₁ anc₁, .mapping st₂ pairs₂ tag₂ anc₂ =>
    st₁ == st₂ && beqYamlValue.beqPairList pairs₁.toList pairs₂.toList
      && tag₁ == tag₂ && anc₁ == anc₂
  | .alias n₁, .alias n₂ => n₁ == n₂
  | _, _ => false
where
  beqList : List YamlValue → List YamlValue → Bool
    | [], [] => true
    | a :: as, b :: bs => beqYamlValue a b && beqList as bs
    | _, _ => false
  beqPairList :
      List (YamlValue × YamlValue) → List (YamlValue × YamlValue) → Bool
    | [], [] => true
    | (k₁, v₁) :: rest₁, (k₂, v₂) :: rest₂ =>
      beqYamlValue k₁ k₂ && beqYamlValue v₁ v₂ && beqPairList rest₁ rest₂
    | _, _ => false

instance : BEq YamlValue := ⟨beqYamlValue⟩

/-! ## Directives -/

/-- YAML directives: `%YAML 1.2` and `%TAG !handle! prefix` -/
inductive Directive where
  | yaml (version : String)
  | tag (handle : String) (tagPrefix : String)
  deriving Repr, BEq, DecidableEq

/-! ## YamlPath — Tree-addressed value navigation (Phase G5b)

A path from the document root to a node in the value tree,
analogous to jq/yq selectors: `.servers[0].port` ≈
`#[.key "servers", .index 0, .key "port"]`.
-/

/-- A single step in a path through a YAML value tree. -/
inductive PathSegment where
  /-- Index into a sequence: `.[i]` -/
  | index (i : Nat)
  /-- Key lookup in a mapping: `.key` -/
  | key (k : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A path from the document root to a node in the value tree. -/
abbrev YamlPath := Array PathSegment

/-! ## Documents -/

/--
A YAML document with optional directives and anchor map.

YAML streams can contain multiple documents separated by `---` markers.

The `anchors` field captures the document's anchor map from the parse phase.
This enables the **Compose** step (YAML 1.2.2 §3.1) to resolve alias nodes.
-/
structure YamlDocument where
  value : YamlValue
  directives : Array Directive := #[]
  anchors : Array (String × YamlValue) := #[]
  /-- Comments collected during scanning (side-channel, §6.6).
      Each entry pairs the source position of the `#` with the comment struct. -/
  comments : Array (YamlPos × Comment) := #[]
  /-- Source span of each node, keyed by path from root (G5c).
      Each entry is `(path, startPos, endPos)` where the positions
      delimit the node's token span in the source. -/
  nodePositions : Array (YamlPath × YamlPos × YamlPos) := #[]
  deriving Repr, BEq, Inhabited

/-! ## Convenience Constructors -/

/-- Create a plain scalar value -/
def YamlValue.plainScalar (content : String) : YamlValue :=
  .scalar { content, style := .plain }

/-- Create a quoted scalar value -/
def YamlValue.quotedScalar (content : String) (style : ScalarStyle := .doubleQuoted) : YamlValue :=
  .scalar { content, style }

/-- Create a flow sequence -/
def YamlValue.flowSequence (items : Array YamlValue) : YamlValue :=
  .sequence .flow items

/-- Create a block sequence -/
def YamlValue.blockSequence (items : Array YamlValue) : YamlValue :=
  .sequence .block items

/-- Create a flow mapping -/
def YamlValue.flowMapping (pairs : Array (YamlValue × YamlValue)) : YamlValue :=
  .mapping .flow pairs

/-- Create a block mapping -/
def YamlValue.blockMapping (pairs : Array (YamlValue × YamlValue)) : YamlValue :=
  .mapping .block pairs

/-- Create the null value -/
def YamlValue.null : YamlValue :=
  .scalar { content := "", style := .plain, tag := some "!!null" }

/-! ## Value Inspection -/

/-- Check if a value is a scalar -/
def YamlValue.isScalar : YamlValue → Bool
  | .scalar _ => true
  | _ => false

/-- Check if a value is a sequence -/
def YamlValue.isSequence : YamlValue → Bool
  | .sequence .. => true
  | _ => false

/-- Check if a value is a mapping -/
def YamlValue.isMapping : YamlValue → Bool
  | .mapping .. => true
  | _ => false

/-- Check if a value is an alias -/
def YamlValue.isAlias : YamlValue → Bool
  | .alias _ => true
  | _ => false

/-- Extract scalar content if value is a scalar -/
def YamlValue.asString? : YamlValue → Option String
  | .scalar s => some s.content
  | _ => none

/-- Extract sequence items if value is a sequence -/
def YamlValue.asArray? : YamlValue → Option (Array YamlValue)
  | .sequence _ items .. => some items
  | _ => none

/-- Extract mapping pairs if value is a mapping -/
def YamlValue.asPairs? : YamlValue → Option (Array (YamlValue × YamlValue))
  | .mapping _ pairs .. => some pairs
  | _ => none

/--
Apply a tag to any YAML value.

Sets the `tag` field on scalars, sequences, and mappings.
Used by the tag parser to annotate parsed values.
-/
def YamlValue.withTag (v : YamlValue) (tag : String) : YamlValue :=
  match v with
  | .scalar s => .scalar { s with tag := some tag }
  | .sequence style items _ anchor => .sequence style items (some tag) anchor
  | .mapping style pairs _ anchor => .mapping style pairs (some tag) anchor
  | .alias name => .alias name  -- aliases refer to anchored node; tag is on that node

/--
Attach an anchor name to any YAML value.

Sets the `anchor` field on scalars, sequences, and mappings.
Used by the parser to preserve `&name` annotations for round-trip.
-/
def YamlValue.withAnchor (v : YamlValue) (name : String) : YamlValue :=
  match v with
  | .scalar s => .scalar { s with anchor := some name }
  | .sequence style items tag _ => .sequence style items tag (some name)
  | .mapping style pairs tag _ => .mapping style pairs tag (some name)
  | .alias n => .alias n  -- aliases don't carry their own anchor

/-- Look up a key in a mapping by string content -/
def YamlValue.lookup? (v : YamlValue) (key : String) : Option YamlValue :=
  match v with
  | .mapping _ pairs .. =>
    pairs.findSome? fun (k, v) =>
      match k with
      | .scalar s => if s.content == key then some v else none
      | _ => none
  | _ => none

/--
Resolve a path against a value tree, returning the addressed sub-value.

Structural recursion on the path segment list. `.index i` indexes into
sequence items, `.key k` looks up in mapping pairs by scalar content.
Returns `none` for type mismatches, out-of-bounds, or unresolvable aliases.
-/
def YamlValue.resolve (v : YamlValue) (path : YamlPath) : Option YamlValue :=
  go v path.toList
where
  go : YamlValue → List PathSegment → Option YamlValue
    | v, [] => some v
    | .sequence _ items .., .index i :: rest =>
      match items[i]? with
      | some child => go child rest
      | none => none
    | .mapping _ pairs .., .key k :: rest =>
      match pairs.findSome? (fun (key, val) =>
        match key with
        | .scalar s => if s.content == k then some val else none
        | _ => none) with
      | some child => go child rest
      | none => none
    | _, _ :: _ => none

/--
Resolve all alias nodes by substituting the anchored value.

Walks the tree, replacing each `.alias name` with the corresponding
value from the anchor map. Unresolved aliases are left as-is.
-/
def YamlValue.resolveAliases (v : YamlValue) (anchors : Array (String × YamlValue)) : YamlValue :=
  match v with
  | .scalar _ => v
  | .sequence style items tag anchor =>
    .sequence style (resolveList items.toList anchors).toArray tag anchor
  | .mapping style pairs tag anchor =>
    .mapping style (resolvePairs pairs.toList anchors).toArray tag anchor
  | .alias name =>
    match anchors.findSome? (fun (n, val) => if n == name then some val else none) with
    | some val => val
    | none => v  -- unresolved alias: preserve as-is
where
  /-- Resolve aliases in a list of values. -/
  resolveList : List YamlValue → Array (String × YamlValue) → List YamlValue
    | [], _ => []
    | v :: vs, anchors => v.resolveAliases anchors :: resolveList vs anchors
  /-- Resolve aliases in a list of key-value pairs. -/
  resolvePairs : List (YamlValue × YamlValue) → Array (String × YamlValue)
      → List (YamlValue × YamlValue)
    | [], _ => []
    | (k, v) :: rest, anchors =>
      (k.resolveAliases anchors, v.resolveAliases anchors) :: resolvePairs rest anchors

/--
Strip all anchor annotations from a `YamlValue` tree.

Clears the `anchor` field on scalars, sequences, and mappings.
Alias nodes are left unchanged (they have no anchor field).

This converts serialization-level anchor metadata into the clean
representation graph form expected by YAML 1.2.2 §3.1.
-/
def YamlValue.stripAnchors (v : YamlValue) : YamlValue :=
  match v with
  | .scalar s => .scalar { s with anchor := none }
  | .sequence style items tag _ =>
    .sequence style (stripList items.toList).toArray tag none
  | .mapping style pairs tag _ =>
    .mapping style (stripPairs pairs.toList).toArray tag none
  | .alias _ => v
where
  /-- Strip anchors in a list of values. -/
  stripList : List YamlValue → List YamlValue
    | [] => []
    | v :: vs => v.stripAnchors :: stripList vs
  /-- Strip anchors in a list of key-value pairs. -/
  stripPairs : List (YamlValue × YamlValue) → List (YamlValue × YamlValue)
    | [] => []
    | (k, v) :: rest =>
      (k.stripAnchors, v.stripAnchors) :: stripPairs rest

/-- Does the string contain any YAML flow indicator character
    (`,`, `[`, `]`, `{`, `}`)? -/
def hasFlowIndicator : List Char → Bool
  | [] => false
  | c :: cs => c == ',' || c == '[' || c == ']' || c == '{' || c == '}' || hasFlowIndicator cs

/--
Adapt a `YamlValue` tree so that every scalar is representable in
**any** flow context.

Plain scalars whose content contains flow indicator characters are
re-styled as `.doubleQuoted` — all other nodes are unchanged. This
ensures `ScalarScannable s inFlow` holds for every `inFlow : Bool`:
- Non-plain scalars: the scannable check is vacuously `True`.
- Plain scalars without flow indicators: the `noFlowIndicators` clause
  in `ScalarScannable` is satisfied even when `inFlow = true`.

This is applied to anchor values in `ParseState.addAnchor` so that
anchors can be aliased into any context (YAML 1.2.2 §7.1).
-/
def YamlValue.adaptForFlowContext (v : YamlValue) : YamlValue :=
  match v with
  | .scalar s =>
    if s.style == .plain && hasFlowIndicator s.content.toList then
      .scalar { s with style := .doubleQuoted }
    else .scalar s
  | .sequence style items tag anchor =>
    .sequence style (adaptList items.toList).toArray tag anchor
  | .mapping style pairs tag anchor =>
    .mapping style (adaptPairs pairs.toList).toArray tag anchor
  | .alias _ => v
where
  adaptList : List YamlValue → List YamlValue
    | [] => []
    | v :: vs => v.adaptForFlowContext :: adaptList vs
  adaptPairs : List (YamlValue × YamlValue) → List (YamlValue × YamlValue)
    | [] => []
    | (k, v) :: rest =>
      (k.adaptForFlowContext, v.adaptForFlowContext) :: adaptPairs rest

/-- No node in the tree carries an anchor property, and no node is an alias.

This is the predicate under which the two resolvers below agree.
`resolveAliasesOrdered` resolves against the ordered environment alone
(§3.2.2.2) while `resolveAliases` does a first-match lookup over a
whole-document table, so they coincide exactly where there is nothing to
resolve and no binding to record — no anchors and no aliases.

Emitter output satisfies both halves: it writes no anchor for any value, and
it routes `.alias` through `emitScalar`, which double-quotes unconditionally,
so an alias leaves as the *string* `"*x"` and never parses back as an alias
node. Parsed-back trees in the round-trip proofs therefore satisfy this. -/
def YamlValue.anchorAliasFree (v : YamlValue) : Bool :=
  match v with
  | .scalar s => s.anchor.isNone
  | .sequence _ items _ anchor => anchor.isNone && goList items.toList
  | .mapping _ pairs _ anchor => anchor.isNone && goPairs pairs.toList
  | .alias _ => false
where
  /-- Anchor-freedom for a list of values. -/
  goList : List YamlValue → Bool
    | [] => true
    | v :: vs => v.anchorAliasFree && goList vs
  /-- Anchor-freedom for a list of key-value pairs. -/
  goPairs : List (YamlValue × YamlValue) → Bool
    | [] => true
    | (k, v) :: rest => k.anchorAliasFree && v.anchorAliasFree && goPairs rest

/--
Resolve alias nodes **order-aware** (YAML 1.2.2 §7.1): an alias node
refers to the *most recent preceding* node with that anchor in document
order — not to a globally selected table entry, which mis-resolves a
document that rebinds an anchor name (`First occurrence: &a Foo`,
`Second occurrence: *a`, `Override anchor: &a Bar`, `Reuse anchor: *a`
must give `Foo` for the first alias and `Bar` for the second).

The walk threads an environment `env` of bindings made so far,
most recent first. A node's anchor binds *after* its own content is
resolved, so an alias never sees the node it sits inside; bound values
are cleaned exactly like `ParseState.addAnchor` cleans stored anchor
values (anchors stripped, scalars adapted for flow contexts).

An alias with no preceding in-tree definition is **preserved as
`.alias`**. §3.2.2.2 defines resolution against the most recent
preceding event and nothing else, so the walk consults `env` alone;
the `anchors` parameter is carried for the signature's sake and no
branch reads it. A first-match lookup over a whole-document table
would answer a different question, and would mis-resolve exactly the
rebound-anchor document this walk exists to get right.

The one shape with no preceding definition at the alias's own
position is a node that has itself as a descendant via the alias
(§3.2.1.3): a collection's anchor binds only after its items are
resolved, so its own interior alias cannot see it. That shape keeps
its `.alias`, which `Scannable` admits and `Grammable` does not.
-/
def YamlValue.resolveAliasesOrdered (v : YamlValue) (anchors : Array (String × YamlValue))
    (env : List (String × YamlValue) := []) : YamlValue × List (String × YamlValue) :=
  match v with
  | .scalar s =>
    (v, match s.anchor with
        | some a => (a, YamlValue.scalar { s with anchor := none } |>.adaptForFlowContext) :: env
        | none => env)
  | .sequence style items tag anchor =>
    let r := goList anchors items.toList env
    let v' := YamlValue.sequence style r.fst.toArray tag anchor
    (v', match anchor with
         | some a => (a, v'.stripAnchors.adaptForFlowContext) :: r.snd
         | none => r.snd)
  | .mapping style pairs tag anchor =>
    let r := goPairs anchors pairs.toList env
    let v' := YamlValue.mapping style r.fst.toArray tag anchor
    (v', match anchor with
         | some a => (a, v'.stripAnchors.adaptForFlowContext) :: r.snd
         | none => r.snd)
  | .alias name =>
    match env.findSome? (fun (n, val) => if n == name then some val else none) with
    | some val => (val, env)
    | none => (v, env)  -- unresolved alias: preserve as-is
where
  /-- Resolve a list of values in order, threading the binding environment. -/
  goList (anchors : Array (String × YamlValue)) :
      List YamlValue → List (String × YamlValue)
      → List YamlValue × List (String × YamlValue)
    | [], env => ([], env)
    | v :: vs, env =>
      let r := v.resolveAliasesOrdered anchors env
      let rs := goList anchors vs r.snd
      (r.fst :: rs.fst, rs.snd)
  /-- Resolve a list of key-value pairs in order (key before value),
      threading the binding environment. -/
  goPairs (anchors : Array (String × YamlValue)) :
      List (YamlValue × YamlValue) → List (String × YamlValue)
      → List (YamlValue × YamlValue) × List (String × YamlValue)
    | [], env => ([], env)
    | (k, v) :: rest, env =>
      let rk := k.resolveAliasesOrdered anchors env
      let rv := v.resolveAliasesOrdered anchors rk.snd
      let rs := goPairs anchors rest rv.snd
      ((rk.fst, rv.fst) :: rs.fst, rs.snd)

/--
**Compose**: resolve aliases and strip anchor annotations.

This is the "Compose" step from YAML 1.2.2 §3.1
(https://yaml.org/spec/1.2.2/#31-processes).

Takes a serialization tree (with `.alias` nodes and `anchor` fields)
and produces a representation graph (all aliases resolved, no anchors).

Alias resolution is **order-aware** (`resolveAliasesOrdered`): each
alias binds to the most recent preceding definition of its anchor name
(§7.1), so a document that rebinds an anchor name resolves each alias
against the definition in scope at the alias's own position. That
ordered environment is the only thing resolution consults, which is
what §3.2.2.2 specifies; the document's parse-time anchor map answers
a different question and no branch reads it.
-/
def YamlDocument.compose (doc : YamlDocument) : YamlDocument :=
  { doc with
    value := (doc.value.resolveAliasesOrdered doc.anchors).fst.stripAnchors
    anchors := #[] }

/-- Strip all comments from a document (§6.6: comments are presentation detail). -/
def YamlDocument.stripComments (doc : YamlDocument) : YamlDocument :=
  { doc with comments := #[] }

/-- Strip node positions (presentation detail, like comments). -/
def YamlDocument.stripPositions (doc : YamlDocument) : YamlDocument :=
  { doc with nodePositions := #[] }

/-- Find all comments whose source position falls within the span of
    the node at `path`. Returns an empty array if the path is not in
    the position map. -/
def YamlDocument.commentsFor (doc : YamlDocument) (path : YamlPath) : Array Comment :=
  match doc.nodePositions.find? (fun (p, _, _) => p == path) with
  | some (_, startPos, endPos) =>
    doc.comments.filterMap fun (pos, c) =>
      if startPos.offset ≤ pos.offset && pos.offset ≤ endPos.offset then some c else none
  | none => #[]

/-- Extract all comment text strings from a document, ignoring positions.
    Useful for position-independent comment round-trip comparisons. -/
def YamlDocument.commentTexts (doc : YamlDocument) : Array String :=
  doc.comments.map fun (_, c) => c.text

/-! ## Anchor Map

The `AnchorMap` type and its algebra (Item 12) live in
`L4YAML/Algebra/AnchorMap.lean` (Initiative 4 Phase 2 — D4: one
file per algebra-item cluster). Consumers should
`import L4YAML.Algebra.AnchorMap` and `open L4YAML.Algebra` to
access `AnchorMap`, `AnchorMap.empty`, `AnchorMap.insert`,
`AnchorMap.find?`, and the three laws (`find?_insert`,
`find?_insert_ne`, `find?_empty`).
-/

end L4YAML

end Blanket
