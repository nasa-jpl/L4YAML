module

public import L4YAML.Proofs.Output.DumpRoundTrip



public meta import L4YAML.Output.Emitter
public meta import L4YAML.Parser.Composition
@[expose] public section Blanket

namespace L4YAML.Proofs.DumpRoundTrip

open L4YAML
open L4YAML.Dump
open L4YAML.Emit
open L4YAML.TokenParser

private def dumpRoundTrips (v : YamlValue) (cfg : DumpConfig := {}) : Bool :=
  match parseYamlSingle (dump v cfg) with
  | .ok v' => contentEq v v'
  | .error _ => false

-- ═══════════════════════════════════════════════════════════════════
-- §4a: Plain scalar round-trips
-- ═══════════════════════════════════════════════════════════════════

#guard dumpRoundTrips (.plainScalar "hello")
#guard dumpRoundTrips (.plainScalar "world")
#guard dumpRoundTrips (.plainScalar "two words")
#guard dumpRoundTrips (.plainScalar "123")
#guard dumpRoundTrips (.plainScalar "foo-bar_baz")

-- ═══════════════════════════════════════════════════════════════════
-- §4b: Auto-quoted scalar round-trips
-- ═══════════════════════════════════════════════════════════════════

-- Reserved words: auto-quoted → parsed as double-quoted string → content match
#guard dumpRoundTrips (.plainScalar "true")
#guard dumpRoundTrips (.plainScalar "false")
#guard dumpRoundTrips (.plainScalar "null")
#guard dumpRoundTrips (.plainScalar "yes")
#guard dumpRoundTrips (.plainScalar "~")

-- Empty string: auto-quoted as `""`
#guard dumpRoundTrips (.plainScalar "")

-- Special characters: auto-quoted
#guard dumpRoundTrips (.plainScalar "key: value")
#guard dumpRoundTrips (.plainScalar "has #comment")
#guard dumpRoundTrips (.plainScalar "{flow}")
#guard dumpRoundTrips (.plainScalar "[array]")

-- ═══════════════════════════════════════════════════════════════════
-- §4c: Double-quoted config round-trips
-- ═══════════════════════════════════════════════════════════════════

#guard dumpRoundTrips (.plainScalar "hello") { scalarStyle := .doubleQuoted }
#guard dumpRoundTrips (.plainScalar "special chars!") { scalarStyle := .doubleQuoted }

-- ═══════════════════════════════════════════════════════════════════
-- §4d: Single-quoted config round-trips
-- ═══════════════════════════════════════════════════════════════════

#guard dumpRoundTrips (.plainScalar "hello") { scalarStyle := .singleQuoted }
#guard dumpRoundTrips (.plainScalar "it's") { scalarStyle := .singleQuoted }

-- ═══════════════════════════════════════════════════════════════════
-- §4e: Flow collection round-trips
-- ═══════════════════════════════════════════════════════════════════

#guard dumpRoundTrips (.sequence .flow #[])
#guard dumpRoundTrips (.sequence .flow #[.plainScalar "a"])
#guard dumpRoundTrips (.sequence .flow #[.plainScalar "a", .plainScalar "b"])
#guard dumpRoundTrips (.mapping .flow #[])
#guard dumpRoundTrips (.mapping .flow #[
  (.plainScalar "k", .plainScalar "v")])
#guard dumpRoundTrips (.mapping .flow #[
  (.plainScalar "k1", .plainScalar "v1"),
  (.plainScalar "k2", .plainScalar "v2")])

-- ═══════════════════════════════════════════════════════════════════
-- §4f: Block sequence round-trips
-- ═══════════════════════════════════════════════════════════════════

#guard dumpRoundTrips (.sequence .block #[.plainScalar "a"])
#guard dumpRoundTrips (.sequence .block #[.plainScalar "a", .plainScalar "b"])
#guard dumpRoundTrips (.sequence .block #[
  .plainScalar "x", .plainScalar "y", .plainScalar "z"])

-- ═══════════════════════════════════════════════════════════════════
-- §4g: Block mapping round-trips
-- ═══════════════════════════════════════════════════════════════════

#guard dumpRoundTrips (.mapping .block #[
  (.plainScalar "key", .plainScalar "val")])
#guard dumpRoundTrips (.mapping .block #[
  (.plainScalar "a", .plainScalar "1"),
  (.plainScalar "b", .plainScalar "2")])

-- ═══════════════════════════════════════════════════════════════════
-- §4h: Nested structure round-trips
-- ═══════════════════════════════════════════════════════════════════

-- Mapping with sequence value
#guard dumpRoundTrips (.mapping .block #[
  (.plainScalar "items", .sequence .block #[
    .plainScalar "a", .plainScalar "b"])])

-- Mapping with nested mapping value
#guard dumpRoundTrips (.mapping .block #[
  (.plainScalar "outer", .mapping .block #[
    (.plainScalar "inner", .plainScalar "val")])])

-- Mapping with flow sequence value (mixed block/flow)
#guard dumpRoundTrips (.mapping .block #[
  (.plainScalar "list", .sequence .flow #[.plainScalar "a", .plainScalar "b"])])

-- Flow collection with nested flow
#guard dumpRoundTrips (.sequence .flow #[
  .sequence .flow #[.plainScalar "a"] ,
  .mapping .flow #[(.plainScalar "k", .plainScalar "v")]])

-- Block mapping whose key is a block mapping, a block sequence, or a scalar with line breaks
#guard dumpRoundTrips (.mapping .block #[
  (.mapping .block #[(.plainScalar "x", .plainScalar "1")], .plainScalar "point")])
#guard dumpRoundTrips (.mapping .block #[
  (.sequence .block #[.plainScalar "a", .plainScalar "b"], .plainScalar "pair")])
#guard dumpRoundTrips (.mapping .block #[
  (.scalar ⟨"one\ntwo\n", .literal, none, none, none⟩, .plainScalar "text")])
-- The same keys inside a block sequence item and before a block value
#guard dumpRoundTrips (.sequence .block #[.mapping .block #[
  (.sequence .block #[.plainScalar "a", .plainScalar "b"],
   .sequence .block #[.plainScalar "c", .plainScalar "d"])]])

-- ═══════════════════════════════════════════════════════════════════
-- §4i: Escape round-trips through dump
-- ═══════════════════════════════════════════════════════════════════

-- Control characters that get escaped in double-quoted context
#guard dumpRoundTrips (.plainScalar "tab\there")
#guard dumpRoundTrips (.plainScalar "back\\slash")
#guard dumpRoundTrips (.plainScalar "say \"hi\"")

-- ═══════════════════════════════════════════════════════════════════
-- §4j: Config overrides round-trip
-- ═══════════════════════════════════════════════════════════════════

-- Flow config on block values
#guard dumpRoundTrips (.sequence .block #[.plainScalar "a"]) { defaultStyle := .flow }
#guard dumpRoundTrips (.mapping .block #[(.plainScalar "k", .plainScalar "v")])
  { defaultStyle := .flow }

-- Custom indent (does not affect content)
#guard dumpRoundTrips (.mapping .block #[
  (.plainScalar "key", .sequence .block #[.plainScalar "a"])]) { indent := 4 }


-- ═══════════════════════════════════════════════════════════════════
-- §4k: Tags survive parse → dump → parse (verbatim and `%TAG`-expanded tags)
-- ═══════════════════════════════════════════════════════════════════

/-- Parse `input`, dump it, parse the dump: the two values are equal, tags included. -/
private def tagRoundTrips (input : String) : Bool :=
  match parseYamlSingle input with
  | .ok v =>
    (match parseYamlSingle (dump v { plainCoreScalars := false }) with
     | .ok v' => v == v'
     | .error _ => false)
  | .error _ => false

#guard tagRoundTrips "!<tag:yaml.org,2002:int> 5"
#guard tagRoundTrips "%TAG !e! tag:example.com,2000:\n---\n!e!foo bar"
#guard tagRoundTrips "%TAG !e! !my-\n---\n!e!x y"
#guard tagRoundTrips "!<tag:yaml.org,2002:seq> [a, b]"
#guard tagRoundTrips "!<tag:yaml.org,2002:map> {k: v}"
#guard tagRoundTrips "!<tag:yaml.org,2002:map>\nk: v"
#guard tagRoundTrips "!<tag:yaml.org,2002:seq>\n- a\n- !<x:y> b"
#guard tagRoundTrips "[!<a:b> c, {!<d:e> f: !<g:h> i}]"
#guard tagRoundTrips "!<!a,b> [c]"
#guard tagRoundTrips "!<tag:x,2000:a%20b> v"
#guard tagRoundTrips "!!str a"
#guard tagRoundTrips "!foo a"
#guard tagRoundTrips "!<!foo> a"
#guard tagRoundTrips "! a"


/-- Parse the document `input`, dump it with its directives, parse the dump: the
    two values are equal, tags included. -/
private def docTagRoundTrips (input : String) : Bool :=
  match parseYamlSingleRaw input with
  | .ok d =>
    (match parseYamlSingleRaw (dumpDocument d { plainCoreScalars := false }) with
     | .ok d' => d.value == d'.value
     | .error _ => false)
  | .error _ => false

-- A `%TAG` directive that redeclares `!` or `!!` is kept by `dumpDocument`, so a
-- shorthand on that handle is written verbatim and the directive cannot rebind it
#guard docTagRoundTrips "%TAG ! tag:example.com,2000:\n---\n!<!foo> a"
#guard docTagRoundTrips "%TAG ! tag:example.com,2000:\n---\n[!<!foo> a, !bar b, !<x:y> c]"
#guard docTagRoundTrips "%TAG !! tag:example.com,2000:\n---\n!!int 5"
#guard docTagRoundTrips "%TAG !! tag:example.com,2000:\n---\n!<tag:yaml.org,2002:int> 5"
-- `%TAG !! !!` makes `!!str` a local tag; it is not written as the standard one
#guard docTagRoundTrips "%TAG !! !!\n---\n!!str a"
#guard docTagRoundTrips "%TAG !! !!\n---\n[!!int 5, !<!!map> {a: b}]"
#guard docTagRoundTrips "%TAG ! !\n---\n!foo a"
#guard docTagRoundTrips "%TAG !e! tag:example.com,2000:\n---\n- !e!foo a\n- !bar b\n- !!str c"

-- An alias used as a mapping key survives raw parse → dump → raw parse. `docTagRoundTrips`
-- compares whole values, and the raw parse keeps `.alias` nodes.
#guard docTagRoundTrips "first: &k a\n*k : v"
#guard docTagRoundTrips "{first: &k a, *k : v}"
#guard docTagRoundTrips "first: &k a\n*k :\n  - x\n  - y"
#guard docTagRoundTrips "&a a: &b b\n*b : *a"
-- An alias value, and an anchor whose name ends in `:`, are written as before.
#guard docTagRoundTrips "first: &k a\nsecond: *k"
#guard docTagRoundTrips "&a: key: v\nother: *a:"

-- Default config: under a redeclared `!!`, `!!int 5` is a local tag and is kept
private def docDefaultTagRoundTrips (input : String) : Bool :=
  match parseYamlSingleRaw input with
  | .ok d =>
    (match parseYamlSingleRaw (dumpDocument d {}) with
     | .ok d' => d.value == d'.value
     | .error _ => false)
  | .error _ => false

#guard docDefaultTagRoundTrips "%TAG !! !!\n---\n!!int 5"
#guard docDefaultTagRoundTrips "%TAG !! !!\n---\n[!!int 5, !!float 1.5]"
#guard docDefaultTagRoundTrips "%TAG !! tag:example.com,2000:\n---\n!!int 5"
#guard (parseYamlSingleRaw "%TAG !! !!\n---\n!!int 5").toOption.map (dumpDocument · {}) ==
  some "%TAG !! !!\n---\n!<!!int> 5"
-- Positive control: without a directive the redundant core shorthand is left out
#guard (parseYamlSingleRaw "!!int 5").toOption.map (dumpDocument · {}) == some "5"

-- A valid `%XX` escape is kept.  The scanner refuses a malformed one, so a parsed
-- tag never has it; one built in code is escaped and then re-parses
#guard tagRoundTrips "!<tag:x,2000:a%2Fb> v"
#guard (parseYamlSingle "!<a%zz> v").toOption.isNone
#guard (parseYamlSingle "!<tag:example.com,2024:discount%> value").toOption.isNone
#guard dump (.scalar ⟨"v", .plain, some "a%zz", none, none⟩) == "!<a%25zz> v"
#guard (parseYamlSingle "!<a%25zz> v").toOption.map (dump ·) == some "!<a%25zz> v"

-- Default config: only a `!!` shorthand core tag that says what the plain content
-- already resolves to is left out (`plainCoreScalars`); a tag written as a URI
-- in the source is kept, so the value round-trips with its tag
private def defaultTagRoundTrips (input : String) : Bool :=
  match parseYamlSingle input with
  | .ok v =>
    (match parseYamlSingle (dump v) with
     | .ok v' => v == v'
     | .error _ => false)
  | .error _ => false

#guard (parseYamlSingle "!<tag:yaml.org,2002:int> 5").toOption.map (dump ·) ==
  some "!<tag:yaml.org,2002:int> 5"
#guard (parseYamlSingle "!!int 5").toOption.map (dump ·) == some "5"
#guard defaultTagRoundTrips "!<tag:yaml.org,2002:int> 5"
#guard defaultTagRoundTrips "!<tag:yaml.org,2002:str> 5"
#guard defaultTagRoundTrips "!<tag:yaml.org,2002:float> 1.5"
#guard defaultTagRoundTrips "[!<tag:yaml.org,2002:int> 5, !<tag:yaml.org,2002:float> 1.5]"
#guard defaultTagRoundTrips "%TAG !y! tag:yaml.org,2002:\n---\n{a: !y!int 5}"

-- Keep locally resolved tags distinct from standard shorthand, even with identical
-- directives and node positions. Pin the emitted body independently of value equality.
private def dumpedDocument (src : String) (cfg : DumpConfig := {}) : Option String :=
  (parseYamlSingleRaw src).toOption.map (dumpDocument · cfg)

#guard dumpedDocument "%TAG !! !!\n---\n!!int 5" == some "%TAG !! !!\n---\n!<!!int> 5"
#guard dumpedDocument "%TAG !e! !!\n---\n!e!int 5" == some "%TAG !e! !!\n---\n!<!!int> 5"
#guard dumpedDocument "%TAG !e! !!\n---\n!!int  5" == some "%TAG !e! !!\n---\n5"
#guard dumpedDocument "!<!!int> 5" == some "!<!!int> 5"
#guard dumpedDocument "!!int 5" == some "5"
#guard dumpedDocument "!!str a" { verbatimTags := true } == some "!<tag:yaml.org,2002:str> a"


end L4YAML.Proofs.DumpRoundTrip

end Blanket
