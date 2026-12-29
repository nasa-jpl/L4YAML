module

public import L4YAML.Output.Dump
public import L4YAML.Output.Emitter
public import L4YAML.Parser.Composition
public import L4YAML.Proofs.Output.DumpRoundTrip
public import Tests.VerifiedResult

@[expose] public section Blanket

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Dump Round-Trip Verified Tests

Runtime verification tests for the style-aware dump function. These
mirror the `native_decide` theorems and `#guard` checks in
`Proofs/DumpRoundTrip.lean`, providing explicit coverage tracking
in the HTML dashboard.

## Categories

1. **Structural** — dump output shape and non-emptiness
2. **Content analysis** — `isPlainSafe` correctness
3. **Style preservation** — config overrides, block scalars, anchors/tags
4. **Dump→Parse round-trip** — dump, parse back, verify `contentEq`
5. **Document dump** — directives, markers, multi-document streams
-/

open L4YAML
open L4YAML.Dump
open L4YAML.Emit
open L4YAML.TokenParser
open Tests

namespace Tests.DumpRoundTrip

/-! ## Helpers -/

/-- Dump a value, parse it back, check content equivalence. -/
def dumpRoundTrips (v : YamlValue) (cfg : DumpConfig := {}) : Bool :=
  match parseYamlSingle (dump v cfg) with
  | .ok v' => contentEq v v'
  | .error _ => false

/-! ## §1: Structural Properties -/

def testStructural (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Structural properties"

  -- Output shape
  check state "plain scalar → content itself"
    (dump (.plainScalar "hello") == "hello")
  check state "empty string → double-quoted \"\""
    (dump (.plainScalar "") == "\"\"")
  check state "reserved 'true' → auto-quoted"
    (dump (.plainScalar "true") == "\"true\"")
  check state "reserved 'null' → auto-quoted"
    (dump (.plainScalar "null") == "\"null\"")
  check state "reserved 'yes' → auto-quoted"
    (dump (.plainScalar "yes") == "\"yes\"")
  check state "empty flow sequence → []"
    (dump (.sequence .flow #[]) == "[]")
  check state "empty flow mapping → {}"
    (dump (.mapping .flow #[]) == "{}")
  check state "empty block sequence → [] (degenerate)"
    (dump (.sequence .block #[]) == "[]")
  check state "empty block mapping → {} (degenerate)"
    (dump (.mapping .block #[]) == "{}")
  check state "alias → *name"
    (dump (.alias "anchor1") == "*anchor1")
  check state "alias key → *name : value"
    (dump (.mapping .block #[(.alias "k", .plainScalar "v")]) == "*k : v")
  check state "alias key in a flow mapping → {*name : value}"
    (dump (.mapping .flow #[(.alias "k", .plainScalar "v")]) == "{*k : v}")
  check state "alias key survives raw parse → dump → raw parse"
    (match parseYamlSingleRaw "first: &k a\n*k : v" with
     | .ok d =>
       (match parseYamlSingleRaw (dump d.value) with
        | .ok d' => d.value == d'.value
        | .error _ => false)
     | .error _ => false)

  -- Non-emptiness
  check state "plain scalar output non-empty"
    ((dump (.plainScalar "x")).length > 0)
  check state "empty scalar output non-empty (quotes)"
    ((dump (.plainScalar "")).length > 0)
  check state "flow sequence output non-empty"
    ((dump (.sequence .flow #[])).length > 0)
  check state "flow mapping output non-empty"
    ((dump (.mapping .flow #[])).length > 0)

/-! ## §2: Content Analysis Correctness -/

def testContentAnalysis (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Content analysis (isPlainSafe)"

  -- Plain-safe positive
  check state "simple word is plain-safe"
    (isPlainSafe "hello" == true)
  check state "number is plain-safe"
    (isPlainSafe "42" == true)
  check state "mixed alphanum is plain-safe"
    (isPlainSafe "hello123" == true)
  check state "interior space is plain-safe"
    (isPlainSafe "two words" == true)

  -- Plain-safe negative: structure
  check state "empty string not plain-safe"
    (isPlainSafe "" == false)
  check state "leading space not plain-safe"
    (isPlainSafe " leading" == false)
  check state "trailing space not plain-safe"
    (isPlainSafe "trailing " == false)
  check state "newline not plain-safe"
    (isPlainSafe "line\nnewline" == false)
  check state "': ' (colon-space) not plain-safe"
    (isPlainSafe "key: val" == false)
  check state "' #' (space-hash) not plain-safe"
    (isPlainSafe "word #comment" == false)

  -- Flow indicators
  check state "'{' not plain-safe"
    (isPlainSafe "{flow}" == false)
  check state "'[' not plain-safe"
    (isPlainSafe "[arr]" == false)

  -- Reserved words
  check state "'true' not plain-safe"
    (isPlainSafe "true" == false)
  check state "'false' not plain-safe"
    (isPlainSafe "false" == false)
  check state "'null' not plain-safe"
    (isPlainSafe "null" == false)
  check state "'~' not plain-safe"
    (isPlainSafe "~" == false)
  check state "'Yes' not plain-safe"
    (isPlainSafe "Yes" == false)
  check state "'NO' not plain-safe"
    (isPlainSafe "NO" == false)

  -- Leading indicators (§5.3)
  check state "'-item' not plain-safe"
    (isPlainSafe "-item" == false)
  check state "'?key' not plain-safe"
    (isPlainSafe "?key" == false)
  check state "':val' not plain-safe"
    (isPlainSafe ":val" == false)
  check state "'&anchor' not plain-safe"
    (isPlainSafe "&anchor" == false)
  check state "'*alias' not plain-safe"
    (isPlainSafe "*alias" == false)
  check state "'!tag' not plain-safe"
    (isPlainSafe "!tag" == false)
  check state "'|literal' not plain-safe"
    (isPlainSafe "|literal" == false)
  check state "'>folded' not plain-safe"
    (isPlainSafe ">folded" == false)
  check state "single-quote leader not plain-safe"
    (isPlainSafe "'quoted" == false)
  check state "double-quote leader not plain-safe"
    (isPlainSafe "\"quoted" == false)
  check state "'%directive' not plain-safe"
    (isPlainSafe "%directive" == false)
  check state "'@reserved' not plain-safe"
    (isPlainSafe "@reserved" == false)
  check state "'`reserved' not plain-safe"
    (isPlainSafe "`reserved" == false)

/-! ## §3: Style Preservation -/

def testStylePreservation (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Style preservation"

  -- Config overrides
  check state "config doubleQuoted forces quoting"
    (dump (.plainScalar "hello") { scalarStyle := .doubleQuoted } == "\"hello\"")
  check state "config singleQuoted forces quoting"
    (dump (.plainScalar "hello") { scalarStyle := .singleQuoted } == "'hello'")
  check state "singleQuoted falls back to double for newlines"
    (dump (.scalar ⟨"a\nb", .plain, none, none, none⟩) { scalarStyle := .singleQuoted } ==
      "\"a\\nb\"")

  -- Block scalar styles
  check state "literal block scalar honored"
    (dump (.scalar ⟨"line1\nline2", .literal, none, none, none⟩) ==
      "|\n  line1\n  line2")
  check state "folded block scalar honored"
    (dump (.scalar ⟨"line1\nline2", .folded, none, none, none⟩) ==
      ">\n  line1\n  line2")
  check state "literal strip chomp (|-)"
    (dump (.scalar ⟨"text\nhere", .literal, none, none, some ⟨.strip, none⟩⟩) ==
      "|-\n  text\n  here")
  check state "literal keep chomp (|+)"
    (dump (.scalar ⟨"text\nhere", .literal, none, none, some ⟨.keep, none⟩⟩) ==
      "|+\n  text\n  here")

  -- Collection style overrides
  check state "config flow overrides block sequence"
    (dump (.sequence .block #[.plainScalar "a"]) { defaultStyle := .flow } ==
      "[a]")
  check state "config flow overrides block mapping"
    (dump (.mapping .block #[(.plainScalar "k", .plainScalar "v")])
      { defaultStyle := .flow } == "{k: v}")
  check state "flow annotation preserved with block config"
    (dump (.sequence .flow #[.plainScalar "a"]) { defaultStyle := .block } ==
      "[a]")

  -- Anchor/tag emission
  check state "anchor emitted"
    (dump (.scalar ⟨"val", .plain, none, some "a1", none⟩) == "&a1 val")
  check state "redundant core tag elided (plain 42 is already an int)"
    (dump (.scalar ⟨"42", .plain, some "!!int", none, none⟩) == "42")
  check state "redundant core tag kept with plainCoreScalars := false"
    (dump (.scalar ⟨"42", .plain, some "!!int", none, none⟩)
      { plainCoreScalars := false } == "!!int 42")
  check state "non-redundant core tag emitted (!!str on 42)"
    (dump (.scalar ⟨"42", .plain, some "!!str", none, none⟩) == "!!str 42")
  check state "core tag that content does not satisfy is emitted (!!int abc)"
    (dump (.scalar ⟨"abc", .plain, some "!!int", none, none⟩) == "!!int abc")
  check state "tag + anchor both emitted"
    (dump (.scalar ⟨"v", .plain, some "!!str", some "anc", none⟩) ==
      "!!str &anc v")

/-! ## §4: Dump→Parse Round-Trip -/

def testDumpRoundTrip (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Dump→Parse round-trip"

  -- Plain scalars
  check state "plain 'hello' round-trips"
    (dumpRoundTrips (.plainScalar "hello"))
  check state "plain 'two words' round-trips"
    (dumpRoundTrips (.plainScalar "two words"))
  check state "plain '123' round-trips"
    (dumpRoundTrips (.plainScalar "123"))

  -- Auto-quoted reserved words
  check state "reserved 'true' round-trips"
    (dumpRoundTrips (.plainScalar "true"))
  check state "reserved 'false' round-trips"
    (dumpRoundTrips (.plainScalar "false"))
  check state "reserved 'null' round-trips"
    (dumpRoundTrips (.plainScalar "null"))
  check state "reserved 'yes' round-trips"
    (dumpRoundTrips (.plainScalar "yes"))
  check state "reserved '~' round-trips"
    (dumpRoundTrips (.plainScalar "~"))

  -- Auto-quoted special chars
  check state "empty string round-trips"
    (dumpRoundTrips (.plainScalar ""))
  check state "'key: value' round-trips"
    (dumpRoundTrips (.plainScalar "key: value"))
  check state "'has #comment' round-trips"
    (dumpRoundTrips (.plainScalar "has #comment"))
  check state "'{flow}' round-trips"
    (dumpRoundTrips (.plainScalar "{flow}"))
  check state "'[array]' round-trips"
    (dumpRoundTrips (.plainScalar "[array]"))

  -- Config-forced quoting
  check state "double-quoted config round-trips"
    (dumpRoundTrips (.plainScalar "hello") { scalarStyle := .doubleQuoted })
  check state "single-quoted config round-trips"
    (dumpRoundTrips (.plainScalar "hello") { scalarStyle := .singleQuoted })

  -- Flow collections
  check state "empty flow seq round-trips"
    (dumpRoundTrips (.sequence .flow #[]))
  check state "flow seq [a] round-trips"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "a"]))
  check state "flow seq [a, b] round-trips"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "a", .plainScalar "b"]))
  check state "empty flow map round-trips"
    (dumpRoundTrips (.mapping .flow #[]))
  check state "flow map {k: v} round-trips"
    (dumpRoundTrips (.mapping .flow #[
      (.plainScalar "k", .plainScalar "v")]))
  check state "flow map 2 pairs round-trips"
    (dumpRoundTrips (.mapping .flow #[
      (.plainScalar "k1", .plainScalar "v1"),
      (.plainScalar "k2", .plainScalar "v2")]))

  -- Block collections
  check state "block seq [a] round-trips"
    (dumpRoundTrips (.sequence .block #[.plainScalar "a"]))
  check state "block seq [a, b] round-trips"
    (dumpRoundTrips (.sequence .block #[.plainScalar "a", .plainScalar "b"]))
  check state "block map {key: val} round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "key", .plainScalar "val")]))
  check state "block map 2 pairs round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "a", .plainScalar "1"),
      (.plainScalar "b", .plainScalar "2")]))

  -- Nested structures
  check state "mapping with seq value round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "items", .sequence .block #[
        .plainScalar "a", .plainScalar "b"])]))
  check state "nested mapping round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "outer", .mapping .block #[
        (.plainScalar "inner", .plainScalar "val")])]))
  check state "mixed block/flow round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "list", .sequence .flow #[.plainScalar "a", .plainScalar "b"])]))
  check state "block mapping as a mapping key round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.mapping .block #[(.plainScalar "x", .plainScalar "1")], .plainScalar "point")]))
  check state "block sequence as a mapping key round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.sequence .block #[.plainScalar "a", .plainScalar "b"], .plainScalar "pair")]))
  check state "multi-line scalar as a mapping key round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.scalar ⟨"one\ntwo\n", .literal, none, none, none⟩, .plainScalar "text")]))
  check state "nested flow round-trips"
    (dumpRoundTrips (.sequence .flow #[
      .sequence .flow #[.plainScalar "a"],
      .mapping .flow #[(.plainScalar "k", .plainScalar "v")]]))

  -- Escapes
  check state "tab escape round-trips"
    (dumpRoundTrips (.plainScalar "tab\there"))
  check state "backslash round-trips"
    (dumpRoundTrips (.plainScalar "back\\slash"))
  check state "embedded quotes round-trips"
    (dumpRoundTrips (.plainScalar "say \"hi\""))

  -- Config overrides
  check state "flow config on block seq round-trips"
    (dumpRoundTrips (.sequence .block #[.plainScalar "a"]) { defaultStyle := .flow })
  check state "flow config on block map round-trips"
    (dumpRoundTrips (.mapping .block #[(.plainScalar "k", .plainScalar "v")])
      { defaultStyle := .flow })
  check state "custom indent round-trips"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "key", .sequence .block #[.plainScalar "a"])]) { indent := 4 })

/-! ## §5: Document Dump Properties -/

def testDocumentDump (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Document dump"

  check state "dumpDirective YAML"
    (dumpDirective (.yaml "1.2") == "%YAML 1.2")
  check state "dumpDirective TAG"
    (dumpDirective (.tag "!!" "tag:yaml.org,2002:") ==
      "%TAG !! tag:yaml.org,2002:")
  check state "document no directives"
    (dumpDocument ⟨.plainScalar "hello", #[], #[], #[], #[]⟩ == "hello")
  check state "document with YAML directive"
    (dumpDocument ⟨.plainScalar "hello", #[.yaml "1.2"], #[], #[], #[]⟩ ==
      "%YAML 1.2\n---\nhello")
  check state "document multiple directives"
    (dumpDocument ⟨.plainScalar "v", #[.yaml "1.2", .tag "!e!" "tag:e.com,2000:"], #[], #[], #[]⟩ ==
      "%YAML 1.2\n%TAG !e! tag:e.com,2000:\n---\nv")
  check state "dumpDocuments empty"
    (dumpDocuments #[] == "")
  check state "dumpDocuments single"
    (dumpDocuments #[⟨.plainScalar "hello", #[], #[], #[], #[]⟩] == "hello")
  check state "dumpDocuments two → ---/..."
    (dumpDocuments #[⟨.plainScalar "a", #[], #[], #[], #[]⟩, ⟨.plainScalar "b", #[], #[], #[], #[]⟩] ==
      "a\n---\nb\n...")
  check state "dumpDocuments three"
    (dumpDocuments #[⟨.plainScalar "a", #[], #[], #[], #[]⟩, ⟨.plainScalar "b", #[], #[], #[], #[]⟩,
                     ⟨.plainScalar "c", #[], #[], #[], #[]⟩] ==
      "a\n---\nb\n---\nc\n...")

/-! ### §6: Flow-context edge cases (v0.2.13.4) -/

/-- Test flow-context-aware dumping: scalars with `:`, `#`, etc. inside
    flow collections, and block-in-flow auto-promotion. -/
def testFlowContextEdgeCases (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Flow-context edge cases (v0.2.13.4)"
  -- Colon-containing scalars in flow sequence must be quoted
  check state "flow seq: colon in value quotes"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "a:b"]))
  check state "flow seq: trailing colon quotes"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "abc:"]))
  -- Flow mapping with colon in value
  check state "flow map: colon in value quotes"
    (dumpRoundTrips (.mapping .flow #[(.plainScalar "k", .plainScalar "v:w")]))
  -- Nested colon patterns
  check state "flow seq: key:value pattern quotes"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "key: value"]))
  check state "flow map: colon-only value quotes"
    (dumpRoundTrips (.mapping .flow #[(.plainScalar "k", .plainScalar ":")]))
  -- Block collection inside flow auto-promoted to flow
  check state "block seq in flow map → flow"
    (dumpRoundTrips (.mapping .flow #[
      (.plainScalar "k", .sequence .block #[.plainScalar "a", .plainScalar "b"])]))
  check state "block map in flow seq → flow"
    (dumpRoundTrips (.sequence .flow #[
      .mapping .block #[(.plainScalar "x", .plainScalar "y")]]))
  -- Deep nesting: block inside flow inside block
  check state "block-in-flow-in-block round-trip"
    (dumpRoundTrips (.mapping .block #[
      (.plainScalar "outer",
       .sequence .flow #[
         .mapping .block #[(.plainScalar "a", .plainScalar "1")]])]))
  -- Verify block-in-flow actually becomes flow (structural check)
  check state "block seq in flow renders as flow brackets"
    (let yaml := dump (.mapping .flow #[
       (.plainScalar "k", .sequence .block #[.plainScalar "a", .plainScalar "b"])])
     (yaml.splitOn "[a, b]").length > 1)
  -- Multi-line content in flow context → double-quoted (not block scalar)
  check state "flow seq: multiline scalar double-quoted"
    (dumpRoundTrips (.sequence .flow #[
      .scalar { content := "line1\nline2", style := .literal }]))
  -- Trailing dash in flow context
  check state "flow seq: trailing dash quotes"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "abc-"]))
  -- Config override: flow config + block-annotated children
  check state "flow config forces all to flow"
    (dumpRoundTrips (.sequence .block #[.plainScalar "a", .plainScalar "b"])
      { defaultStyle := .flow })
  -- Hash in flow value
  check state "flow seq: hash in value quotes"
    (dumpRoundTrips (.sequence .flow #[.plainScalar "a #b"]))
  -- Trailing colon in block context also quotes
  check state "block seq: trailing colon quotes"
    (dumpRoundTrips (.sequence .block #[.plainScalar "abc:"]))
  check state "block map key: trailing colon quotes"
    (dumpRoundTrips (.mapping .block #[(.plainScalar "abc:", .plainScalar "v")]))

/-! ## Expanded tag URI regressions (issue #369)

`contentEq` deliberately ignores tags. These cases additionally compare every
stored tag and the resolved Core value, so loss of type metadata cannot pass
merely because scalar text survived. Style and anchor presentation are not part
of this comparison. The parser has already expanded declared tag handles.
-/

def sameTags : YamlValue → YamlValue → Bool
  | .scalar a, .scalar b => a.tag == b.tag
  | .sequence _ as ta _, .sequence _ bs tb _ =>
    ta == tb && as.size == bs.size && listTags as.toList bs.toList
  | .mapping _ as ta _, .mapping _ bs tb _ =>
    ta == tb && as.size == bs.size && pairTags as.toList bs.toList
  | .alias a, .alias b => a == b
  | _, _ => false
where
  listTags : List YamlValue → List YamlValue → Bool
    | [], [] => true
    | a :: as, b :: bs => sameTags a b && listTags as bs
    | _, _ => false
  pairTags : List (YamlValue × YamlValue) → List (YamlValue × YamlValue) → Bool
    | [], [] => true
    | (ka, va) :: as, (kb, vb) :: bs =>
      sameTags ka kb && sameTags va vb && pairTags as bs
    | _, _ => false

def taggedRoundTrips (input : String) (cfg : DumpConfig) : Bool :=
  match parseYamlSingle input with
  | .error _ => false
  | .ok before =>
    match parseYamlSingle (dump before cfg) with
    | .error _ => false
    | .ok after => contentEq before after && sameTags before after &&
        Schema.resolve before == Schema.resolve after

def testExpandedTags (state : IO.Ref TestCollector) : IO Unit := do
  setCategory state "Expanded tags: content, stored tags and resolved value"
  let cases := #[
    ("verbatim string", "!<tag:yaml.org,2002:str> true"),
    ("custom URI", "!<tag:example.com,2000:widget> bar"),
    ("HTTP URI", "!<https://example.com/types/widget> bar"),
    ("relative URI", "!<widget> bar"),
    ("declared handle", "%TAG !e! tag:example.com,2000:\n---\n!e!foo bar"),
    ("declared primary", "%TAG ! tag:example.com,2000:\n---\n!foo bar"),
    ("declared secondary", "%TAG !! tag:example.com,2000:\n---\n!!foo bar"),
    ("flow sequence", "!<tag:yaml.org,2002:seq> [a, b]"),
    ("block sequence", "!<tag:yaml.org,2002:seq>\n- a\n- b"),
    ("flow mapping", "!<tag:yaml.org,2002:map> {k: v}"),
    ("block mapping", "!<tag:yaml.org,2002:map>\nk: v"),
    ("empty sequence", "!<tag:yaml.org,2002:seq> []"),
    ("empty mapping", "!<tag:yaml.org,2002:map> {}"),
    ("nested scalar", "{k: !<tag:example.com,2000:widget> bar}"),
    ("sequence element", "[!<tag:example.com,2000:widget> bar]"),
    ("mapping key", "{!<tag:example.com,2000:widget> k: v}"),
    ("nested collection", "[!<tag:yaml.org,2002:seq> [a, b]]"),
    ("local URI with bang", "!<!foo!bar> bar"),
    ("local URI with comma", "!<!foo,bar> bar"),
    ("URI with flow punctuation", "!<tag:example.com,2000:[a,b]> bar"),
    ("literal percent escape", "!<tag:example.com,2000:50%25> bar"),
    ("shorthand control", "!!str true"),
    ("local control", "!foo bar"),
    ("verbatim local control", "!<!foo> bar"),
    ("non-specific control", "! true"),
    ("untagged control", "{k: [a, b]}")]
  let configs : Array (String × DumpConfig) := #[
    ("default", {}),
    ("keep core tags", { plainCoreScalars := false }),
    ("flow", { defaultStyle := .flow }),
    ("double quoted", { scalarStyle := .doubleQuoted }),
    ("preserve style", { scalarStyle := .preserve, allowReservedPlain := true })]
  for (configName, cfg) in configs do
    for (name, input) in cases do
      checkM state s!"{configName}: {name}" (taggedRoundTrips input cfg) input
  -- Explicit URI tags survive the default writer and the opt-out setting.
  -- Redundant shorthand Core tags retain their existing elision behavior.
  check state "expanded int: explicit tag retained when requested"
    (taggedRoundTrips "!<tag:yaml.org,2002:int> 5" { plainCoreScalars := false })
  check state "expanded int: default policy retains explicit tag and resolved value"
    (match parseYamlSingle "!<tag:yaml.org,2002:int> 5" with
     | .error _ => false
     | .ok before => dump before == "!<tag:yaml.org,2002:int> 5" &&
       match parseYamlSingle (dump before) with
       | .error _ => false
       | .ok after => Schema.resolve before == Schema.resolve after)

/-- Collect all dump round-trip test results. -/
def collectTests : IO VerifiedSuiteResult := do
  let state ← IO.mkRef ({} : TestCollector)
  testStructural state
  testContentAnalysis state
  testStylePreservation state
  testDumpRoundTrip state
  testDocumentDump state
  testFlowContextEdgeCases state
  testExpandedTags state
  let results ← finish state
  return {
    name := "dumproundtrip"
    label := "Dump Round-Trip Tests"
    sourceFile := "Tests/DumpRoundTrip.lean"
    tests := results
  }

end Tests.DumpRoundTrip

end Blanket
