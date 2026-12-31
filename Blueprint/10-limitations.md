# Limitations — where L4YAML's language deviates from YAML 1.2.2

The one list of inputs on which the surface grammar (`ExactSurfaceLanguage`) and the scanner
**agree with each other** and **both deviate from YAML 1.2.2**.  Such a deviation is not repaired
while `parse_iff_grammar` is being closed (owner's rule, 2026-12-23): it is recorded here and
revisited after the proof.  A disagreement between grammar and scanner is not a limitation: it is
repaired, on the cheaper side, with no accepted input refused.

A row needs: the input, the YAML 1.2.2 production and what it says, what both sides do, the
pin that shows both (a Lean membership or non-membership proof and a scan reading), and the
closure-log item that recorded it (`lake run docs-nav -- item N`).

"Grammar" is the one `parse_iff_grammar` names: `ExactSurfaceLanguage input := ∃ ev, TraceOf input ev`
(`Proofs/Serialization/TraceOf/Converse.lean`), the trace grammar generated from `Surface/*`.  Rows 2
to 6 narrow it by premises the surface grammar (`Surface/Basic.lean`, `Surface/Flow.lean`, …) does
not carry: `traceOnly` in `Scripts/TraceOf/Gen.lean` is their list.  Row 7 narrows `TLYamlStream`'s
constructors.  In rows 2 to 7 both sides are **narrower** than YAML 1.2.2 (the owner's choice of
2026-12-15, item 673's mandate: language side now, the scanner widened after the theorem closes); in
rows 1 and 8 both are **wider**.

Production numbers are YAML 1.2.2's own, as the library's docstrings use them;
`L4YAML/YAML_PRODUCTIONS.md` numbers some productions differently (`ns-tag-prefix` is `[91]` there).

## Deviations of the language

| # | Input | YAML 1.2.2 | Grammar and scanner | Pin | Item |
|---|---|---|---|---|---|
| 1 | `%TAG !⏎---` (also `%TAG !!⏎---`, `%TAG !e!⏎---`): a `%TAG` directive with an empty prefix | `[93] ns-tag-prefix ::= c-ns-local-tag-prefix \| ns-global-tag-prefix`, both non-empty: not YAML | Both accept: `SLDirective.tag`'s prefix run is a `GStar` (maximal since item 890, possibly empty); `collectTagPrefixLoop` may collect nothing. | `Tests.AdversarialInstantiation.P890.emptyPrefix_member` (member, proved) and the scan reading beside it; `P273.g2` | 890 |
| 2 | `⇥a`: a tab-led line in front of a plain or block scalar at the stream level, no block open | §6.1 and `[66] s-separate-in-line`: the tab is separation, not indentation, so the input is YAML | Both refuse: the scanner with `tabInIndentation`; the trace grammar's document-level nodes carry `TopTabOk` (`TraceOf/Leaves.lean`, a declared deviation in its docstring). | `P690.tab_not_member` (`¬ ExactSurfaceLanguage "\ta"`, proved) and `P690.iffAt` (the refusal, `native_decide`).  One input: the general statement is not proved. | 686, 690 |
| 3 | `?⇥a`: a tab directly behind a block `?` | `[190] c-l-block-map-explicit-key`, `[80] s-separate`: a tab separates | Both refuse: `scanKey` refuses the tab outside flow; `SBlockMapEntry.explicit` / `explicitEmpty` carry `BlockQuestionAt` (`NoTabAt`). | `P695.keyTab_not_member` (proved) and `P695.iffAt`.  One input. | 692, 695 |
| 4 | `? a⏎:⇥b`: a tab directly behind an explicit block `:` at the mapping's column | `[191] l-block-map-explicit-value`: a tab separates | Both refuse: `SBlockMapEntry.explicit` carries `BlockExplicitValueAt` (`NoTabAt`).  `a:⇥b` is accepted by the parser (`Tests/AdversarialGrammarTests.lean`, `mustParse`). | `P704.explicitColonTab_not_member` (proved) and `P704.iffAt`.  One input; `? a⏎␠:⇥b` and `- ? a⏎␠␠:⇥b` are refused and not proved non-members (item 704's "Not done"). | 697, 704 |
| 5 | `: b⏎:⇥c` (also `a: b⏎:⇥c`): a later entry on an empty key whose `:` is followed by a tab | `[192]`–`[195]`: a tab separates behind any `:` | Both refuse: `SBlockMapEntries.cons` carries `LaterColonAt`, `SCompactMapTail.cons` carries `LaterColonOk`. | `P703.laterColonTab_not_member` (proved) and `P703.iffAt`.  One input. | 701, 703 |
| 6 | `- \|⏎⇥`, `\|⏎ a⏎⇥`: a tab-led line behind a block scalar's content | `[78] l-comment`: the tab-led line is a comment line | Both refuse: the scanner's block-scalar loop stops there and refuses; `blockLiteral` / `blockFolded` carry `BlockScalarEnd` (the scanner's stop `blockScalarStop`, then comments). | `P800` (`g1`–`g3` and an `example : ¬ BlockScalarStopAt ⟨['\t'], 0⟩`): guards on the premise and on the scan's reading.  No non-membership lemma for a whole input. | 800 |
| 7 | `\uFEFF\uFEFFa`, `a⏎...⏎\uFEFFb`, `# c⏎\uFEFFa`: a byte order mark anywhere but the stream's first character | `[202] l-document-prefix`, `[211] l-yaml-stream`, §5.2: a mark may start every document | Both refuse: the scanner consumes one mark at offset 0 and answers `unexpectedChar` elsewhere; `TLYamlStream.single` takes one `[202]`, the other two constructors `l-comment*` (docstring of `TLYamlStream`, `TraceOf/Document.lean`). | `P708.twoBoms_not_member` (proved) and its `iffAt`; `P707.g2` (ten refused rows), `P707.member_oneBom` (`\uFEFFa` a member). | 707, 708 |
| 8 | `# ␁⏎a`, `%FOO ␁⏎---⏎a`: a non-printable character (or a byte order mark) in comment text or behind a directive | `[75] c-nb-comment-text ::= "#" nb-char*`, `[27] nb-char`: printable characters only | Both accept: `isCommentTextChar` (`Surface/Basic.lean`) is "any non-break character", by its docstring deliberately looser than `[27]`; the scanner strips the text. | The docstring of `isCommentTextChar` and DOCS.md § Other open items ("`nb-char` [27] still spec-loose", fixed 2026-08-01 except here: "documented deviation").  No guard names the input: a definition and prose only; the two inputs were read once in a scratch file (`parseYaml` accepts). | none |

## Restrictions outside `parse_iff_grammar`

These narrow what an entry point accepts without touching the language above: `parseYaml`, the
function the theorem names, applies none of them.

| # | Restriction | YAML 1.2.2 | Where | Evidence | Item |
|---|---|---|---|---|---|
| R1 | Resource limits: alias depth and expansions, resolved nodes, nesting depth, sequence and mapping sizes, scalar bytes, documents, anchors, input bytes | The specification sets no such bound | `parseYamlSafe` and its two siblings (`L4YAML/Config/Limits.lean`), by `ParserLimits`; default on, `ParserLimits.unlimited` turns them off. | The definitions, README § "Safe parsing restrictions", `Tests/LimitTests.lean`.  No Lean lemma; the validators include `partial def`s. | none |
| R2 | Tag policy: language-specific tags (`!!python/*`, …) refused by default, non-core-schema tags by `TagPolicy.coreSchemaOnly`, custom `%TAG` handles by `rejectCustomHandles` | §6.9.1: any tag is syntactically valid | `validateTag`, `validateDirectives` (`L4YAML/Config/Limits.lean`). | The definitions and the README table.  Prose and definitions only. | none |
| R3 | Input is a Lean `String` (Unicode scalar values): no UTF-16 / UTF-32 stream, no encoding detection | §5.2 character encodings | The signature of `parseYaml`; `[2] nb-json` is marked out of scope in `L4YAML/YAML_PRODUCTIONS.md`. | The signature and that row.  Prose only. | none |

## Unconfirmed

Candidates the sweep of 2026-12-23 found and could not pin on the tree.  Each reading below was taken
once, in a scratch file outside the tree (`parseYaml` only; the grammar's side was not read), so each
is a search, not a row.

- **Implicit key longer than 1024 characters.**  `[154]`, `[155]` bound an implicit key at 1024
  characters.  `parseYaml` accepted a 1100-character key in block and in flow.  The scanner has no
  error constructor for it; `SimpleKeyState`'s docstring (`L4YAML/Scanner/State.lean`) and `Tests/AdversarialGrammarTests.lean`'s
  table state the bound, and no test exercises it (`example-7.22` is refused for its multi-line key).
- **`%YAML` with a major version above 1.**  §6.8.1: a higher major version should be rejected.
  `parseYaml` accepted `%YAML 2.0⏎---⏎a`.  (`%YAML 1.3` accepted is the specification's own
  example 6.14, pinned by the suite guard `BEC7`: not a deviation.)
- **Duplicate mapping keys.**  §3.2.1.1: keys are unique.  `parseYaml` accepted `a: 1⏎a: 2` and
  `{a: 1, a: 2}`.  Uniqueness is a property of the representation graph, not of the productions, so
  this may not be a deviation of the language at all; `L4YAML/Config/LoadConfig.lean` has a
  duplicate-key policy for the loading layer.
- **Surrogate escapes** (`"\uD800"`): refused by both scanners since 2026-08-11 (DOCS.md §
  "Surrogate hex escapes decoded to NUL").  `[59] ns-esc-16-bit` is four hex digits with no
  exclusion; whether the refusal is a deviation or the specification's intent (a surrogate is not a
  character) was not decided, and the grammar's side was not read.
- **Two tags on one node in block context** (`!t !u a`).  `[96] c-ns-properties` allows one tag and
  one anchor.  `parseYaml` refused it and `&a &b c`: conforming on this reading, kept here because no
  pin on the tree was found that names the two inputs.

Swept and found conforming (no row): the tab refusals of `Tests/Guards/Proofs/Scanner*Tab*.lean`
(`[63] s-indent` is spaces), the second `%YAML` and the second `%TAG` for one handle (§6.8.1,
§6.8.2; `P677.twoYaml_not_member`), `%TAG` with no handle (`[89]`; `P273.emptyTag_not_member`),
`&a⏎&b` and `&a⏎*a` (`P265`), `&x [*x]` accepted (step 5a(iv), item 280), and `%TAG !  #c⏎---` (item 890).

