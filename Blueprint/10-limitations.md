# Limitations — where L4YAML's language deviates from YAML 1.2.2

The one list of inputs on which the surface grammar (`ExactSurfaceLanguage`) and the scanner
**agree with each other** and **both deviate from YAML 1.2.2**.  Such a deviation is not repaired
while `parse_iff_grammar` is being closed (owner's rule, 2026-12-23): it is recorded here and
revisited after the proof.  A disagreement between grammar and scanner is not a limitation: it is
repaired, on the cheaper side, with no accepted input refused.

A row needs: the input, the YAML 1.2.2 production and what it says, what both sides do, the
pin that shows both (a Lean membership or non-membership proof and a scan reading), and the
closure-log item that recorded it (`lake run docs-nav -- item N`).

| # | Input | YAML 1.2.2 | Grammar and scanner | Pin | Item |
|---|---|---|---|---|---|
| 1 | `%TAG !⏎---` (also `%TAG !!⏎---`, `%TAG !e!⏎---`): a `%TAG` directive with an empty prefix | `[93] ns-tag-prefix ::= c-ns-local-tag-prefix \| ns-global-tag-prefix`, both non-empty: not YAML | Both accept: `SLDirective.tag`'s prefix run is a `GStar` (maximal since item 890, possibly empty); `collectTagPrefixLoop` may collect nothing. | `Tests.AdversarialInstantiation.P890.emptyPrefix_member` (member, proved) and the scan reading beside it; `P273.g2` | 890 |
