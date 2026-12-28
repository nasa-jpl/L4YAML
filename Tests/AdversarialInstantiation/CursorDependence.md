# Cursor dependence probe: predictions, written before the first run

An experiment by search, not a proof.  The question: of what is the part of the scanner state that
`OwedStatement.Cursor` reads a function: the tokens, the consumed input, or neither?

Instrument: `lake -d suite exe cursordependence` (`Tests/AdversarialInstantiation/CursorDependence*.lean`).
It walks every reached state of every input of the populations, groups the states by a key, and counts the
groups in which a field takes more than one value.  Grouping is across inputs.  A count of 0 is evidence on
the populations read, never a proof.

## Keys

| key | what |
|---|---|
| K0 | nothing (negative control: one group) |
| K1 | the emitted tokens' values |
| K2 | the tokens with `pos` and `endPos` |
| K3 | the consumed input prefix (characters in front of `offset`) |
| K4 | K2 and `offset` |
| K5 | K3 and one character of lookahead |
| K9 | the whole input and the number of tokens (positive control: one state per group) |

Further keys are added after the first run where a witness suggests one; they are scored as "not predicted".

## Fields

Raw projections of the state: `offset`, `line`, `col`, `flowLevel`, `flowStack`, `indents`, token values,
token positions, `simpleKey.possible`, `simpleKey.pos.line`, `simpleKey.pos.col`.  The build census decides
the final list (item 1 of the mandate); a field it adds is scored as "not predicted".

Readings, the library constants the statement applies to those projections and the input: `levelsOf`,
`topWidth`, `parkOf`, `propsOf … isEmpty`, `keyOk`, the key column under `keyOk`, the blank test on
`charBefore`, the first character behind the blanks (`next`), `explicitKey` at the top width, `explicitOpen`
per level, `(flowStart s).col`, `jsonLast`, `flowExplicitOpen`, the last real token, `Pending`, the view of
`rewind i s`, and `surf i s`.

## Predictions

Numbers are counts of colliding groups; ">0" predicts at least one, "0" none.  Members and non-members alike
unless said.

* P1 controls: K0 collides on every field that is not constant; K9 collides on none.
* P2 position: `offset`, `line`, `col` collide under K1; 0 under K3, K4, K5 (`cursor_of_prefix`).  Under K2
  `offset` collides, in few groups (a token's `endPos` is not always the cursor).
* P3 stacks: `flowLevel`, `flowStack` 0 under every key K1..K5 (`FlowReplay`).  `indents` >0 under K1 (the
  columns are positions), 0 under K2..K5 (`IndentReplay`).
* P4 tokens are a function of the consumed prefix: token values and positions 0 under K3 and K5.  This is
  the prediction I am least sure of: an arm that decides by lookahead without consuming it would refute it.
* P5 simple key: `simpleKey.possible`, `.pos.line`, `.pos.col`, `keyOk` and the key column: >0 under K1,
  0 under K2, K3, K4, K5.
* P6 token-only readings: `parkOf`, `propsOf … isEmpty`, the last real token, `Pending`, `jsonLast` are 0
  under K1 (`jsonLast` reads a character, but the scalar's style is in the token).  `levelsOf`, `topWidth`,
  `(flowStart s).col` >0 under K1, 0 under K2..K5.
* P7 readings of a consumed character: `explicitKey`, `explicitOpen`, `flowExplicitOpen` 0 under K2..K5,
  >0 under K1 (the column is a position).  The blank test 0 under K3, K5; >0 under K1; >0 under K2 and K4
  is not excluded, I predict 0 under K4 and >0 under K2.
* P8 lookahead: `next` >0 under K1..K4; >0 under K5 too (the blanks in front of it are not bounded by one
  character).  `surf` >0 under every key but K9: it is the unread input.
* P9 `rewind`'s view: 0 under K3 and K5, >0 under K1; under K2 and K4 0.
* P10 membership: no cell is 0 on members and >0 on non-members or the reverse, except by thin population.
* P11 overall answer: every field but `next` and `surf` is a function of the consumed prefix (K3); the
  token-with-position key K2 determines all of them but `offset`, `line`, `col` and the blank test; token
  values alone (K1) determine only the flow stack and the token-only readings.

Addition A (redundant fields, all of `ScannerState`).  P12: every field but `input` is a function of the
other fields on the reached states; `input` is not (two inputs that differ behind the cursor).  `inputEnd` is
a function of `input`; `line`, `col` of `input`, `offset`; `flowLevel` of `flowStack`; `flowStack`, `indents`
of `tokens`.  I do not predict the subsets of the other fields.

Addition B (read/write, 18 arms).  A step is `scanNextToken`, preprocessing included.  P13 writes: every arm
writes `offset`, `col`, `tokens`; no arm writes `input` or `inputEnd`.  P14 reads on reached pairs: the cells
are empty, because two reached pre-states that agree on every field but one are the same state or differ in
`input` only; so a read is shown on reached states for `input` at most.  A second table mutates one field of
a reached pre-state (unreached states, named as such) to show reads; P15: there `offset`, `input`, `inputEnd`,
`flowLevel`, `indents`, `tokens` are read by every arm that is reached.

# Results (after the runs)

Raw output, both readings byte-identical: `CursorDependence.out.txt` (`lake -d suite exe cursordependence all`).
The main table was read four times (two `main` runs, two `all` runs), the tables A and B twice.

Population: 1,627,364 distinct inputs (453,479 members, 1,173,885 non-members), 8,512,309 reached states
(2,253,344 on members, 6,258,965 on non-members), 6,884,945 steps.  Per population, in the output's header.
All 18 arms are reached.  Zero collisions is evidence on these inputs, not a proof.

## What the statement reads (by build)

`#cursor_reads` in `CursorDependenceView.lean` walks the bodies of `Cursor` and what it calls and lists the
projections: of `ScannerState`, `offset`, `line`, `col`, `flowLevel`, `flowStack`, `indents`, `tokens`,
`simpleKey` (8 of 25 fields); below them `SimpleKeyState.{pos, possible}`, `Positioned.{pos, val}`,
`YamlPos.{col, line, offset}`, `IndentEntry.{column, isSequence}`.  It reads the input as well (`surf`,
`charBefore`).  `#cursor_view_check` fails the build if `view` projects a different set.

## Main table (all states; groups in which the field takes more than one value)

| field | K1 values | K2 tokens+pos | K3 prefix | K4 K2+offset | K5 K3+1 char | lemma |
|---|---|---|---|---|---|---|
| `flowLevel`, `flowStack` | 0 | 0 | 0 | 0 | 0 | `flowReplay_of_prefix` |
| `propsOf … isEmpty`, `jsonLast` | 0 | 0 | 0 | 0 | 0 | by definition of the tokens (and `charBefore` of a token's end) |
| token values, `parkOf`, last real token, `Pending` | 0 | 0 | 1170 (1169) | 0 | 0 | by definition of the tokens |
| `simpleKey.possible` | 0 | 0 | 1083 | 0 | 0 | none found |
| level tails (`explicitOpen`) | 0 | 0 | 393 | 0 | 0 | none found |
| `flowExplicitOpen` | 0 | 0 | 86 | 0 | 0 | none found |
| `indents`, `levelsOf` | 3247 | 0 | 391 | 0 | 0 | `indentReplay_of_prefix` |
| `topWidth` | 3247 | 0 | 90 | 0 | 0 | `indentReplay_of_prefix` |
| token positions | 36161 | 0 | 589 | 0 | 0 | trivially |
| `simpleKey.pos.line` / `.col` | 14786 / 15659 | 0 | 438 / 641 | 0 | 0 | none found |
| `explicitKey` at the top width | 1091 | 0 | 16 | 0 | 0 | none found |
| `(flowStart s).col` | 1956 | 0 | 0 | 0 | 0 | trivially of the tokens |
| `offset` | 37601 | 15647 | 0 | 0 | 0 | the prefix's length |
| `line` | 32657 | 15092 | 0 | 16649 | 0 | `cursor_of_prefix` |
| `col` | 36792 | 25822 | 0 | 17522 | 0 | `cursor_of_prefix` |
| blank before the cursor | 6978 | 10762 | 0 | 2453 | 0 | by definition of the prefix |
| `keyOk` | 13935 | 13680 | 1075 | 15145 | 0 | none |
| `rewind`'s view less `surf` | 25033 | 1889 | 1169 | 1906 | 0 | none |
| `next` (first character behind the blanks) | 36986 | 72762 | 100989 | 80838 | 23732 | not a function of any key but the input |
| `surf` | 60867 | 99764 | 115879 | 108488 | 93028 | the unread input |

Further keys, added after the first run (not predicted): K6, K11 = prefix and 2, 3 characters ahead; K7 =
prefix and the rest of the line; K8 = K2 and K3; K10 = token values with `pos` only; K12 = the input and
`offset`.  Under K12 every field has 0 collisions, `surf` included.  Under K8 every field but `next` and
`surf` has 0.  K10 reads as K2 in every cell.  `next` has 9802 under K6, 1210 under K11, 31024 under K7 (blank
lines).  Members and non-members have the same pattern of zero and non-zero cells in K1..K5.

## Witnesses (smallest pair found; all of them in the output)

* tokens are not a function of the consumed prefix: `":"` and `"::"` at offset 1, tokens
  `[streamStart, blockMappingStart, key, value]` against `[streamStart, scalar ":"]` with the cursor at the same
  place.  The value arm decided on the character behind the cursor.  The same pair separates `indents`,
  `parkOf`, `keyOk`, `Pending`; `"? : a"` / `"? ::"` separates `explicitKey`; `"[? : "` / `"[? ::"`
  `flowExplicitOpen`.  One character of lookahead removes every such collision.
* `line` is not a function of the tokens, even with `offset`: `"a\na"` and `"a a"`, both
  `[streamStart, scalar "a a"]` at offset 3, `keyOk` false against true.
* the blank test under tokens: `"a"` (offset 1) and `"a "` (offset 2), the same tokens.
* widths under token values: `":"` and `" :"`.
* `rewind` under tokens: `" \na"` and `"\r\na"`, the same tokens, a different saved key line.

## Answer

* A function of the tokens (with positions): both stacks, `levelsOf`, `topWidth`, `parkOf`, `Pending`, the last
  real token, `propsOf`, `jsonLast`, `simpleKey`, `explicitKey`, `explicitOpen`, `flowExplicitOpen`,
  `flowStart`.  Of the token values alone: all of those that carry no column.
* A function of the consumed input only: `offset`, `line`, `col`, the blank test, and with them `keyOk`
  (it compares the saved key's line with the cursor's line) and `rewind`.
* Of neither alone: the tokens themselves are not a function of the consumed prefix; they are of the prefix
  and one character.  So the whole view less the unread input is a function of (tokens, prefix), or of
  (prefix, one character ahead); `next` and `surf` are the unread input.

## Predictions, scored

| | verdict | |
|---|---|---|
| P1 | HELD | K0 collides on all 31 columns, K9 on none |
| P2 | REFUTED in part | `line`, `col` collide under K4 (16649, 17522): the tokens and the offset do not fix the line. The rest held; "few" was 15647 |
| P3 | HELD | |
| P4 | REFUTED under K3 (1170 values, 589 positions), held under K5 | the doubt written down was the case |
| P5 | REFUTED | `possible` is 0 under K1; all three collide under K3; `keyOk` collides under K2, K3, K4 |
| P6 | HELD under K1, K2; the K3 cells follow P4 | |
| P7 | REFUTED in part | `explicitOpen` and `flowExplicitOpen` are 0 under K1; all three collide under K3; the blank test collides under K4 (2453) |
| P8 | HELD | |
| P9 | REFUTED | with `surf` it collides everywhere; less `surf`, 1169 under K3, 1889 under K2, 1906 under K4, 0 under K5 |
| P10 | HELD | |
| P11 | REFUTED | K3 does not determine the token-derived fields; K2 does not determine `keyOk` |
| P12 | HELD | the subsets are in table A |
| P13 | HELD | `col` is written by all arms but not by every step |
| P14 | HELD | pairs exist for `input` only |
| P15 | HELD | |

## A. Redundant fields (all 25, reached states)

Subset found by adding fields greedily and then dropping each one that is not needed: minimal, not proved
smallest.  The single-field table (25 x 25) is in the output.

| field | determined, 0 collisions, by |
|---|---|
| `input` | nothing: 126027 groups differ on `input` alone (`"a"` / `"\""` at state 0) |
| `inputEnd` | `input` |
| `offset` | `line`, `col`, `input` |
| `line`, `col` | `offset`, `input` |
| `tokens` | `line`, `col`, `input` |
| `simpleKey` | `tokens`, `input` (688 collisions on `tokens` alone) |
| `needIndentCheck` | `line`, `tokens` (644 on `tokens` alone) |
| `comments` | `input`, `offset` (3519 on `tokens` alone) |
| `indents`, `pendingKeys`, `flowLevel`, `flowStack`, `simpleKeyStack`, `simpleKeyAllowed`, `allowDirectives`, `seenYamlDirective`, `directivesPresent`, `documentEverStarted`, `explicitKeyLine`, `implicitValueLine`, `docStartLine`, `explicitKeyCol`, `explicitKeyStack`, `definedAnchors` | `tokens` |

Sixteen fields are functions of `tokens` alone here.  `flowLevel` is also a function of `flowStack`, of
`simpleKeyStack` and of `explicitKeyStack` singly.

## B. Read/write, 18 arms x 25 fields

B1 (write), B2 (read on reached pairs) and B3 (read by mutation) are in the output with counts.

* B1: 197 of 450 cells are empty (the list is printed).  No arm writes `input` or `inputEnd`; every arm writes
  `offset`, `line`, `col`, `tokens`, `simpleKey`, `needIndentCheck`.
* B2: on reached states the question has an answer for `input` only.  For the other 24 fields no two reached
  pre-states agree on every other field and differ on that one (table A says why), so those 432 cells are
  empty: the reached states cannot show a read.  For `input` 17 arms have pairs and an outcome that differs;
  `singleQuoted` has no pair.
* B3 changes one field of a reached pre-state, to states no scan need reach; it is not evidence about reached
  steps.  No cell is untried; in 169 cells no mutant changed the outcome (printed): `documentEverStarted`
  under all 18 arms, `seenYamlDirective` under every arm but `directive`, `simpleKeyStack` and
  `explicitKeyStack` under every arm but the four collection starts and ends, `flowStack` under 13 arms.
  The scanner panicked ("index out of bounds") on 142,490 mutants; Lean continues with a default value, and
  those mutants are counted as they came out.

## Not run, and limits

* Item 1015: no population of that number was found under `Tests/AdversarialInstantiation`; none was read.
* Values are compared by 62-bit hashes (keys and fields).  A printed witness is re-checked on the values
  themselves (none failed); a zero is not re-checked, so a zero could hide a hash coincidence.
* The subsets of table A are not proved smallest.
* The census of read projections walks definition bodies; it was not checked against a second method.
* No gate other than `lake -d suite build` (exit 0) was run; no `suiterunner`, no axiom census.
