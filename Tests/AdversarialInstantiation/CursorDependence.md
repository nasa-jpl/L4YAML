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
