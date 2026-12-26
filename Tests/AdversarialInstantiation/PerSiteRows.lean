module

public import Tests.TraceEnum.PerSite
public meta import Tests.TraceEnum.PerSite

/-!
# Item 944 — the per-site route's rows, pinned

Rows only.  The reading `scansweep --per-site-at` / `--per-site N ALPHABET 0` prints (`P944.perSiteRows`), line for
line: on the directed inputs as a `#guard`, on one generated population (137,257 inputs) as a row the adversarial
runner checks natively.  Three larger populations (299,593 to 597,871 inputs) are read by the executable only and are
not pinned: every later item pays the runner's time, and these rows pin a price.  `Cursor` is read by `P868B.cursorB`, `Owed` by `P868B.owedB`, a
trace's existence by `Tests.TraceEnum.traces`, a double-quoted reading by `sDoubleQuoted`: searches over the
grammar's mirror, none proved against its `Prop`.

What the rows say, and no more: no constructor of 2, 3, 4, 5, 6, 14, 20, 23 is raised at a `"` dispatch from a state
on the cursor twin, member or not; every member's landing on `"` is on the cursor twin and read; no state is on the
cursor twin and off the whole twin; the cursor twin is lost at member steps of the `anchor` and `plain` arms (item
941's refuters), so `HereLeaf .anchor` and `HereLeaf .plain` are false by the twin as stated.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P944
open _root_.P944

/-- the directed rows: 150 inputs, witnesses printed up to 6 -/
def expectedDirected : List String :=
  ["inputs 150, members 117",
   "seed: member on 117 off 0 []; non-member on 1 off 32",
   "states: member 706, off the cursor twin 6 [\"a\\n...\\n&x |\\n b\", \"[a # c\\n]\", \"{a: b # c\\n}\", \"[a # c\\n, \\\"b\\\"]\", \"{a: b # c\\n, \\\"c\\\": d}\", \"a\\n...\\n&x |\\n b\\n...\\n\\\"c\\\"\"], on it and off the whole twin 0 []; non-member 86, on the cursor twin 9",
   "  `\"` landings, member, cursor on: 40, read by the mirror 40, raising 0 []",
   "  `\"` landings, member, cursor off: 0, read by the mirror 0, raising 0 []",
   "  `\"` landings, non-member, cursor on: 0, read by the mirror 0, raising 0 []",
   "  `\"` landings, non-member, cursor off: 27, read by the mirror 3, raising 27 []",
   "  2: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 1; refusals on `\"` 1, on `'` 1, elsewhere 0, members 0 [\"'a\"]",
   "  3: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 2; refusals on `\"` 2, on `'` 0, elsewhere 0, members 0 []",
   "  4: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 16; refusals on `\"` 16, on `'` 0, elsewhere 0, members 0 []",
   "  5: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 2; refusals on `\"` 2, on `'` 0, elsewhere 0, members 0 []",
   "  6: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 2; refusals on `\"` 2, on `'` 0, elsewhere 0, members 0 []",
   "  14: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 1; refusals on `\"` 1, on `'` 1, elsewhere 0, members 0 [\"'a\\n---\\n'\"]",
   "  20: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 1; refusals on `\"` 1, on `'` 1, elsewhere 0, members 0 [\"a:\\n 'b\\nc'\"]",
   "  23: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 1; refusals on `\"` 1, on `'` 1, elsewhere 0, members 0 [\"'\\x01'\"]",
   "  raised with the cursor twin on: []",
   "  docStart: member steps from the whole twin, cursor kept 21 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 2 []",
   "  docEnd: member steps from the whole twin, cursor kept 11 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 1 []",
   "  directive: member steps from the whole twin, cursor kept 16 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 1 []",
   "  seqStart: member steps from the whole twin, cursor kept 56 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 11 []",
   "  seqEnd: member steps from the whole twin, cursor kept 55 lost 0; from the cursor twin only, kept 0 lost 0; from off it 1; in front of a member's `\"` landing 1 []",
   "  mapStart: member steps from the whole twin, cursor kept 25 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 10 []",
   "  mapEnd: member steps from the whole twin, cursor kept 24 lost 0; from the cursor twin only, kept 0 lost 0; from off it 1; in front of a member's `\"` landing 1 []",
   "  flowEntry: member steps from the whole twin, cursor kept 21 lost 0; from the cursor twin only, kept 0 lost 0; from off it 2; in front of a member's `\"` landing 8 []",
   "  blockEntry: member steps from the whole twin, cursor kept 19 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 3 []",
   "  key: member steps from the whole twin, cursor kept 39 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 5 []",
   "  value: member steps from the whole twin, cursor kept 69 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 8 []",
   "  anchor: member steps from the whole twin, cursor kept 13 lost 2; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 3 [\"a\\n...\\n&x |\\n b\", \"a\\n...\\n&x |\\n b\\n...\\n\\\"c\\\"\"]",
   "  alias: member steps from the whole twin, cursor kept 8 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 1 []",
   "  tag: member steps from the whole twin, cursor kept 9 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 1 []",
   "  blockScalar: member steps from the whole twin, cursor kept 6 lost 0; from the cursor twin only, kept 0 lost 0; from off it 2; in front of a member's `\"` landing 1 []",
   "  doubleQuoted: member steps from the whole twin, cursor kept 40 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 5 []",
   "  singleQuoted: member steps from the whole twin, cursor kept 7 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 1 []",
   "  plain: member steps from the whole twin, cursor kept 138 lost 4; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 10 [\"[a # c\\n]\", \"{a: b # c\\n}\", \"[a # c\\n, \\\"b\\\"]\", \"{a: b # c\\n, \\\"c\\\": d}\"]",
   "arms in front of a member's `\"` landing: 18 of 18"]
#guard perSiteRows perSiteDirected 6 == expectedDirected

/-- every string of length ≤ 6 over `['a', '"', '.', '&', '|', '\n', ' ']`, no witness printed -/
def expectedD : List String :=
  ["inputs 137257, members 77999",
   "seed: member on 77999 off 0 []; non-member on 0 off 59258",
   "states: member 160800, off the cursor twin 0 [], on it and off the whole twin 0 []; non-member 65335, on the cursor twin 1300",
   "  `\"` landings, member, cursor on: 3593, read by the mirror 3593, raising 0 []",
   "  `\"` landings, member, cursor off: 0, read by the mirror 0, raising 0 []",
   "  `\"` landings, non-member, cursor on: 0, read by the mirror 0, raising 0 []",
   "  `\"` landings, non-member, cursor off: 25938, read by the mirror 10124, raising 24779 []",
   "  2: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 15803; refusals on `\"` 15595, on `'` 0, elsewhere 0, members 0 []",
   "  3: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 0; refusals on `\"` 0, on `'` 0, elsewhere 0, members 0 []",
   "  4: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 0; refusals on `\"` 0, on `'` 0, elsewhere 0, members 0 []",
   "  5: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 0; refusals on `\"` 0, on `'` 0, elsewhere 0, members 0 []",
   "  6: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 0; refusals on `\"` 0, on `'` 0, elsewhere 0, members 0 []",
   "  14: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 11; refusals on `\"` 11, on `'` 0, elsewhere 0, members 0 []",
   "  20: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 0; refusals on `\"` 0, on `'` 0, elsewhere 0, members 0 []",
   "  23: raised at a `\"` dispatch, cursor on at a member 0, at a non-member 0, cursor off 0; refusals on `\"` 0, on `'` 0, elsewhere 0, members 0 []",
   "  raised with the cursor twin on: []",
   "  docStart: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  docEnd: member steps from the whole twin, cursor kept 106 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 1 []",
   "  directive: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  seqStart: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  seqEnd: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  mapStart: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  mapEnd: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  flowEntry: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  blockEntry: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  key: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  value: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  anchor: member steps from the whole twin, cursor kept 15110 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 180 []",
   "  alias: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  tag: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  blockScalar: member steps from the whole twin, cursor kept 5543 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  doubleQuoted: member steps from the whole twin, cursor kept 3593 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  singleQuoted: member steps from the whole twin, cursor kept 0 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "  plain: member steps from the whole twin, cursor kept 58449 lost 0; from the cursor twin only, kept 0 lost 0; from off it 0; in front of a member's `\"` landing 0 []",
   "arms in front of a member's `\"` landing: 2 of 18"]
def rowD : Bool := perSiteRows (perSitePop 6 ['a', '"', '.', '&', '|', '\n', ' ']) 0 == expectedD

/-- Where constructor 20 raises away from a quote, on three directed non-members: in `collectPlainScalarLoop`. -/
def plainDirected : List String := [": [a\n", ":\n[\\\n", "a: [a\n]"]

#guard plainRaise plainDirected ==
  "refusals of 20 away from a quote: 3, members 0, on a plain scalar's first character 3, raised by `collectPlainScalarLoop` as `underIndentedScalar .plain` 3"

/-- The same over every string of length ≤ 6 over the alphabet below: all 92 refusals of 20 that are not at a quote. -/
def rowPlainA : Bool := plainRaise (perSitePop 6 ['a', '"', '\\', ' ', '\n', '[', ',', ']', ':']) ==
  "refusals of 20 away from a quote: 92, members 0, on a plain scalar's first character 92, raised by `collectPlainScalarLoop` as `underIndentedScalar .plain` 92"

end Tests.AdversarialInstantiation.P944
