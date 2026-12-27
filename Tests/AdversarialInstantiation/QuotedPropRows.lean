module

public import Tests.AdversarialInstantiation.HeadPeelBareRows
public meta import Tests.AdversarialInstantiation.HeadPeelBareRows

/-!
# Item 965 — the quoted arms outside flow behind a property: rows (a price, no proof)

Rows for the candidate inputs of `Walk .prop .doubleQuoted` and `Walk .prop .singleQuoted`, at the quoted steps
outside flow behind a property, from a state on the cursor twin.  Searches over the grammar's mirror and the Bool
twin `P868B.cursorB`, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P965
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps sameOpen propFront)
open Tests.AdversarialInstantiation.P953 (front offLine)

/-- quoted texts per arm: one word, empty, a blank inside, across a line, a key's text inside; a `''` for the single -/
def quotes : Arm → List String
  | .alias => ["*x"]
  | .doubleQuoted => ["\"q\"", "\"\"", "\"a b\"", "\"a\n  b\"", "\"a: b\"", "\"a\\\"b\""]
  | _ => ["'q'", "''", "'a b'", "'a\n  b'", "'a: b'", "'a''b'"]

/-- Two properties across one to three lines in front of the arm's quoted text, outside flow: as a block key, a
block value, a sequence entry, behind `---` and `...`; the text bare, a key, or with a line behind. -/
def pop (a : Arm) : List String :=
  let pairs := [("&a", "!t"), ("!t", "&a"), ("&a", "&b")]
  let seps := [" ", "\n", "\n  ", " # c\n ", "\n\n  "]
  let tails := ["", " : c", ": c", "\n", " :\n c\n", " # c\nb: d"]
  let ctx := ["", "? ", "k: ", "k:\n ", "- ", "- - ", "---\n", "--- ", "z\n...\n", "- k: "]
  (quotes a).flatMap fun q => pairs.flatMap fun (p₁, p₂) => seps.flatMap fun s₁ => seps.flatMap fun s₂ =>
    tails.flatMap fun t => ctx.map fun c => c ++ p₁ ++ s₁ ++ p₂ ++ s₂ ++ q ++ t

/-- One property in front, the same contexts, breaks and tails. -/
def pop1 (a : Arm) : List String :=
  let seps := [" ", "  ", "\n", "\n  ", " # c\n ", "\n\n  "]
  let tails := ["", " : c", ": c", "\n", " :\n c\n", " # c\nb: d"]
  let ctx := ["", "? ", "k: ", "k:\n ", "- ", "- - ", "---\n", "--- ", "z\n...\n", "- k: "]
  (quotes a).flatMap fun q => ["&a", "!t", "!!str", "!"].flatMap fun p => seps.flatMap fun s₁ =>
    tails.flatMap fun t => ctx.map fun c => c ++ p ++ s₁ ++ q ++ t

/-- Two or three blanks between two properties or behind them, a key with a sibling line at each indent behind
(item 971's `- &x  !t k: v⏎   z: w` with the arm's text as the key). -/
def popBlanks (a : Arm) : List String :=
  let pairs := [("&x", "!t"), ("!t", "&x"), ("&x", "&y")]
  let gaps := [" ", "  ", "   "]
  let tails := [": v", " : v", ": v\n z: w", ": v\n  z: w", ": v\n   z: w", ": v\n    z: w", ": v\n     z: w",
    ": v\n      z: w", "", "\n   z: w"]
  let ctx := ["", "- ", "- - ", "k: ", "k:\n ", "? ", "--- ", "- k: "]
  (quotes a).flatMap fun q => pairs.flatMap fun (p₁, p₂) => gaps.flatMap fun g₁ => gaps.flatMap fun g₂ =>
    tails.flatMap fun t => ctx.map fun c => c ++ p₁ ++ g₁ ++ p₂ ++ g₂ ++ q ++ t

/-- Blanks before the property and behind it that differ in number, one property or two, a sibling line behind. -/
def popUneven (a : Arm) : List String :=
  let fronts := ["- ", "-  ", "-   ", "k: ", "k:  ", "- -  ", "?  ", "-  - "]
  let props := ["&x", "!t", "&x !t", "&x  !t", "!t   &x"]
  let gaps := [" ", "  ", "   "]
  let tails := [": v", ": v\n z: w", ": v\n  z: w", ": v\n   z: w", ": v\n    z: w", ": v\n     z: w", "", "\n   z: w"]
  (quotes a).flatMap fun q => fronts.flatMap fun f => props.flatMap fun p => gaps.flatMap fun g =>
    tails.map fun t => f ++ p ++ g ++ q ++ t

/-- Inside flow behind a property: item 973's `[&x k⏎ : w]` with the arm's text as `k`, and its variants. -/
def popFlow (a : Arm) : List String :=
  let opens := ["[", "{", "[ ", "[a, ", "{a: b, ", "[[", "- [", "k: [", "[? ", "{? "]
  let props := ["&x ", "!t ", "&x !t ", "&x\n ", "&x  ", "!t\n  &x "]
  let tails := ["", "\n : w", " : w", ": w", "\n: w", ":w", " # c\n : w", ", b", "\n, b", "\n  \n : w"]
  let closes := ["]", "}", "", "]]", " ]"]
  (quotes a).flatMap fun q => opens.flatMap fun o => props.flatMap fun p => tails.flatMap fun t =>
    closes.map fun c => o ++ p ++ q ++ t ++ c

/-- inside flow behind a property, per arm: member steps from the cursor twin, those losing it; the same at
non-members; then each pair again where the state in front is behind a `?` -/
def flowRow (a : Arm) (rows : List String) : List Nat := Id.run do
  let mut r : Array Nat := Array.replicate 8 0
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 2 else 0
    for (s, s') in (steps i).1 do
      if s.flowLevel != 0 && !(propsOf s).isEmpty && P868B.cursorB i s && armOf s == some a then
        let k := if L4YAML.Tests.Guards.OwedAliasRest.lastIs s (· == .key) then 4 else 0
        r := r.modify (k + off) (· + 1)
        if !P868B.cursorB i s' then r := r.modify (k + off + 1) (· + 1)
  return r.toList

/-- the first inputs (members `m` or not) with a step of the arm in flow behind a property that loses the twin -/
def flowLost (a : Arm) (rows : List String) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    s.flowLevel != 0 && !(propsOf s).isEmpty && P868B.cursorB i s && armOf s == some a && !P868B.cursorB i s').take n

/-- The candidates at one step: `[front, behind, open, cut, kept, node, key, saved, savedAt, savedSame, savedBy, twin, allowed]`.
`front`: `PropFront`.  `behind`: outside flow, no property, a finished node.  `open`: the `?` states kept.  `cut`:
the levels cut at the text's column.  `kept`: the levels unchanged.  `node`: a flow node read at the text with
comments behind stops at the cursor.  `key`: a key's scalar read at the text that blanks then a `:` follow stops at
the cursor.  `saved`, `savedAt`, `savedSame`: where such a key is read, a key is saved; at the text's column; at
the column saved in front.  `savedBy`: at the column saved in front where a property in front is on the text's
line, at the text's column where none is.  `twin`: the cursor twin behind.  `allowed`: a
simple key is allowed at the preprocessed state (`AliasPropAllowed`'s conclusion). -/
def propAt (i : String) (s s' : ScannerState) : List Bool :=
  let q := skipSep (surf i s)
  let e := surf i s'
  let nodes := (List.range (i.length + 2)).flatMap fun n => (Tests.TraceEnum.tFlowNode n .flowOut q).map (·.1)
  let keys := ((Tests.TraceEnum.tFlowNode 0 .blockKey q).map (·.1)).filter fun m =>
    (Tests.TraceEnum.gopt Tests.TraceEnum.sSepInLine m).any (·.chars.head? == some ':')
  [propFront i s,
   s'.flowLevel == 0 && (propsOf s').isEmpty && parkOf s' == .finished,
   sameOpen i s s',
   levelsOf s' == L4YAML.Proofs.StepFacts.cutLevels q.col (levelsOf s),
   levelsOf s' == levelsOf s,
   nodes.all fun m => m == e || (Tests.TraceEnum.sSLComments m).isEmpty,
   keys.all (· == e),
   keys.isEmpty || keyOk s',
   keys.isEmpty || (keyOk s' && s'.simpleKey.pos.col == q.col),
   keys.isEmpty || (keyOk s' && s'.simpleKey.pos.col == s.simpleKey.pos.col),
   keys.isEmpty || (keyOk s' && s'.simpleKey.pos.col ==
     if (propsOf s).any (·.pos.line == s'.line) then s.simpleKey.pos.col else q.col),
   P868B.cursorB i s',
   match scanNextToken_preprocess s with
   | .ok (some (p, _)) => p.simpleKeyAllowed
   | _ => true]

/-- per arm: steps and the failures of `propAt`'s thirteen at members, the same at non-members; then the member
steps with a property off the cursor's line in front, and those where a key is read -/
def row (a : Arm) (rows : List String) : List Nat := Id.run do
  let mut r : Array Nat := Array.replicate 30 0
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 14 else 0
    for (s, s') in (steps i).1 do
      if front s == 1 && P868B.cursorB i s && armOf s == some a then
        let bs := propAt i s s'
        r := r.modify off (· + 1)
        for (b, j) in bs.zipIdx do
          if !b then r := r.modify (off + 1 + j) (· + 1)
        if off == 0 then
          if offLine s then r := r.modify 28 (· + 1)
          let q := skipSep (surf i s)
          if ((Tests.TraceEnum.tFlowNode 0 .blockKey q).map (·.1)).any fun m =>
              (Tests.TraceEnum.gopt Tests.TraceEnum.sSepInLine m).any (·.chars.head? == some ':') then
            r := r.modify 29 (· + 1)
  return r.toList

/-- the first inputs (members `m` or not) with a step of the arm that fails `propAt`'s `j`th -/
def lost (a : Arm) (rows : List String) (j : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    front s == 1 && P868B.cursorB i s && armOf s == some a && !(propAt i s s').getD j true).take n

/-- every `k`th input -/
def nth (k : Nat) (l : List String) : List String := (l.zipIdx.filter (·.2 % k == 0)).map (·.1)

/-- the pinned part: every 40th of the two-property and one-property populations, every 20th of the blanks -/
def pinned (a : Arm) : List (List String) := [nth 40 (pop a), nth 40 (pop1 a), nth 20 (popBlanks a)]

/-- non-members at which the quoted step loses the cursor twin: two or three blanks in front of the text, the
sibling key between the property's column and the text's -/
def lostNon : List String :=
  ["- &x !t  \"q\": v\n   z: w", "- - !t  &x  \"q\": v\n     z: w", "- &x !t  'q': v\n   z: w"]

/-- members at which the key is saved at the property's column, then at the text's -/
def keyAt : List String := ["&a\n!t \"q\": c", "k: &a !t # c\n \"q\" : c", "&a\n!t 'q': c", "k: &a !t # c\n 'q' : c"]

def quoted : List Arm := [.doubleQuoted, .singleQuoted]

/-- `row` on `pinned`, per quoted arm: no failure but the two single shapes of the key's column and the key allowed -/
def expected : List (List (List Nat)) :=
  [[[322, 0, 0, 0, 0, 0, 0, 0, 0, 47, 80, 0, 0, 77, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 257, 172], [172,
   0, 0, 0, 0, 0, 0, 0, 0, 40, 40, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100], [180, 0, 0, 0, 0,
   0, 0, 0, 0, 180, 0, 0, 0, 180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180]], [[322, 0, 0, 0, 0, 0, 0, 0,
   0, 47, 80, 0, 0, 77, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 257, 172], [172, 0, 0, 0, 0, 0, 0, 0, 0, 40,
   40, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100], [180, 0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0, 0,
   180, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180]]]

def rowPinned : Bool := (quoted.map fun a => (pinned a).map (row a)) == expected

/-- each `lostNon`, per arm: non-member steps, those with the cursor twin lost behind -/
def rowLost : Bool := (lostNon.map fun i => quoted.map fun a => ((row a [i]).getD 14 9, (row a [i]).getD 26 9)) ==
  [[(1, 1), (0, 0)], [(1, 1), (0, 0)], [(0, 0), (1, 1)]]

/-- each `keyAt`, per arm: member steps, the failures of the text's column, of the column in front, of the split -/
def rowKey : Bool := (keyAt.map fun i => quoted.map fun a =>
    ((row a [i]).getD 0 9, (row a [i]).getD 9 9, (row a [i]).getD 10 9, (row a [i]).getD 11 9)) ==
  [[(1, 1, 0, 0), (0, 0, 0, 0)], [(1, 0, 1, 0), (0, 0, 0, 0)], [(0, 0, 0, 0), (1, 1, 0, 0)], [(0, 0, 0, 0), (1, 0, 1, 0)]]

/-- inside flow behind a property: item 973's `[&x k⏎ : w]` with the arm's text (no member, the twin lost), members -/
def flowAt : List String := ["[&x \"q\"\n : w]", "[&x 'q'\n : w]", "[&x \"q\" : w]", "{&x 'q': w}"]

def rowFlow : Bool := (flowAt.map fun i => quoted.map fun a => (flowRow a [i]).take 4) ==
  [[[0, 0, 1, 1], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 1, 1]], [[1, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [1, 0, 0, 0]]]

/-- one property, blanks before and behind it that differ: non-members losing the twin, then a member -/
def unevenAt : List String := ["-  &x \"q\": v\n  z: w", "- &x  \"q\": v\n   z: w", "- !t   'q': v\n    z: w", "-  &x \"q\": v\n   z: w"]

/-- each `unevenAt`, per arm: member steps, non-member steps, those with the cursor twin lost behind -/
def rowUneven : Bool := (unevenAt.map fun i => quoted.map fun a =>
    ((row a [i]).getD 0 9, (row a [i]).getD 14 9, (row a [i]).getD 26 9)) ==
  [[(0, 1, 1), (0, 0, 0)], [(0, 1, 1), (0, 0, 0)], [(0, 0, 0), (0, 1, 1)], [(1, 0, 0), (0, 0, 0)]]

#guard rowPinned
#guard rowLost
#guard rowKey
#guard rowFlow
#guard rowUneven

open Tests

/-- item 962's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P962.collect
  let state ← IO.mkRef ({ category := "P965" } : Tests.TestCollector)
  check state "P965 P the quoted arms outside flow behind a property, every 40th of the two-property and one-property populations and every 20th of the blanks: 674 member steps per arm, the cursor twin kept, the key saved at the column in front where a property is on the text's line and at the text's column otherwise" rowPinned
  check state "P965 L non-members at which the quoted step behind a property loses the cursor twin: two or three blanks in front of the text" rowLost
  check state "P965 K members at which the key is saved at the property's column, and at which it is not the column saved in front" rowKey
  check state "P965 F inside flow behind a property: `[&x k⏎ : w]` with the quoted text as `k` is no member and loses the cursor twin at the quoted step; the members keep it" rowFlow
  check state "P965 U one property with blanks before and behind it that differ: the non-members losing the cursor twin at the quoted step, a member keeping it" rowUneven
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P965
