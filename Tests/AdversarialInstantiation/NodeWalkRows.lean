module

public import Tests.AdversarialInstantiation.OwedRestatement
public meta import Tests.AdversarialInstantiation.OwedRestatement

/-!
# Item 953 — the four node walks and the `here` leaves of `alias`, `doubleQuoted`, `singleQuoted`, `plain`: rows

Rows only, for the statements of `Tests/Guards/Proofs/NodeWalkPrice.lean`.  A step of a node arm is read in one of
four classes of the state in front (`front`): outside flow with no property, outside flow behind a property, inside
flow not behind a `?`, inside flow behind a `?`.  `Cursor` is read by `P868B.cursorB`, a trace's existence by
`Tests.TraceEnum.traces`, the grammar's readings by the trace enumerator: searches over the grammar's mirror, none
proved against its `Prop`.  A universal over an indentation is taken up to the input's length.

The two-word sweep (`P941.sweep 2`, 12,719 inputs) is pinned and the runner checks it; the three-word sweep and item
930's two sweeps are read by `lake exe nodewalksweep` only, by hand, twice, and are not pinned.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P953
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps sameOpen)

def arms : List Arm := [.alias, .doubleQuoted, .singleQuoted, .plain]

/-- the class of the state in front: 0 outside flow with no property, 1 outside flow behind a property, 2 inside
flow not behind a `?`, 3 inside flow behind a `?` -/
def front (s : ScannerState) : Nat :=
  if s.flowLevel == 0 then (if (propsOf s).isEmpty then 0 else 1) else if lastIs s (· == .key) then 3 else 2

/-- **`Walk k a` and `WalkM k a` by the twin**, per arm and per class: member steps from a state on the cursor twin;
those with the cursor twin false behind; non-member steps from a state on the cursor twin; those with the cursor twin
false behind; member steps from a state off the cursor twin. -/
def cellRow (rows : List String) : List (List (List Nat)) := Id.run do
  let mut t : Array (Array (Array Nat)) := Array.replicate 4 (Array.replicate 4 (Array.replicate 5 0))
  for i in rows do
    let m := !(Tests.TraceEnum.traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => arms.idxOf? a then
        let on := P868B.cursorB i s
        let lost := on && !P868B.cursorB i s'
        let col := if !on then (if m then 4 else 5) else if m then 0 else 2
        if col < 5 then
          t := t.modify a fun r => r.modify (front s) fun c =>
            if col == 4 then c.modify 4 (· + 1) else (c.modify col (· + 1)).modify (col + 1) (· + lost.toNat)
  return t.toList.map (·.toList.map (·.toList))

/-- the first inputs with a step of the arm in the class from a state on the cursor twin to one off it, members
(`m`) or non-members -/
def lostAt (rows : List String) (a : Arm) (k : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    armOf s == some a && front s == k && P868B.cursorB i s && !P868B.cursorB i s').take n

/-- **The bare walk's inputs by their text**, at a step outside flow with no property in front, from a state on the
cursor twin: `[front, facts, hN, hNc, hY, hYc, hK, hcp]`, each true where it holds.  `front`: `cursor_node`'s `hv`, `hi`,
`hD`.  `facts`: `BareFacts`.  `hN`, `hY`: `cursor_node`'s.  `hNc`: `hN` at the flow nodes with comments behind
(`ReadStop`).  `hYc`: `hY` at the keys a `:` follows (`ReadStop`).  `hK`: `cursor_node`'s.  `hcp`: the first character is none of `-.?:%`, a byte-order mark, `&`, `!` (a part of `CP`, which `cursor_node`'s `hcp` asks of it). -/
def bareAt (i : String) (s s' : ScannerState) : List Bool :=
  let q := skipSep (surf i s)
  let e := surf i s'
  let w := topWidth s
  let pk := parkOf s
  let nodes := (List.range (i.length + 2)).flatMap fun n => (Tests.TraceEnum.tFlowNode n .flowOut q).map (·.1)
  let keys := (Tests.TraceEnum.tImplicitKey q).map (·.1)
  let blanks := Tests.TraceEnum.gopt Tests.TraceEnum.sSepInLine e
  [(!(pk == .value && !explicitKey i s w) || decide (w + 1 ≤ (surf i s).col)) &&
     (!(pk == .blockEntry || pk == .key || (pk == .value && explicitKey i s w)) || (surf i s).col == w + 1) &&
     (!(pk == .streamStart || pk == .documentStart || pk == .documentEnd || pk == .directive) || (levelsOf s).isEmpty),
   s'.flowLevel == 0 && (propsOf s').isEmpty && parkOf s' == .finished && sameOpen i s s' &&
     levelsOf s' == L4YAML.Proofs.StepFacts.cutLevels q.col (levelsOf s),
   nodes.all (· == e),
   nodes.all fun m => m == e || (Tests.TraceEnum.sSLComments m).isEmpty,
   keys.all blanks.contains,
   keys.all fun u => u.chars.head? != some ':' || blanks.contains u,
   keys.all fun u => u.chars.head? != some ':' || (keyOk s' && s'.simpleKey.pos.col == q.col),
   q.chars.head?.all fun ch => !['-', '.', '?', ':', '%', '\uFEFF', '&', '!'].contains ch]

/-- `bareAt` per arm: steps and the failures of each of its eight, at members, then the same at non-members -/
def bareRow (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 4 (Array.replicate 18 0)
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 9 else 0
    for (s, s') in (steps i).1 do
      if front s == 0 && P868B.cursorB i s then
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          let bs := bareAt i s s'
          t := t.modify a fun r => Id.run do
            let mut r := r.modify off (· + 1)
            for (b, j) in bs.zipIdx do r := r.modify (off + 1 + j) (· + (!b).toNat)
            return r
  return t.toList.map (·.toList)

/-- the first inputs (members `m` or not) with a bare step of the arm that fails `bareAt`'s `j`th -/
def bareLost (rows : List String) (a : Arm) (j : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    armOf s == some a && front s == 0 && P868B.cursorB i s && !(bareAt i s s').getD j true).take n

/-- a member; its steps of the arm in the class, each from the cursor twin to the cursor twin -/
def keeps (a : Arm) (k : Nat) (i : String) : Bool :=
  !(Tests.TraceEnum.traces i).isEmpty && (steps i).1.any (fun (s, _) => armOf s == some a && front s == k) &&
    (steps i).1.all fun (s, s') => !(armOf s == some a && front s == k) || (P868B.cursorB i s && P868B.cursorB i s')

/-- a non-member with a step of the arm in the class from the cursor twin to off it -/
def loses (a : Arm) (k : Nat) (i : String) : Bool :=
  (Tests.TraceEnum.traces i).isEmpty && (steps i).1.any fun (s, s') =>
    armOf s == some a && front s == k && P868B.cursorB i s && !P868B.cursorB i s'

/-- directed members, one or more per arm and class -/
def directed : List (Arm × Nat × List String) :=
  [(.doubleQuoted, 0, ["\"q\"", "- \"q\"", "k: \"q\"", "\"q\": b", "? \"q\"\n: b", "--- \"q\"", "\"a\n b\"", "a\n...\n\"q\""]),
   (.doubleQuoted, 1, ["&x \"q\"", "!t \"q\": b", "- &x \"q\""]),
   (.doubleQuoted, 2, ["[\"q\"]", "{\"q\": b}", "[a, \"q\"]", "{k: \"q\"}", "[\"q\" # c\n]"]),
   (.doubleQuoted, 3, ["[? \"q\"]", "{? \"q\": b}", "[? \"q\" : b]"]),
   (.singleQuoted, 0, ["'q'", "- 'q'", "k: 'q'", "'q': b", "'q''q'", "'a\n b'", "--- 'q'"]),
   (.singleQuoted, 1, ["&x 'q'", "!t 'q': b"]),
   (.singleQuoted, 2, ["['q']", "{'q': b}", "['q''q']", "['q' # c\n]"]),
   (.singleQuoted, 3, ["[? 'q']", "{? 'q': b}"]),
   (.alias, 0, ["- &x a\n- *x", "&x a: b\n*x : c", "k: &x a\nj: *x", "&x a: b\n? *x\n: c"]),
   (.alias, 1, ["- &x a\n- &y\n  *x : b", "- &x a\n- !t\n  *x : b", "&x a: &y\n  *x : c"]),
   (.alias, 2, ["[&x a, *x]", "{&x a: *x}", "[&x a, *x : b]"]),
   (.alias, 3, ["[&x a, ? *x]", "{&x a: b, ? *x : c}", "[&x a, ? *x : b]"]),
   (.plain, 0, ["a", "- a", "k: a", "a: b", "a b", "a\nb", "a\n b", "- a\n  b", "k: a\n b", "a # c", "--- a", "a\n...\nb"]),
   (.plain, 1, ["&x a", "!t a: b", "&x a\n b", "- &x a"]),
   (.plain, 2, ["[a]", "{a: b}", "[a, b]", "[a b]", "[a\n b]", "[a # c\n]", "{a: b # c\n}", "[a: b]"]),
   (.plain, 3, ["[? a]", "{? a: b}", "[? a : b]", "[? a b]"])]

/-- directed non-members that lose the cursor twin at a step of the arm inside flow, two properties and a break in
front: `Walk .flow a` is refuted there by the twin, and the flow walk spends membership -/
def lost : List (Arm × Nat × List String) :=
  [(.doubleQuoted, 2, ["[&a !t\n \"q\": c]", "[k: &a !t\n\"q\" : c]"]),
   (.singleQuoted, 2, ["[&a !t\n 'q': c]"]),
   (.plain, 2, ["[&a !t\n a: c]", "[k: &a !t\na : c]"])]

/-- item 954's shape (two properties, the second on the next line at column 0, behind a block value) with a node
of the arm behind: members, the arm's step from the cursor twin to the cursor twin -/
def acrossLine : List (Arm × Nat × List String) :=
  [(.doubleQuoted, 1, ["k: &a\n&b \"q\" :\n c\n", "? &a # c\n  !t\n\n  \"q\""]),
   (.singleQuoted, 1, ["k: &a\n&b 'q' :\n c\n"]),
   (.plain, 1, ["k: &a\n&b a :\n c\n", "- &a\n  !t\n  a: c"])]

def rowDirected : Bool := (directed ++ acrossLine).all fun (a, k, ins) => ins.all (keeps a k)
def rowLost : Bool := lost.all fun (a, k, ins) => ins.all (loses a k)

#guard rowDirected
#guard rowLost

/-- the two-word sweep by arm and class: `[member steps from the cursor twin, lost behind, non-member steps from
the cursor twin, lost behind, member steps from off the cursor twin]` -/
def expectedCells : List (List (List Nat)) :=
  [[[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [14, 0, 0, 0, 0], [2, 0, 0, 0, 0]],
   [[103, 0, 0, 0, 0], [20, 0, 0, 0, 0], [72, 0, 0, 0, 0], [6, 0, 0, 0, 0]],
   [[113, 0, 0, 0, 0], [20, 0, 0, 0, 0], [78, 0, 0, 0, 0], [6, 0, 0, 0, 0]],
   [[1911, 0, 0, 0, 0], [901, 0, 4, 0, 0], [836, 0, 0, 0, 0], [24, 0, 0, 0, 0]]]

/-- the two-word sweep, the bare walk's inputs by arm (`bareRow`) -/
def expectedBare : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [113, 0, 0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1911, 0, 0, 1200, 508, 896, 0, 0, 714, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def rowCells : Bool := cellRow (P941.sweep 2) == expectedCells
def rowBare : Bool := bareRow (P941.sweep 2) == expectedBare

/-! ## The two-property population (coordination ruling on item 954's refuter `k: &a⏎&b :⏎ c⏎`) -/

/-- the arm's node -/
def nodeOf : Arm → String
  | .alias => "*x" | .doubleQuoted => "\"q\"" | .singleQuoted => "'q'" | _ => "a"

/-- Two properties across one to three lines in front of the arm's node: as a block key, a block value, a sequence
entry, inside flow (closed and not), behind `---` and `...`; a blank, a break at column 0 or indented, a comment or
a blank line between the properties and before the node; the node bare, or a key with `:`. -/
def propPop (a : Arm) : List String :=
  let pairs := [("&a", "!t"), ("!t", "&a"), ("&a", "&b"), ("!t", "!u")]
  let seps := [" ", "\n", "\n ", "\n  ", " # c\n ", "\n\n ", "\n# c\n  "]
  let tails := ["", " : c", ": c", "\n", " :\n c\n"]
  let ctx : List (String × String) :=
    [("", ""), ("? ", ""), ("k: ", ""), ("k:\n ", ""), ("- ", ""), ("- - ", ""), ("---\n", ""), ("--- ", ""),
     ("z\n...\n", ""), ("---\n# c\n", ""), ("- k: ", ""), ("[", "]"), ("{", "}"), ("[k: ", "]"), ("{k: ", "}")]
  pairs.flatMap fun (p₁, p₂) => seps.flatMap fun s₁ => seps.flatMap fun s₂ => tails.flatMap fun t =>
    ctx.flatMap fun (f, c) =>
      let w := f ++ p₁ ++ s₁ ++ p₂ ++ s₂ ++ nodeOf a ++ t
      if c.isEmpty then [w] else [w, w ++ c]

/-- the property run in front is not all on the cursor's line -/
def offLine (s : ScannerState) : Bool := (propsOf s).any fun t => t.pos.line != s.line

/-- **The member refuters of `WalkM k a` by the twin, by cause**: member steps of the arm from the cursor twin to
off it, `[outside flow with a property off the cursor's line in front, every other]`; then the same at every step
of any arm of such a member's scan (a state off the cursor twin in front of the arm's step is not a refuter of the
arm's statement, which has `Cursor i s` as a hypothesis). -/
def causeRow (rows : List String) (a : Arm) : List Nat := Id.run do
  let mut r := #[0, 0, 0, 0]
  for i in rows do
    if !(Tests.TraceEnum.traces i).isEmpty then
      for (s, s') in (steps i).1 do
        if P868B.cursorB i s && !P868B.cursorB i s' then
          let j := if s.flowLevel == 0 && offLine s then 0 else 1
          r := r.modify (2 + j) (· + 1)
          if armOf s == some a then r := r.modify j (· + 1)
  return r.toList

/-- members with a step (of the arm when `own`, of any arm otherwise) from the cursor twin to off it -/
def refuters (rows : List String) (a : Arm) (own : Bool) (n : Nat := 8) : List String :=
  (rows.filter fun i => !(Tests.TraceEnum.traces i).isEmpty && (steps i).1.any fun (s, s') =>
    (!own || armOf s == some a) && P868B.cursorB i s && !P868B.cursorB i s').take n


/-- every ninth input of the two-property population -/
def propSmall (a : Arm) : List String := ((propPop a).zipIdx.filter (·.2 % 9 == 0)).map (·.1)

/-- `propSmall` by arm: `causeRow`, then the arm's row of `cellRow` -/
def propRow (a : Arm) : List Nat × List (List Nat) :=
  (causeRow (propSmall a) a, (cellRow (propSmall a)).getD ((arms.idxOf? a).getD 0) [])

def expectedProp : List (List Nat × List (List Nat)) :=
  [([0, 0, 0, 0], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]),
   ([0, 0, 0, 0], [[0, 0, 0, 0, 0], [395, 0, 36, 0, 0], [121, 0, 97, 63, 0], [0, 0, 0, 0, 0]]),
   ([0, 0, 0, 0], [[0, 0, 0, 0, 0], [395, 0, 36, 0, 0], [121, 0, 97, 63, 0], [0, 0, 0, 0, 0]]),
   ([0, 0, 0, 0], [[350, 0, 0, 0, 0], [395, 0, 36, 0, 0], [199, 0, 97, 63, 0], [0, 0, 0, 0, 0]])]

def rowProp : Bool := arms.map propRow == expectedProp

open Tests

/-- item 943's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P943.collect
  let state ← IO.mkRef ({ category := "P953" } : Tests.TestCollector)
  check state "P953 D directed members per arm and class, and item 954's shape with a node of the arm behind: every step of the arm from the cursor twin to the cursor twin" rowDirected
  check state "P953 L directed non-members, two properties and a break in front inside flow: the cursor twin lost at the step of doubleQuoted, singleQuoted, plain" rowLost
  check state "P953 C the two-word sweep by arm and class: the cursor twin lost behind no step, member or not; alias 0/0/14/2, doubleQuoted 103/20/72/6, singleQuoted 113/20/78/6, plain 1911/901/836/24 member steps" rowCells
  check state "P953 B the bare walk's inputs on the two-word sweep: front and facts fail nowhere; the readings as `cursor_node_stop` spends them fail at no step of doubleQuoted or singleQuoted, at 508 of plain's 1911" rowBare
  check state "P953 P every ninth input of the two-property population: no member step of any arm from the cursor twin to off it; no alias step; inside flow the cursor twin lost at 63 of 97 non-member steps of each of doubleQuoted, singleQuoted, plain" rowProp
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P953
