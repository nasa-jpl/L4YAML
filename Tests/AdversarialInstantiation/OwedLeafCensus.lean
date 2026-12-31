module

public import Tests.TraceEnum.OwedTwin
public import Tests.AdversarialInstantiation.AliasRest
public import Tests.AdversarialInstantiation.FlowWalkProof
public import Tests.AdversarialInstantiation.OwedSeedProof
public meta import Tests.TraceEnum.OwedTwin
public meta import Tests.AdversarialInstantiation.AliasRest
public meta import Tests.AdversarialInstantiation.FlowWalkProof
public meta import Tests.AdversarialInstantiation.OwedSeedProof

/-!
# Item 941 — the 24 open leaves of the `Owed` step, by arm and by the state in front

Rows only.  Each step of a scan is given its arm (`OwedStepSplit.armOf`, the sweeps' twin of `Arm.At`, not proved
against it) and a class of the state in front: inside flow or not, and the last real token.  `Cursor` and `Owed`
are read by `P868B.cursorB` / `P868B.owedB`, a trace's existence by `Tests.TraceEnum.traces`: searches over the
grammar's mirror, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P941
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps upTo)

/-- the open leaves, off `payment` -/
def openAt (f : Field) : List Arm := Arm.all.filter fun a => payment f a == .open

/-- the last real token in front: 0 a property, 1 a `:` `-` `?`, 2 the stream's start, a marker or a directive,
3 a finished node, 4 a flow opener or a `,`, 5 any other -/
def cls (s : ScannerState) : Nat :=
  match (realToks s).head?.map (·.val) with
  | none => 5
  | some v =>
    if v.isNodeProperty then 0 else if finished v then 3 else
    match v with
    | .value | .blockEntry | .key => 1
    | .streamStart | .documentStart | .documentEnd | .versionDirective .. | .tagDirective .. => 2
    | .flowSequenceStart | .flowMappingStart | .flowEntry => 4
    | _ => 5

/-- the class of a step's state in front: `cls`, and 6 more inside flow -/
def cell (s : ScannerState) : Nat := (if s.flowLevel == 0 then 0 else 6) + cls s

abbrev Tab := Array (Array (Array Nat))

def bump (t : Tab) (a c k : Nat) (b : Bool) : Tab :=
  if b then t.modify a (·.modify c (·.modify k (· + 1))) else t

/-- Per arm and cell: 0 member steps from a state on `Owed`'s twin; 1 the cursor twin false behind; 2 a node pending
behind; 3 the start twin false behind; 4 non-member steps from a state on the cursor twin; 5 the cursor twin false
behind them; 6 non-member steps from a state on `Owed`'s twin; 7 `Owed`'s twin false behind them; 8 member steps
from a state off `Owed`'s twin. -/
def census (rows : List String) : Tab := Id.run do
  let mut t : Tab := Array.replicate 18 (Array.replicate 12 (Array.replicate 9 0))
  for i in rows do
    let mem := !(Tests.TraceEnum.traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => Arm.all.idxOf? a then
        let c := cell s
        if mem then
          if P868B.owedB i s then
            t := bump (bump (bump (bump t a c 0 true) a c 1 (!P868B.cursorB i s')) a c 2 (decide (Pending s'))) a c 3
              (!P868B.startB i s')
          else t := bump t a c 8 true
        else
          if P868B.cursorB i s then
            t := bump (bump t a c 4 true) a c 5 (!P868B.cursorB i s')
            if P868B.owedB i s then t := bump (bump t a c 6 true) a c 7 (!P868B.owedB i s')
  return t

/-- one arm's counters summed over its cells -/
def armSum (t : Tab) (a : Nat) : List Nat :=
  (List.range 9).map fun k => ((t.getD a #[]).toList.map (·.getD k 0)).sum

/-- one counter of one arm, by cell -/
def byCell (t : Tab) (a k : Nat) : List Nat := (t.getD a #[]).toList.map (·.getD k 0)

/-- the first inputs with a step of arm `a` at which `f` of the state in front, the state behind and membership holds -/
def witness (rows : List String) (a : Arm) (f : String → Bool → ScannerState → ScannerState → Bool) (n : Nat := 4) :
    List String :=
  (rows.filter fun i => (steps i).1.any fun (s, s') =>
    armOf s == some a && f i (!(Tests.TraceEnum.traces i).isEmpty) s s').take n

/-- Words over every arm: each indicator, a property of each kind, a node of each kind, the markers, a directive, a
comment, the breaks. -/
def words : List String :=
  ["a", "- ", "? ", ": ", ":", "\n", " ", "&x ", "*x", "!t ", "|\n", "\"q\"", "'q'", "[", "]", "{", "}", ",",
   "---", "...", "%YAML 1.2", " # c", "k: "]

/-- The fronts: the stream's start, each block park, flow one and two deep, a marker, a directive, a finished node on
the line before, a byte-order mark; each flow front also closed. -/
def fronts : List (String × String) :=
  [("", ""), ("- ", ""), ("k: ", ""), ("k:\n  ", ""), ("? ", ""), ("&x a\n", ""), ("- - ", ""), ("--- ", ""),
   ("%YAML 1.2\n---\n", ""), ("a\n...\n", ""), ("\uFEFF", ""), ("[", "]"), ("{", "}"), ("[[", "]]"), ("{k: [", "]}"),
   ("&x a: [", "]"), ("- &x a\n- {", "}")]

def sweepOf (fs : List (String × String)) (n : Nat) : List String := (upTo words n).flatMap fun w =>
  fs.flatMap fun (f, c) => if c.isEmpty then [f ++ w] else [f ++ w, f ++ w ++ c]

def sweep (n : Nat) : List String := sweepOf fronts n

/-- `StartRest`'s two hypotheses on the state in front -/
def restAt (s : ScannerState) : Bool :=
  !((realToks s).head?.any (·.val.isNodeProperty)) &&
    (s.tokens.toList.getLast?.all fun v => (L4YAML.Tests.Guards.OwedStart.indicator v.val).isNone)

/-- `StartRest`, per content arm: member steps from a state on `Owed`'s twin at which its hypotheses hold; a node
pending behind; the start twin false behind; then the steps by `cls` of the state in front. -/
def startRestRow (rows : List String) : List (List Nat) := Id.run do
  let arms := L4YAML.Tests.Guards.OwedStart.content
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 9 0)
  for i in rows do
    if !(Tests.TraceEnum.traces i).isEmpty then
      for (s, s') in (steps i).1 do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if restAt s && P868B.owedB i s then
            t := t.modify a fun r => (((r.modify 0 (· + 1)).modify 1 (· + (decide (Pending s')).toNat)).modify 2
              (· + (!P868B.startB i s').toNat)).modify (3 + cls s) (· + 1)
  return t.toList.map (·.toList)

/-- `cursor_node`'s `hN` and `hY` by the enumerator, at the steps of the four node arms outside flow with no property
in front and the cursor twin in front, members or not: steps; a flow node read where the separations end, at some
indentation up to the input's length, that does not stop where the scanner does; an implicit key there that is not the
scanner's span and blanks; the cursor twin false behind. -/
def nodeRow (rows : List String) : List (List Nat) := Id.run do
  let arms : List Arm := [.alias, .doubleQuoted, .singleQuoted, .plain]
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 4 0)
  for i in rows do
    for (s, s') in (steps i).1 do
      if s.flowLevel == 0 && (propsOf s).isEmpty && s'.flowLevel == 0 then
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if P868B.cursorB i s then
            let q := skipSep (surf i s)
            let e := surf i s'
            let badN := (List.range (i.length + 2)).any fun n =>
              (Tests.TraceEnum.tFlowNode n .flowOut q).any fun (m, _) => m != e
            let badY := (Tests.TraceEnum.tImplicitKey q).any fun (u, _) =>
              !((Tests.TraceEnum.gopt Tests.TraceEnum.sSepInLine e).contains u)
            t := t.modify a fun r => (((r.modify 0 (· + 1)).modify 1 (· + badN.toNat)).modify 2 (· + badY.toNat)).modify 3
              (· + (!P868B.cursorB i s').toNat)
  return t.toList.map (·.toList)

/-- the first inputs with a step that fails `hN` (`k = 1`) or `hY` (`k = 2`) at the arm -/
def nodeWitness (rows : List String) (a : Arm) (k : Nat) (n : Nat := 4) : List String :=
  (rows.filter fun i => (steps i).1.any fun (s, s') =>
    s.flowLevel == 0 && (propsOf s).isEmpty && s'.flowLevel == 0 && armOf s == some a && P868B.cursorB i s &&
    (let q := skipSep (surf i s); let e := surf i s'
     if k == 1 then (List.range (i.length + 2)).any fun n => (Tests.TraceEnum.tFlowNode n .flowOut q).any fun (m, _) => m != e
     else (Tests.TraceEnum.tImplicitKey q).any fun (u, _) => !((Tests.TraceEnum.gopt Tests.TraceEnum.sSepInLine e).contains u))).take n

end Tests.AdversarialInstantiation.P941

namespace Tests.AdversarialInstantiation.P941
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)

/-- the inputs, per arm, with a member's step off `Owed`'s twin behind a state on it, and with a non-member's step off
the cursor twin behind a state on it; at most `n` each -/
def lostAt (rows : List String) (n : Nat := 6) : Array (List String) × Array (List String) := Id.run do
  let mut a : Array (List String) := Array.replicate 18 []
  let mut b : Array (List String) := Array.replicate 18 []
  for i in rows do
    let mem := !(Tests.TraceEnum.traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let some k := (armOf s).bind fun a => Arm.all.idxOf? a then
        if mem then
          if a[k]!.length < n && !a[k]!.contains i && P868B.owedB i s && !P868B.owedB i s' then a := a.modify k (· ++ [i])
        else if b[k]!.length < n && !b[k]!.contains i && P868B.cursorB i s && !P868B.cursorB i s' then
          b := b.modify k (· ++ [i])
  return (a, b)

def addTab (x y : Tab) : Tab := x.zipWith (fun r r' => r.zipWith (fun c c' => c.zipWith (· + ·) c') r') y
def addRows (x y : List (List Nat)) : List (List Nat) := x.zipWith (fun r r' => r.zipWith (· + ·) r') y

/-- the rows cut into `k` parts -/
def parts (rows : List String) (k : Nat) : List (List String) :=
  (List.range k).map fun j => (rows.zipIdx.filter fun (_, n) => n % k == j).map (·.1)

end Tests.AdversarialInstantiation.P941

namespace Tests.AdversarialInstantiation.P941
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)

/-- `OwedAlong` by the twin: members; their scan states; the states off `Owed`'s twin; the members with such a state -/
def alongRow (rows : List String) : List Nat := Id.run do
  let mut m := 0; let mut n := 0; let mut x := 0; let mut b := 0
  for i in rows do
    if !(Tests.TraceEnum.traces i).isEmpty then
      let (st, last) := steps i
      let off := ((st.map (·.1) ++ [last]).filter fun s => !P868B.owedB i s).length
      m := m + 1; n := n + st.length + 1; x := x + off; b := b + (decide (0 < off)).toNat
  return [m, n, x, b]

/-- a member with a step of the arm from a state on `Owed`'s twin to one off the cursor twin -/
def losesAt (a : Arm) (i : String) : Bool :=
  !(Tests.TraceEnum.traces i).isEmpty && (steps i).1.any fun (s, s') =>
    armOf s == some a && P868B.owedB i s && !P868B.cursorB i s'

/-- **Refuter by the twin until item 943 restated the document end's park.**  A property behind `...` with a block scalar on its line: the park is the document
end's, whose production reads comments and then a document, and no alternative of the head behind a property reads
the scalar's header. -/
def lostProp : List String :=
  ["a\n...\n&x |\n b\n", "a\n...\n&x |\n", "a\n...\n&x >\n b\n", "--- a\n...\n&x |\n b\n", "a\n...\n&x !t |\n b\n"]
def lostTag : List String := ["a\n...\n!t |\n b\n", "a\n...\n!t |\n", "a\n...\n!t >\n b\n", "a\n...\n!t &x |\n b\n"]
/-- the same node behind the stream's start, `---`, `-`, `?` and `:` keeps the twin -/
def keptProp : List String :=
  ["&x |\n b\n", "--- &x |\n b\n", "- &x |\n  b\n", "? &x |\n  b\n", "k: &x |\n  b\n", "a\n...\n&x b\n", "a\n...\n--- &x |\n b\n"]

/-- **Refuter by the twin until item 943 restated the finished node's entry.**  Inside flow, a plain scalar, a blank and a comment: the scanner stands behind the
blank, where no separation of the entry's tail starts at `#`. -/
def lostPlain : List String :=
  ["[a # c\n]", "{a: b # c\n}", "[a, b # c\n]", "{a # c\n}", "- [a # c\n  ]", "[[a # c\n]]", "[a #c\n]"]
/-- a quoted scalar there, no comment, or a comment behind a `,` keeps the twin -/
def keptPlain : List String := ["[\"q\" # c\n]", "['q' # c\n]", "[a ]", "[a\n]", "[a, # c\n]", "[a # c\n", "a # c\n"]

def rowSize : Bool := (sweep 2).length == 12719
def rowHere : Bool := (openAt .here).map (fun a => (armSum (census (sweep 2)) ((Arm.all.idxOf? a).getD 0)).take 2) ==
  [[1059, 0], [953, 0], [645, 0], [585, 0], [1394, 0], [564, 0], [1753, 0], [1130, 0], [16, 0], [305, 0],
   [201, 0], [217, 0], [3672, 0]]  -- item 1018: less the block scalar row `[231, 0]`, paid
def rowStart : Bool := (openAt .start).map (fun a =>
    let r := armSum (census (sweep 2)) ((Arm.all.idxOf? a).getD 0); [r.getD 0 0, r.getD 2 0, r.getD 3 0]) ==
  [[953, 953, 0], [585, 585, 0]]  -- item 1054: less the seven content rows `[1130, 1130, 0]`, `[16, 16, 0]`,
  -- `[305, 305, 0]`, `[231, 231, 0]`, `[201, 201, 0]`, `[217, 217, 0]`, `[3672, 3672, 0]`, paid
def rowStartRest : Bool := startRestRow (sweep 2) == [[664, 664, 0, 0, 0, 664, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [32, 32, 0, 0, 0, 32, 0, 0, 0], [52, 52, 0, 0, 0, 52, 0, 0, 0], [16, 16, 0, 0, 0, 16, 0, 0, 0],
  [18, 18, 0, 0, 0, 18, 0, 0, 0], [986, 986, 0, 0, 0, 983, 3, 0, 0]]
def rowNode : Bool := nodeRow (sweep 2) == [[0, 0, 0, 0], [103, 0, 0, 0], [113, 10, 10, 0], [1911, 1200, 896, 0]]
def rowLostProp : Bool := !lostProp.any (losesAt .anchor) && !lostTag.any (losesAt .tag) &&
  keptProp.all fun i => !losesAt .anchor i && !losesAt .tag i && !(Tests.TraceEnum.traces i).isEmpty
def rowLostPlain : Bool := !lostPlain.any (losesAt .plain) &&
  keptPlain.all fun i => !Arm.all.any (losesAt · i)
def rowAlong : Bool := alongRow (sweep 2) == [4432, 18432, 0, 0]

/-- the three-word sweep in eight parts: the census and `alongRow`, summed -/
def deep : Tab × List Nat :=
  let ts := (parts (sweep 3) 8).map fun p => Task.spawn fun _ => (census p, alongRow p)
  ts.foldl (fun (t, r) x => (addTab t x.get.1, addRows [r] [x.get.2] |>.headD [])) (census [], [0, 0, 0, 0])

/-- member steps from a state on `Owed`'s twin and the cursor twin false behind, at the three refuted `here` leaves -/
def rowDeepHere : Bool := ([Arm.anchor, .tag, .plain].map fun a =>
    (armSum deep.1 ((Arm.all.idxOf? a).getD 0)).take 2) == [[19327, 0], [5024, 0], [72054, 0]]
/-- the `start` close arms: member steps and the start twin false behind; non-member steps from a state on `Owed`'s
twin and `Owed`'s twin false behind -/
def rowDeepClose : Bool := ([Arm.seqEnd, .mapEnd].map fun a =>
    let r := armSum deep.1 ((Arm.all.idxOf? a).getD 0); [r.getD 0 0, r.getD 3 0, r.getD 6 0, r.getD 7 0]) ==
  [[13588, 0, 71, 71], [8381, 0, 15, 15]]
def rowDeepAlong : Bool := deep.2 == [75033, 312448, 0, 0]

#guard !losesAt .anchor "a\n...\n&x |\n b\n" && !losesAt .tag "a\n...\n!t |\n b\n"
#guard !losesAt .plain "[a # c\n]" && !losesAt .plain "{a: b # c\n}"
#guard alongRow ["a\n...\n&x |\n b\n", "[a # c\n]", "{a: b # c\n}"] == [3, 15, 0, 0]

end Tests.AdversarialInstantiation.P941

namespace Tests.AdversarialInstantiation.P941
open Tests

/-- item 936's rows and the big file's, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P942.collect
  let state ← IO.mkRef ({ category := "P941" } : Tests.TestCollector)
  check state "P941 S the sweep: 12719 inputs, every concatenation of up to 2 of 23 words behind 17 fronts, the flow fronts also closed" rowSize
  check state "P941 H the 13 open `here` leaves (15 at item 941; `directive`, 304/0, is paid by item 952 and rowed there; `blockScalar`, 231/0, by item 1018), member steps from a state on `Owed`'s twin and the cursor twin false behind: seqStart 1059/0, seqEnd 953/0, mapStart 645/0, mapEnd 585/0, blockEntry 1394/0, key 564/0, value 1753/0, anchor 1130/0, alias 16/0, tag 305/0, doubleQuoted 201/0, singleQuoted 217/0, plain 3672/0" rowHere
  check state "P941 T the open `start` leaves (9 at item 941, the two close arms since item 1054): a node pending behind every such step, the start twin false behind none" rowStart
  check state "P941 R `StartRest` by its text, per content arm: its hypotheses hold at 664, 0, 32, 52, 16, 18 and 986 member steps, behind the stream's start, a marker or a directive at all but 3 (a finished node); the start twin false behind none; the alias arm is empty" rowStartRest
  check state "P941 N `cursor_node`'s `hN` and `hY` by the enumerator, outside flow with no property in front: alias no step, doubleQuoted 103 and no failure, singleQuoted 113 with 10 and 10 failures, plain 1911 with 1200 and 896: the premises are false at a plain scalar" rowNode
  check state "P941 P item 941's refuter of `here` at `anchor` and `tag`, a property behind `...` with a block scalar on its line (`a⏎...⏎&x |⏎ b`), a member: on the cursor twin behind since item 943; kept behind the stream's start, `---`, `-`, `?`, `:` and with a flow node" rowLostProp
  check state "P941 C item 941's refuter of `here` at `plain`, inside flow a plain scalar, a blank and a comment (`[a # c⏎]`), a member: on the cursor twin behind since item 943; kept at a quoted scalar, with no comment, and behind a `,`" rowLostPlain
  check state "P941 A `OwedAlong` by the twin: 4432 members, 18432 scan states, none off `Owed`'s twin" rowAlong
  check state "P941 D the three-word sweep, 292560 inputs: member steps from a state on `Owed`'s twin and the cursor twin false behind, anchor 19327/0, tag 5024/0, plain 72054/0" rowDeepHere
  check state "P941 E the `start` close arms on the three-word sweep: the start twin false behind no member step of 13588 and 8381; `Owed`'s twin false behind all 71 and all 15 non-member steps from a state on it" rowDeepClose
  check state "P941 F `OwedAlong` on the three-word sweep: 75033 members, 312448 scan states, none off `Owed`'s twin" rowDeepAlong
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P941
