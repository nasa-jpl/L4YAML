module

public import Tests.AdversarialInstantiation.HereDirectiveRows
public meta import Tests.AdversarialInstantiation.HereDirectiveRows

/-!
# Item 954 — the `here` leaves of `anchor` and `tag`: rows

Rows only, for the statements of `Tests/Guards/Proofs/PropWalkPrice.lean`.  A step is read in item 953's four classes of
the state in front (`P953.front`).  `Cursor` is read by the Bool twin `P868B.cursorB`, membership by the trace
enumerator: searches over the grammar's mirror, neither proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P954
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps sameOpen)
open Tests.AdversarialInstantiation.P953 (front)

def arms : List Arm := [.anchor, .tag]

/-- Per arm and class: member steps from the cursor twin, lost behind; non-member steps from it, lost behind; member
steps from off it. -/
def cellRow (rows : List String) : List (List (List Nat)) := Id.run do
  let mut t : Array (Array (Array Nat)) := Array.replicate 2 (Array.replicate 4 (Array.replicate 5 0))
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

/-- the first inputs, members or not, with a step of the arm in the class from the cursor twin to off it -/
def lostAt (rows : List String) (a : Arm) (k : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    armOf s == some a && front s == k && P868B.cursorB i s && !P868B.cursorB i s').take n

/-- `UniqueFlow.TagStop`, as a Bool -/
def tagStop (x : SurfPos) : Bool := x.chars.head?.all fun c => c != '!' && c != '<'

/-- The step's facts, conjunct by conjunct, for either arm (`PropBehind`, `PropExtent`, `PropStar` in `PropWalkPrice`):
the flow depth and stack kept, a property in front of the cursor, and with every level kept the run one longer; the
park kept with every level kept; each `?` reading and the flow entry's start kept;
the levels cut at the property's column outside flow, kept inside; every property the grammar reads there with no
`!` or `<` behind it ends at the cursor; a key saved at the property's column where the grammar reads an implicit key and a `:` there, on a later line
than the properties in front or with none; a key saved in front of a property on the same line kept; no `*` behind. -/
def propAt (i : String) (s s' : ScannerState) : List Bool :=
  let q := skipSep (surf i s)
  let e := surf i s'
  let bare := (propsOf s).isEmpty
  let sameLine := s'.line == s.line
  let keys := (Tests.TraceEnum.tImplicitKey q).map (·.1)
  let hasKey := keys.any fun u => u.chars.head? == some ':'
  let spans := if q.chars.head? == some '&' then Tests.TraceEnum.sAnchorProperty q else Tests.TraceEnum.sTagProperty q
  let kept := levelsOf s' == levelsOf s
  [s'.flowLevel == s.flowLevel && s'.flowStack == s.flowStack && !(propsOf s').isEmpty &&
     (!kept || ((propsOf s').drop 1 == propsOf s && (propsOf s').length == (propsOf s).length + 1)),
   !kept || parkOf s' == parkOf s,
   sameOpen i s s' && explicitKey i s' (topWidth s) == explicitKey i s (topWidth s) &&
     (s.flowLevel == 0 || (flowExplicitOpen i s' == flowExplicitOpen i s && flowStart s' == flowStart s)),
   levelsOf s' == if s.flowLevel == 0 then L4YAML.Proofs.StepFacts.cutLevels q.col (levelsOf s) else levelsOf s,
   spans.all fun x => x == e || !tagStop x,
   !(s.flowLevel == 0 && hasKey && (bare || !sameLine)) || (keyOk s' && s'.simpleKey.pos.col == q.col),
   !(s.flowLevel == 0 && !bare && sameLine && keyOk s) || (keyOk s' && s'.simpleKey.pos.col == s.simpleKey.pos.col),
   (e.chars.dropWhile fun c => c == ' ' || c == '\t').head? != some '*']

/-- `propAt` per arm and class: steps from the cursor twin and the failures of each conjunct, at members, then the
same at non-members -/
def factRow (rows : List String) : List (List (List Nat)) := Id.run do
  let mut t : Array (Array (Array Nat)) := Array.replicate 2 (Array.replicate 4 (Array.replicate 18 0))
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 9 else 0
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => arms.idxOf? a then
        if P868B.cursorB i s then
          let bs := propAt i s s'
          t := t.modify a fun r => r.modify (front s) fun c => Id.run do
            let mut c := c.modify off (· + 1)
            for (b, j) in bs.zipIdx do c := c.modify (off + 1 + j) (· + (!b).toNat)
            return c
  return t.toList.map (·.toList.map (·.toList))

/-- the first inputs (members `m` or not) with a step of the arm in the class that fails `propAt`'s `j`th -/
def factLost (rows : List String) (a : Arm) (k j : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    armOf s == some a && front s == k && P868B.cursorB i s && !(propAt i s s').getD j true).take n

/-- `HeadPeel` outside flow, at one step: the head's readings in front; those that neither stop at the property nor are
read by the head behind with every level kept; the readings the tails and the stream's rest finish; those of them that
fail the same. -/
def headAt (i : String) (s s' : ScannerState) : List Nat :=
  let q := skipSep (surf i s)
  let ends := ((P868B.blockHead i s (surf i s)).map (·.1)).eraseDups
  let ends' := (P868B.blockHead i s' (surf i s')).map (·.1)
  let bad := ends.filter fun m =>
    !(skipSep m == q && (m.col == 0 || m.chars.isEmpty || (levelsOf s).isEmpty)) &&
      !(ends'.contains m && levelsOf s' == levelsOf s)
  let fin := fun m => (Tests.TraceEnum.tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any (·.1.chars.isEmpty)
  [ends.length, bad.length, ends.countP fin, bad.countP fin]

/-- `headAt` summed per arm in the classes `bare` and `prop`: steps, then `headAt`; members, then non-members -/
def headRow (rows : List String) : List (List (List Nat)) := Id.run do
  let mut t : Array (Array (Array Nat)) := Array.replicate 2 (Array.replicate 2 (Array.replicate 10 0))
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 5 else 0
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => arms.idxOf? a then
        if s.flowLevel == 0 && P868B.cursorB i s then
          t := t.modify a fun r => r.modify (front s) fun c => Id.run do
            let mut c := c.modify off (· + 1)
            for (n, j) in (headAt i s s').zipIdx do c := c.modify (off + 1 + j) (· + n)
            return c
  return t.toList.map (·.toList.map (·.toList))

/-- the first inputs with a step of the arm in the class where a finished reading fails `headAt` -/
def headLost (rows : List String) (a : Arm) (k : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    armOf s == some a && front s == k && s.flowLevel == 0 && P868B.cursorB i s && (headAt i s s').getD 3 0 != 0).take n

/-- `FlowPeel` inside flow, at one step: the head's readings in front that the tails and the stream's rest finish; those
the head behind does not read. -/
def flowAt (i : String) (s s' : ScannerState) : List Nat :=
  let fin := fun m => (Tests.TraceEnum.tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any (·.1.chars.isEmpty)
  let ends := (((P868B.flowHead i s (surf i s)).map (·.1)).eraseDups).filter fin
  let ends' := (P868B.flowHead i s' (surf i s')).map (·.1)
  [ends.length, ends.countP fun m => !ends'.contains m]

/-- `flowAt` summed per arm in the classes `flow` and `flowKey`: steps, then `flowAt`; members, then non-members -/
def flowRow (rows : List String) : List (List (List Nat)) := Id.run do
  let mut t : Array (Array (Array Nat)) := Array.replicate 2 (Array.replicate 2 (Array.replicate 6 0))
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 3 else 0
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => arms.idxOf? a then
        if s.flowLevel != 0 && P868B.cursorB i s then
          t := t.modify a fun r => r.modify (front s - 2) fun c => Id.run do
            let mut c := c.modify off (· + 1)
            for (n, j) in (flowAt i s s').zipIdx do c := c.modify (off + 1 + j) (· + n)
            return c
  return t.toList.map (·.toList.map (·.toList))

/-! ## The populations -/

/-- every form of the two properties, names longer than one character included -/
def names : List String :=
  ["&a", "&ab", "&a:b", "&a!b", "&*x", "!", "!t", "!tu", "!t:u", "!t%41", "!!str", "!!", "!<t:x>", "!<!t>", "!e!x"]
/-- a property before each node kind, two properties on a line and across lines, in flow, behind a comment, a `?`, a
marker -/
def places (p q : String) : List String :=
  [p, s!"{p} x", s!"- {p} x", s!"k: {p} x", s!"{p} x: b", s!"{p} : b", s!"? {p} x\n: b", s!"--- {p} x",
   s!"a\n...\n{p} |\n b", s!"{p} >\n b", s!"{p} [a]", s!"{p} \{a: b}", s!"{p}\n- a", s!"{p}\nk: a", s!"{p} \"q\"",
   s!"{p} 'q': b", s!"{p} # c\nx", s!"- &x a\n- {p}\n  *x : b", s!"[{p}]", s!"[{p} x]", s!"[{p}, a]", s!"\{{p} x: b}",
   s!"\{{p} : b}", s!"\{k: {p}}", s!"[{p} # c\n x]", s!"[a # c\n , {p} x]", s!"[? {p} x]", s!"\{? {p} x: b}",
   s!"{p} {q} x", s!"{p} {q} x: b", s!"{p}\n{q} x", s!"{p}\n{q} x: b", s!"k: {p}\n{q} :\n c\n", s!"- {p}\n  {q} x: b",
   s!"[{p} {q} x]", s!"[{p}\n {q} x]", s!"\{{p} {q} x: b}", s!"[? {p} {q} x]", s!"a\n...\n{p} {q} |\n b"]
def popNames : Unit → List String := fun _ =>
  let l := (names.flatMap fun p => names.flatMap fun q => places p q).eraseDups
  l ++ l.map ("%TAG !e! x\n---\n" ++ ·)
/-- item 930's flow sweep, whose property is `&a`, with a tag in its place -/
def popFlowTag : Unit → List String := fun _ => (P930.flowSweep.filter (·.contains '&')).map (·.replace "&" "!")

/-! ## Directed rows -/

/-- directed members, per arm and class -/
def directed : List (Arm × Nat × List String) :=
  [(.anchor, 0, ["&x a", "&x", "- &x a", "k: &x a", "&x a: b", "&x : b", "? &x a\n: b", "--- &x a", "&x |\n b", "&x [a]",
     "&x {a: b}", "&x\n- a", "&x\nk: a", "&x \"q\"", "&x 'q'", "&x !t a", "a\n...\n&x |\n b", "a\n...\n&x a",
     "&x # c\na"]),
   (.anchor, 1, ["!t &x a", "!t\n&x a: b", "- !t\n  &x a: b", "a\n...\n!t &x |\n b"]),
   (.anchor, 2, ["[&x a]", "[&x]", "{&x a: b}", "{k: &x a}", "[a # c\n , &x b]", "[ # c\n &x a]", "[!t &x a]"]),
   (.anchor, 3, ["[? &x a]", "{? &x a: b}", "[? &x a : b]"]),
   (.tag, 0, ["!t a", "!t", "- !t a", "k: !t a", "!t a: b", "!t : b", "? !t a\n: b", "--- !t a", "!t |\n b", "!t [a]",
     "!t {a: b}", "!t\n- a", "!t\nk: a", "!t \"q\"", "!t 'q'", "!t &x a", "a\n...\n!t |\n b", "a\n...\n!t a",
     "!t # c\na", "!!str a", "!<t:x> a", "! a"]),
   (.tag, 1, ["&x !t a", "&x\n!t a: b", "- &x\n  !t a: b", "a\n...\n&x !t |\n b"]),
   (.tag, 2, ["[!t a]", "[!t]", "{!t a: b}", "{k: !t a}", "[a # c\n , !t b]", "[ # c\n !t a]", "[&x !t a]"]),
   (.tag, 3, ["[? !t a]", "{? !t a: b}", "[? !t a : b]"])]

/-- `PropHead`: every step of the two arms, from the cursor twin or not, starts at its indicator -/
def headChar (rows : List String) : Bool := rows.all fun i => (steps i).1.all fun (s, _) =>
  (armOf s).all fun a => !arms.contains a || (skipSep (surf i s)).chars.head? == some (if a == .anchor then '&' else '!')

/-- `cellRow`, `factRow`, `headRow` and `flowRow` lose nothing on `rows`, and `headChar` -/
def clean (rows : List String) : Bool :=
  let zero := fun (js : List Nat) (t : List (List (List Nat))) => t.all (·.all fun c => js.all fun j => c.getD j 0 == 0)
  headChar rows && zero [1, 3, 4] (cellRow rows) && zero ([1, 2, 3, 4, 5, 6, 7, 8] ++ [10, 11, 12, 13, 14, 15, 16, 17]) (factRow rows) &&
    zero [2, 4, 7, 9] (headRow rows) && zero [2, 5] (flowRow rows)

#guard directed.all fun (a, k, ins) => ins.all (P953.keeps a k)
#guard clean (directed.flatMap (·.2.2) ++ places "&x" "!t" ++ places "!t" "&x")
-- item 955's nine refuter shapes, and its non-member newly on the cursor twin
#guard clean (P955.newNonMember :: P955.refuters) && P955.refuters.all fun i => !(Tests.TraceEnum.traces i).isEmpty
-- `!!str` has two tag readings, one of them in front of a `!`: an extent statement over all readings is refuted here
#guard ((Tests.TraceEnum.sTagProperty ⟨"!!str x".toList, 0⟩).map (·.col)).mergeSort == [1, 5] &&
  (Tests.TraceEnum.sTagProperty ⟨"!!str x".toList, 0⟩).countP tagStop == 1
-- a level closed at the property puts a block end in front of it: the run and the park are not the front's plus one
#guard (steps "k:\n  - &x\n!t a: b").1.any fun (s, s') => armOf s == some .tag && (propsOf s').length == 1 &&
  (propsOf s).length == 1 && levelsOf s' != levelsOf s

/-! ## The pinned population -/

def expectedNames : List (List (List Nat)) :=
  [[[1060, 0, 0, 0, 0], [850, 0, 50, 0, 0], [780, 0, 0, 0, 0], [120, 0, 0, 0, 0]],
   [[1660, 0, 0, 0, 0], [1300, 0, 200, 0, 0], [860, 0, 0, 0, 0], [140, 0, 0, 0, 0]]]
def rowNames : Bool := cellRow (popNames ()) == expectedNames && clean (popNames ())

/-- item 952's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P952.collect
  let state ← IO.mkRef ({ category := "P954" } : Tests.TestCollector)
  check state "P954 N the steps of `anchor` and `tag` per class of the state in front, 5790 inputs of 15 property spellings: 6770 member and 250 non-member steps from the cursor twin, none lost, and no failure of the helper statements" rowNames
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P954
