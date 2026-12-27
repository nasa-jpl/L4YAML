module

public import Tests.AdversarialInstantiation.HeadPeelBareRows
public meta import Tests.AdversarialInstantiation.HeadPeelBareRows

/-!
# Item 963 — the scanner's facts of the `anchor` and `tag` steps: rows before the proofs

Rows only, for `PropFacts a` and `PropExtent a` of `Tests/Guards/Proofs/PropWalkPrice.lean`, field by field of
`PropBehind`.  Item 954 rowed them on one and two properties; these add three properties, a property whose line closes
a level, and every spelling of a tag.  `Cursor` is read by the Bool twin `P868B.cursorB`, membership by the trace
enumerator, the grammar's property and implicit key by its mirror: searches, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P963
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps sameOpen)
open Tests.AdversarialInstantiation.P954 (arms tagStop)

/-- `PropBehind`'s fields and `PropExtent`, one Bool each, in the structure's order: `flow`, `stack`, `props`, `run`,
`explicitTop`, `explicit`, `cut`, `kept`, `saved`, `same`, then the extent. -/
def fields (i : String) (s s' : ScannerState) : List Bool :=
  let q := skipSep (surf i s)
  let bare := (propsOf s).isEmpty
  let sameLine := s'.line == s.line
  let hasKey := (Tests.TraceEnum.tImplicitKey q).any fun u => u.1.chars.head? == some ':'
  let spans := Tests.TraceEnum.sAnchorProperty q ++ Tests.TraceEnum.sTagProperty q
  [s'.flowLevel == s.flowLevel,
   s'.flowStack == s.flowStack,
   !(propsOf s').isEmpty,
   levelsOf s' != levelsOf s || (parkOf s' == parkOf s && (propsOf s').drop 1 == propsOf s &&
     (propsOf s').length == (propsOf s).length + 1),
   explicitKey i s' (topWidth s) == explicitKey i s (topWidth s),
   sameOpen i s s',
   s.flowLevel != 0 || levelsOf s' == L4YAML.Proofs.StepFacts.cutLevels q.col (levelsOf s),
   s.flowLevel == 0 || (levelsOf s' == levelsOf s && flowExplicitOpen i s' == flowExplicitOpen i s &&
     flowStart s' == flowStart s),
   !(s.flowLevel == 0 && hasKey && (bare || !sameLine)) || (keyOk s' && s'.simpleKey.pos.col == q.col),
   !(s.flowLevel == 0 && !bare && sameLine && keyOk s) || (keyOk s' && s'.simpleKey.pos.col == s.simpleKey.pos.col),
   spans.all fun x => x == surf i s' || !tagStop x]

/-- Where a field's premise holds, so that a zero below is not a zero over nothing: a level closed at the property;
the park or the run moved there (what the guard of `run` excuses); a key saved at the property; a key kept on the line;
a reading of the grammar's property that stops short of the cursor (what `TagStop` excuses). -/
def reach (i : String) (s s' : ScannerState) : List Bool :=
  let q := skipSep (surf i s)
  let bare := (propsOf s).isEmpty
  let sameLine := s'.line == s.line
  let hasKey := (Tests.TraceEnum.tImplicitKey q).any fun u => u.1.chars.head? == some ':'
  let spans := Tests.TraceEnum.sAnchorProperty q ++ Tests.TraceEnum.sTagProperty q
  let closed := levelsOf s' != levelsOf s
  [closed,
   closed && !(parkOf s' == parkOf s && (propsOf s').drop 1 == propsOf s),
   s.flowLevel == 0 && hasKey && (bare || !sameLine),
   s.flowLevel == 0 && !bare && sameLine && keyOk s,
   spans.any fun x => x != surf i s']

/-- Per arm: at members, the steps from the cursor twin, the failures of each of the eleven fields, the five reaches;
then the same at non-members. -/
def row (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate 34 0)
  for i in rows do
    let off := if (Tests.TraceEnum.traces i).isEmpty then 17 else 0
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => arms.idxOf? a then
        if P868B.cursorB i s then
          t := t.modify a fun c => Id.run do
            let mut c := c.modify off (· + 1)
            for (b, j) in (fields i s s').zipIdx do c := c.modify (off + 1 + j) (· + (!b).toNat)
            for (b, j) in (reach i s s').zipIdx do c := c.modify (off + 12 + j) (· + b.toNat)
            return c
  return t.toList.map (·.toList)

/-- the first inputs (members `m` or not) with a step of the arm from the cursor twin that fails the `j`th field -/
def lost (rows : List String) (a : Arm) (j : Nat) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(Tests.TraceEnum.traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    armOf s == some a && P868B.cursorB i s && !(fields i s s').getD j true).take n

/-- no field fails, at members or not -/
def clean (t : List (List Nat)) : Bool :=
  t.all fun c => ((List.range 11).map (· + 1) ++ (List.range 11).map (· + 18)).all fun j => c.getD j 0 == 0

/-! ## Directed rows -/

/-- the two members that refuted item 954's first drafts: the run and the park where the property's line closes a
level, the tag's extent at `!!str` -/
def drafts : List String := ["k:\n  - &x\n!t a: b", "!!str x"]

/-- a property whose line closes one level or more, per arm -/
def closing : List String :=
  ["k:\n  - &x\n!t a: b", "k:\n  - !t\n&x a: b", "k:\n  - a\n&x b: c", "k:\n  - a\n!t b: c", "- - a\n- &x b",
   "- - a\n- !t b", "a:\n  b:\n    c: d\n&x e: f", "a:\n  b:\n    c: d\n!t e: f", "a:\n  b: c\n  &x d: e",
   "a:\n  b: c\n  !t d: e", "- a: b\n  &x c: d", "- a: b\n  !t c: d", "k:\n  - &x\n  - !t a", "k:\n- &x\n!t a: b",
   "a:\n  - &x\n  !t\nb: c", "a:\n  b: &x\n!t c: d", "a:\n  b: !t\n&x c: d", "? - a\n&x : b", "? a\n: - b\n!t c: d"]

/-- three properties on a line and across lines, in and outside flow; all of them refused, two of a kind on a node -/
def three : List String :=
  ["&x !t &y a", "!t &x !u a", "&x\n!t\n&y a", "&x !t\n&y a: b", "- &x !t &y a", "k: &x !t &y a", "[&x !t &y a]",
   "{&x !t &y a: b}", "[? &x !t &y a]", "&x !t &y : b", "&x &y &z a", "!t !u !v a"]

/-- every spelling of a tag in front of a node, a key, a break, a flow indicator and the end -/
def tags : List String :=
  (["!", "!t", "!tu", "!t:u", "!t%41", "!!str", "!!", "!<t:x>", "!<!t>", "!e!x", "!e!"].flatMap fun p =>
    [p, s!"{p} x", s!"{p} x: b", s!"{p} : b", s!"{p}\nx", s!"[{p}]", s!"[{p} x]", s!"[{p}, x]", s!"\{{p} x: b}", s!"- {p} x",
     s!"&a {p} x", s!"{p} &a x", s!"k: {p}\n&a :\n c\n"]).flatMap fun i => [i, "%TAG !e! x\n---\n" ++ i]

def directed : List String := drafts ++ closing ++ three ++ tags

#guard drafts.all fun i => !(Tests.TraceEnum.traces i).isEmpty
#guard clean (row directed)
-- the drafts' two failures are reached: a level closed with the park or the run moved; a reading short of the cursor
#guard (row ["k:\n  - &x\n!t a: b"]).map (fun c => (c.getD 12 0, c.getD 13 0)) == [(0, 0), (1, 1)]
#guard (row ["!!str x"]).map (fun c => (c.getD 0 0, c.getD 11 0, c.getD 16 0)) == [(0, 0, 0), (1, 0, 1)]

/-! ## The pinned population -/

/-- three properties, each of five spellings, at eleven places -/
def pop : Unit → List String := fun _ =>
  let ps := ["&a", "!t", "!!str", "!<t:x>", "!"]
  (ps.flatMap fun p => ps.flatMap fun q => ps.flatMap fun r =>
    [s!"{p} {q} {r} x", s!"{p} {q}\n{r} x: b", s!"{p}\n{q} {r} : b", s!"- {p}\n  {q} {r} x", s!"k:\n  - {p}\n{q} {r} a: b",
     s!"k: {p}\n{q} {r} :\n c\n", s!"[{p} {q} {r} x]", s!"[{p} {q}\n {r}, x]", s!"\{{p} {q} {r} x: b}", s!"[? {p} {q} {r} x]",
     s!"a:\n  b: {p}\n{q} {r} c: d"])

def expectedPop : List (List Nat) :=
  [[240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 40, 88, 100, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0],
   [360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 40, 112, 100, 180, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 30]]
def rowPop : Bool := row (pop ()) == expectedPop && clean (pop () |> row)

#guard rowPop

/-- item 962's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P962.collect
  let state ← IO.mkRef ({ category := "P963" } : Tests.TestCollector)
  check state "P963 D the directed inputs: no field of `PropBehind` and no extent fails at a step from a state on the cursor twin" (clean (row directed))
  check state "P963 P three properties at eleven places, 1375 inputs: 240 `anchor` and 360 `tag` steps, no field fails" rowPop
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P963
