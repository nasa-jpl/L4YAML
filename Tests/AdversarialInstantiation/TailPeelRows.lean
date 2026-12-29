module
public import Tests.AdversarialInstantiation.HeadPeelBareRows
public meta import Tests.AdversarialInstantiation.HeadPeelBareRows

/-!
# Item 971 — `TailPeel` on its own hypotheses, `HeadPeel .prop` and `PropStar`: rows before their proofs

`tailRow` asks `TailPeel`'s hypotheses reading by reading: a block step of `anchor` or `tag` with the facts of
`PropStep`, a reading of the head that stops in front of the property, and the tails and the stream's rest finishing it.
No membership and no cursor in front is asked.  `propRow` files the readings of `HeadPeel .prop` by park, `starRow` the
steps with a `*` behind the property.  Searches over the grammar's mirror and the Bool twin, neither proved against its
`Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P971
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.TraceEnum
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation.P954 (arms propAt)
open Tests.AdversarialInstantiation.P962 (parks peelAt)

/-- a block step of the two arms with every fact of `PropStep` and no `*` behind; and the block steps without -/
def asked (i : String) (s s' : ScannerState) : Bool := (propAt i s s').all id

/-- the readings `TailPeel` asks about: the head stops in front of the property, the tails and the rest finish -/
def stopsAt (i : String) (s : ScannerState) : List SurfPos :=
  let q := skipSep (surf i s)
  let fin := fun m => (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any (·.1.chars.isEmpty)
  (((P868B.blockHead i s (surf i s)).map (·.1)).eraseDups.filter fun m =>
    skipSep m == q && (m.col == 0 || m.chars.isEmpty || (levelsOf s).isEmpty)).filter fin

/-- one step: readings asked; of them at a line start, at the end, with no level open; finished with the tails reading
nothing; with no open mapping at the property's column; with no key saved there; then the conclusion, 1 where false -/
def tailAt (i : String) (s s' : ScannerState) : List Nat :=
  let q := skipSep (surf i s)
  let ms := stopsAt i s
  let still := fun m => (P868B.tails i s (levelsOf s) m).any fun b => b.1 == m && (P868B.rest m).any (·.1.chars.isEmpty)
  let level := (levelsOf s).any fun l => !l.isSeq && l.width == q.col
  [ms.length, ms.countP (·.col == 0), ms.countP (·.chars.isEmpty), if (levelsOf s).isEmpty then ms.length else 0,
    ms.countP still, if level then 0 else ms.length,
    if keyOk s' && s'.simpleKey.pos.col == q.col then 0 else ms.length,
    if !ms.isEmpty && !P868B.cursorB i s' then 1 else 0]

/-- per class `bare` and `prop`: block steps at members, those that fail a fact of `PropStep`, those with a reading
asked, then `tailAt` summed; the same at non-members -/
def tailRow (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate 22 0)
  for i in rows do
    let off := if (traces i).isEmpty then 11 else 0
    for (s, s') in (steps i).1 do
      if s.flowLevel == 0 && (armOf s).any arms.contains then
        let ok := asked i s s'
        let r := if ok then tailAt i s s' else List.replicate 8 0
        t := t.modify (front s) fun c => Id.run do
          let mut c := c.modify off (· + 1)
          c := c.modify (off + 1) (· + (!ok).toNat)
          c := c.modify (off + 2) (· + (r.headD 0 != 0).toNat)
          for (n, j) in r.zipIdx do c := c.modify (off + 3 + j) (· + n)
          return c
  return t.toList.map (·.toList)

/-- per park, the steps with a property in front from the cursor twin: members, non-members, `P962.peelAt` summed -/
def propRow (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 9 (Array.replicate 5 0)
  for i in rows do
    let off := if (traces i).isEmpty then 1 else 0
    for (s, s') in (steps i).1 do
      if front s == 1 && P868B.cursorB i s && (armOf s).any arms.contains then
        t := t.modify ((parks.idxOf? (parkOf s)).getD 8) fun c => Id.run do
          let mut c := c.modify off (· + 1)
          for (n, j) in (peelAt i s s').zipIdx do c := c.modify (2 + j) (· + n)
          return c
  return t.toList.map (·.toList)

/-- block steps with a `*` behind the property on its line: from the cursor twin, from off it -/
def starRow (rows : List String) : List Nat := Id.run do
  let mut r := [0, 0]
  for i in rows do
    for (s, s') in (steps i).1 do
      if s.flowLevel == 0 && (armOf s).any arms.contains then
        if ((surf i s').chars.dropWhile fun c => c == ' ' || c == '\t').head? == some '*' then
          r := r.modify (if P868B.cursorB i s then 0 else 1) (· + 1)
  return r

/-- the first inputs with a step whose conclusion fails, at members or not -/
def tailLost (rows : List String) (m : Bool) (n : Nat := 6) : List String :=
  (rows.filter fun i => (!(traces i).isEmpty) == m && (steps i).1.any fun (s, s') =>
    s.flowLevel == 0 && (armOf s).any arms.contains && asked i s s' && (tailAt i s s').getD 7 0 != 0).take n

/-- what stands in front of the next key: every way a level is open or closed at it, with and without a property run
of its own on an earlier line -/
def fronts : List String :=
  ["a: b\n", "k:\n", "k: # c\n", "k:\n\n # c\n", "k: &a\n", "k: !t\n", "k: &a !t\n", "k: &a # c\n", "k:\n  a: b\n",
   "k:\n  a: b\n  ", "k:\n  a:\n", "k:\n  a: &a\n", "k:\n  a: &a\n  ", "k:\n- a\n", "k:\n  - a\n", "k:\n  - &a\n", "k:\n- !t\n",
   "k:\n  - - &a\n", "k: |\n x\n", "k: [a]\n", "k: \"q\"\n", "k: *x\n", "? a\n", "? &a\n", "? a\n: b\n", "? a\n:\n",
   "? a\n: &a\n", "- k:\n  ", "- k: &a\n  ", "- a: b\n  ", "- k:\n    a: &a\n  ", "- - k: &a\n    ", "--- # c\nk: &a\n",
   "a\n...\nk: &a\n", " k: &a\n ", "&a\n", "- &a\n", "- &a\n  "]
def keys : List String :=
  ["&x v: w", "!t v: w", "&x : w", "!t :", "&x !t v: w", "&x \"q\": w", "&x [v]: w", "!!str v: w\n", "&x v: w\n  c: d",
   "&x v", "&x", "&x *b : w", "&x *b", "!t\nv: w", "&x v:\n- a"]
def pop : List String := fronts.flatMap fun f => keys.map (f ++ ·)

/-! ## Directed rows -/

/-- `TailPeel`'s hypotheses are met at a member, and its conclusion holds -/
def meets (i : String) (k : Nat) : Bool :=
  let r := (tailRow [i]).getD k []
  !(traces i).isEmpty && r.getD 3 0 != 0 && [1, 7, 8, 9, 10].all fun j => r.getD j 0 == 0
-- no property in front: the next key behind a finished node, an empty value, a closed level, a `?`
#guard ["a: b\n&x v: w", "k:\n!t v: w", "k:\n  a: b\n&x : w", "k:\n- a\n&x v: w", "? a\n&x v: w", "- k:\n  &x v: w"].all (meets · 0)
-- the run in front belongs to an empty value, an empty entry, an empty key
#guard ["k: &a\n&x v: w", "k: &a !t\n&x : w", "k:\n  a: &a\n!t v: w", "k:\n  - &a\n&x v: w", "? &a\n&x v: w",
  "- k: &a\n  &x v: w", "k: &a\n&x !t v: w"].all (meets · 1)
-- a `*` behind the property on its line is met from off the cursor twin only
#guard starRow ["k: &a\n&x *b", "&x *b : w", "- &x *b", "!t &x *b"] == [0, 4]
#guard starRow ["&x *b : c", "? &x *b : c", "? a\n: !t *b", "k:\n- &x  !t *b : c\n   z: w", "!t *b\nz: w"] == [0, 5]
/-- inside flow, the steps with a `*` behind the property: from the cursor twin, from off it -/
def starFlow (rows : List String) : List Nat := Id.run do
  let mut r := [0, 0]
  for i in rows do
    for (s, s') in (steps i).1 do
      if s.flowLevel != 0 && (armOf s).any arms.contains &&
          ((surf i s').chars.dropWhile fun c => c == ' ' || c == '\t').head? == some '*' then
        r := r.modify (if P868B.cursorB i s then 0 else 1) (· + 1)
  return r
#guard starFlow ["[&x *b : c]", "{!t *b : c}", "[? &x *b : c]", "{? !t *b}", "[&x !t *b]"] == [0, 5]

/-! `HeadPeel .prop` was false at non-members on the text as it stood until item 977: behind a property the park's
production opened a compact mapping at a column counted from the blanks, `!t`'s here, where the key saved at `&x` stands
left of it.  The first two are members, and read behind it; the others are off the cursor twin in front of the step now. -/
#guard propRow ["- &x !t k: v\n  z: w", "- &x  !t k: v\n  z: w"] |>.getD 5 [] |> (· == [2, 0, 0, 2, 0])
#guard ["- &x  !t k: v\n   z: w", "- !t  &x : v\n   z: w"].all fun i => (propRow [i]).getD 5 [] == [0, 0, 0, 0, 0]
#guard (propRow ["? &x  !t k: v\n   z: w"]).getD 6 [] == [0, 0, 0, 0, 0]

/-! ## The pinned population

570 inputs.  Empty: no non-member step meets `TailPeel`'s hypotheses; a stop is at a line start, never at the end or
with no level open; `propRow` has no step behind a `---`, a `...` or a directive here (the sweeps do, but behind a directive). -/

def expectedTail : List (List Nat) :=
  [[329, 0, 155, 155, 155, 0, 0, 0, 0, 0, 0, 226, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [219, 0, 154, 154, 154, 0, 0, 0, 0, 0, 0, 133, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def expectedProp : List (List Nat) :=
  [[11, 2, 0, 13, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [143, 0, 118, 25, 0], [39, 3, 27, 15, 0],
   [10, 0, 9, 1, 0], [9, 0, 0, 9, 0], [7, 0, 0, 7, 0]]

/-- item 962's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P962.collect
  let state ← IO.mkRef ({ category := "P971" } : Tests.TestCollector)
  check state "P971 T `TailPeel` on its own hypotheses, 570 inputs: 309 steps meet them, each at a line start with a mapping open at the property's column and a key saved there; the conclusion holds at every one" (tailRow pop == expectedTail)
  check state "P971 H the steps of `HeadPeel .prop` per park, 570 inputs: every finished reading of the head stops in front of the property (154) or is read behind it (70)" (propRow pop == expectedProp)
  check state "P971 S a `*` behind the property on its line, 74 block steps: none from the cursor twin" (starRow pop == [0, 74])
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P971
