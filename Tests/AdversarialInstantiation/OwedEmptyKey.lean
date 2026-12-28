module

public import Tests.AdversarialInstantiation.DoubleQuotedBareRows
public meta import Tests.AdversarialInstantiation.DoubleQuotedBareRows
public import L4YAML.Parser.Composition
public meta import L4YAML.Parser.Composition

/-!
# Item 955 — the empty implicit key's column behind properties, rowed before the edit

`BlockHead` read the `:` of an empty key at the column of the first property of the whole run.  Where an earlier line's
property belongs to the empty value in front (`k: &a⏎&b :⏎ c`), the key starts at the property on the cursor's line.
The texts compared are the switch `emptyKey` of `P943.Fix`.  Searches over the grammar's mirror: nothing here is proved
against `Cursor`, `Owed` or `TraceOf`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P955
open Tests.TraceEnum L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P943

/-- item 943's text; the saved key's column (item 955's text; item 977 adds `propNode`); the first property on the cursor's line; the
last property of the run; the saved key's column under a condition on the open levels -/
def before : Fix := {narrow with emptyKey := 0}
def saved : Fix := {narrow with emptyKey := 3}
def onLine : Fix := {narrow with emptyKey := 1}
def lastProp : Fix := {narrow with emptyKey := 2}
def openLevel : Fix := {narrow with emptyKey := 4}

def accepts (i : String) : Bool := (L4YAML.TokenParser.parseYamlRaw i).toOption.isSome
/-- traces; accepted by the parser; states off the cursor twin and off `Owed`'s under each text -/
def reading (i : String) (fxs : List Fix) : Nat × Bool × List (Nat × Nat) :=
  let ss := states i
  ((Tests.TraceEnum.traces i).length, accepts i,
    fxs.map fun fx => ((ss.filter (!cursorF fx i ·)).length, (ss.filter (!owedF fx i ·)).length))

/-- the nine refuter shapes: members off both twins as the text stood -/
def refuters : List String :=
  ["k: &a\n&b :\n c\n", "k: &a\n!t :\n c\n", "k: !t\n&b :\n c\n", "k: &a\n &b :\n  c\n", "k: &a # c\n&b :\n c\n",
   "? &a\n&b :\n c\n", "  &a\n &b :\n  c\n", "k: &a\n&b !t :\n c\n", "k: &a\n!t &b :\n c\n"]
/-- the member that refutes the last property's column -/
def refutesLast : String := "k: &a\n&b !t :\n c\n"
/-- a non-member newly on the cursor twin: the key would stand left of the open sequence -/
def newNonMember : String := "- &a\n!t :\n c\n"

/-- where the two texts can read differently: outside flow, behind a property, at another column or with no key saved -/
def differs (s : ScannerState) : Bool :=
  s.flowLevel == 0 && match (propsOf s).getLast? with
    | none => false
    | some t => !keyOk s || t.pos.col != s.simpleKey.pos.col
/-- non-member states off the cursor twin as the text stood and on it under `fx`: input, state's index, the arm just
taken, on `Owed`'s twin under `fx` -/
def newly (fx : Fix) (rows : List String) : List (String × Nat × Option Arm × Bool) := rows.flatMap fun i =>
  let ss := states i
  match (ss.zipIdx.filter fun (s, _) => differs s).filter fun (s, _) => !cursorF before i s && cursorF fx i s with
  | [] => []
  | l => if (Tests.TraceEnum.traces i).isEmpty then
      l.map fun (s, k) => (i, k, if k == 0 then none else (steps i).1[k - 1]?.bind (armOf ·.1), owedF fx i s) else []

-- the nine shapes: one trace, the parser accepts, one state off both twins as the text stood, none restated
#guard refuters.length == 9 && refuters.all fun i => reading i [before, saved] == (1, true, [(1, 1), (0, 0)])
-- the last property's column loses this member; the saved key's and the line's first property do not
#guard refuters.contains refutesLast && reading refutesLast [lastProp, saved, onLine] == (1, true, [(1, 1), (0, 0), (0, 0)])
-- the widening: no trace, the parser refuses; one state newly on the cursor twin, off `Owed`'s; off under the open-level text
#guard newly saved [newNonMember] == [(newNonMember, 3, some .tag, false)] && newly openLevel [newNonMember] == []
#guard let r := reading newNonMember [before, saved, openLevel]
  r.1 == 0 && !r.2.1 && r.2.2 == [(4, 4), (3, 4), (4, 4)]
#guard twinDiff twinIs (newNonMember :: refuters) == 0 && twinIs == {saved with propNode := true}

/-! ## The populations

Functions of `Unit`, so that no program that imports this file builds them at its start. -/

/-- a front and the text that closes its flow collection -/
def close (f c r e : String) : String :=
  if c.isEmpty then f ++ r ++ e else f ++ r ++ (e.dropEndWhile (· == '\n')).toString ++ "\n " ++ c
def places : List (String × String) :=
  [("", ""), ("a: b\n", ""), ("k: ", ""), ("k:\n  ", ""), ("k:\n", ""), ("a:\n  b: ", ""), ("- ", ""), ("- - ", ""),
   ("- k: ", ""), ("? ", ""), ("? a\n: ", ""), ("a\n...\n", ""), ("--- ", ""), ("---\n", ""), ("a\n---\n", ""),
   ("k: # d\n\n  ", ""), ("[", "]\n"), ("{", "}\n"), ("{k: ", "}\n"), ("- [a, ", "]\n")]
def between : List String := [" ", "\n", "\n ", "\n  ", "\n    ", " # c\n", " # c\n  ", "\n\n", "\n # c\n\n  "]
/-- two and three properties, on a line or over lines, comments and blank lines between -/
def runs : List String :=
  (["&a", "!t"].flatMap fun p => between.flatMap fun m => ["&b", "!u"].map fun q => p ++ m ++ q) ++
  (["&a", "!t"].flatMap fun p => between.flatMap fun m => ["&b", "!u"].flatMap fun q => between.map fun m' =>
    p ++ m ++ q ++ m' ++ (if q == "&b" then "!v" else "&d"))
def ends : List String :=
  [" :\n c\n", " :\n   c\n", " :\n - c\n", " : c\n", " :\n", " :\n # d\n\n  c\n", " x: c\n", " x :\n  c\n", " x\n",
   " \"q\": c\n", " [x]: c\n", " |\n  b\n", "\n - c\n", "\n x: c\n", "\n   x\n", "\n", ""]
def endsMore : List String :=
  ["\n: c\n", "\n  : c\n", "\n? x\n: c\n", "\n  ? x\n", "\n...\n", "\n---\nb\n", " *x\n", " *x : c\n", "\n- c\n", "\nx: c\n",
   " {x: y}\n", " 'q'\n", " >\n  b\n", "\t:\n c\n", " :\tc\n", " :\r\n c\r\n", " # e\n c\n", " # e\n", " : - c\n", " :\n- c\n",
   " : c\nz: d\n", " :\n c\nz: d\n", " :\n c: d\n e: f\n", " : |\n  b\n", " :\n &z c\n", " : &z\n  c\n", " :c\n", ": c\n"]
/-- 122,400: every place, run and end -/
def popPlaces (_ : Unit) : List String :=
  places.flatMap fun (f, c) => runs.flatMap fun r => ends.map fun e => close f c r e
/-- 332,640: more places and other ends -/
def popEnds (_ : Unit) : List String :=
  (places ++ [("a:\n  - ", ""), ("a:\n  b:\n    c: ", ""), ("a:\r\n  b: ", ""), ("- a: x\n  b: ", ""), ("? k: ", ""),
    ("- ? ", ""), ("%YAML 1.2\n--- ", ""), ("\uFEFFk: ", ""), ("&z k: ", ""), ("&z\nk: ", ""), ("[[", "]]\n"), ("{? ", "}\n"),
    ("[a: ", "]\n")]).flatMap fun (f, c) => runs.flatMap fun r => endsMore.map fun e => close f c r e
def pairs : List (String × String) := [("&a", "&b"), ("!t", "&b"), ("&a", "!v"), ("!t", "!v")]
/-- 26,208: the first property indented, the next lines at 0 to 5 columns -/
def popIndent (_ : Unit) : List String :=
  ["  ", "a\n...\n  ", "a\n...\n   ", "---\n  ", "a\n---\n   ", "a\n...\n---\n  ", "- - ", "- - - ", "a:\n  - - ", "? - ",
   "- - k: ", "# d\n  ", "a\n...\n# d\n  "].flatMap fun f =>
  ["\n", "\n ", "\n   ", "\n     ", " # c\n ", "\n\n    ", " "].flatMap fun m =>
  ["", "!u ", "&d ", "&d\n", "&d\n ", "!u\n   "].flatMap fun x => pairs.flatMap fun (p, q) =>
  [" :\n c\n", " :\n      c\n", " :\n       c: d\n", " : c\n", " :\n", " :\n - c\n", " :\n      - c\n", " x: c\n", " x\n",
   " : c\n     z: d\n", " : c\nz: d\n", " |\n        b\n"].map fun e => f ++ p ++ m ++ x ++ q ++ e
/-- 125,440: a sequence at its key's column, two and three levels closed by the last property's line -/
def popLevels (_ : Unit) : List String :=
  ["k:\n- ", "k:\n- - ", "a:\n  k:\n  - ", "a:\n- k: ", "a:\n- b:\n  - ", "a:\n b:\n  c: ", "a:\n b:\n  - ", "- a:\n   b: ",
   "- a:\n  - ", "? k:\n  - ", "? - ", "- ? k: ", "k:\n- a\n- ", "k:\n- a: ", "a: x\nk:\n- ", "- - k: ", "- - k:\n    - ",
   "--- \nk:\n- ", "a\n...\nk: ", "a\n...\nk:\n- ", "a\n...\n- k: ", "--- !z\nk: ", "k: [a]\nj: ", "? a\n: - ", "? a\n:\n- ",
   "k:\n-\n  ", "k: &z\n  j: ", "? &z\n  j: "].flatMap fun f =>
  ["\n", "\n ", "\n  ", "\n   ", "\n    ", "\n      ", " # c\n", "\n\n", "\n# c\n\n  ", " "].flatMap fun m =>
  ["", "!u ", "&d ", "&d\n", "&d\n ", "!u\n  ", "!u # c\n"].flatMap fun x => pairs.flatMap fun (p, q) =>
  [" :\n c\n", " :\n     c\n", " :\n         c\n", " : c\n", " :\n", " :\n- c\n", " :\n  - c\n", " :\n      - c\n", " x: c\n",
   " x\n", " : c\nz: d\n", " : c\n- d\n", " : c\n  - d\n", " : c\n  z: d\n", " |\n     b\n", "\n- c\n"].map fun e =>
    f ++ p ++ m ++ x ++ q ++ e
/-- 25,500: one to three properties behind tabs, blanks, finished nodes, indicators -/
def popTabs (_ : Unit) : List String :=
  ["", "k: ", "k:\n  ", "- ", "? ", "--- ", "a\n...\n", "? a\n: ", "a: b\n", "k:\n", "a:\n b:\n", "- a\n", "\t", "k:\t", "-\t",
   "a\n", "- k: a\n", "\"q\" ", "\"q\"\n", "&z a: b\n"].flatMap fun f =>
  ["", " ", "\t", "\n", "\n ", "\n\t", "\n  ", "&a", "&a ", "&a\n", "&a\n ", "&a\n\t", "a ", "[] ", "? ", "- ", ": "].flatMap fun m =>
  ["&b", "!t", "&b !u", "&b\t!u", "&b\n!u"].flatMap fun q =>
  ["", " :", ":", " :\n", " :\n c", " :\n  c", " :\n   c", " : c", "\t: c", " x: c", " x", " :\n - c", " : - c", "\n: c",
   "\n : c"].map fun e => f ++ m ++ q ++ e

/-- Members then non-members: inputs; states; off the cursor twin as the text stood, under `fx`, kept and lost, newly on;
the same four for `Owed`'s twin. -/
def table (fx : Fix) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 20 0
  for i in rows do
    let o := if (Tests.TraceEnum.traces i).isEmpty then 10 else 0
    t := t.modify o (· + 1)
    for s in states i do
      let c := cursorF before i s; let c' := cursorF fx i s
      let w := owedF before i s; let w' := owedF fx i s
      for (b, j) in [true, !c, !c', c && !c', !c && c', !w, !w', w && !w', !w && w'].zipIdx do
        if b then t := t.modify (o + 1 + j) (· + 1)
  return t.toList
def par {α} (rows : List String) (f : List String → α) (g : α → α → α) (z : α) (k : Nat := 64) : α :=
  ((parts rows k).map fun p => Task.spawn fun _ => f p).foldl (fun r t => g r t.get) z
def tablePar (fx : Fix) (rows : List String) : List Nat := par rows (table fx) addL (List.replicate 20 0)
/-- newly on the cursor twin at non-members: states; behind `anchor`; behind `tag`; on `Owed`'s twin -/
def newlyRow (fx : Fix) (rows : List String) : List Nat :=
  par rows (fun p => let l := newly fx p
    [l.length, l.countP (·.2.2.1 == some .anchor), l.countP (·.2.2.1 == some .tag), l.countP (·.2.2.2)]) addL [0, 0, 0, 0]
def pops : List (String × (Unit → List String)) :=
  [("places", popPlaces), ("ends", popEnds), ("indent", popIndent), ("levels", popLevels), ("tabs", popTabs)]

def rowTabs : Bool := tablePar saved (popTabs ()) ==
  [7186, 43268, 350, 0, 0, 350, 350, 0, 0, 350, 18314, 70643, 63024, 62960, 16, 80, 70643, 70643, 0, 0]
def rowNewly : Bool :=
  (pops.map fun (_, p) => newlyRow saved (p ())).foldl addL [0, 0, 0, 0] == [888, 413, 475, 0]

/-- item 956's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P956.collect
  let state ← IO.mkRef ({ category := "P955" } : Tests.TestCollector)
  check state "P955 M the empty key at the saved key's column, 25500 directed inputs: 43268 member states, 350 off the cursor twin and off `Owed`'s as the text stood, none restated, none kept and lost; 80 of 70643 non-member states newly on the cursor twin, 16 newly off, none moved on `Owed`'s" rowTabs
  check state "P955 A the non-member states newly on the cursor twin over the five directed populations, 632188 inputs: 888, behind `anchor` 413, behind `tag` 475, none on `Owed`'s" rowNewly
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P955
