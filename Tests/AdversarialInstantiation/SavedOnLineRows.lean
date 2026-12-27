module

public import Tests.AdversarialInstantiation.CloseKeyLineRows
public meta import Tests.AdversarialInstantiation.CloseKeyLineRows

/-!
# `SavedOnLine`'s rows

Every base close of a flow key whose open saved its own key, off a value's line and a sequence level's
column (`P960.SavedOnLine`'s opens), by the open's class, by whether the close and the next landing
stand on the open's line, and by what the mirror reads of the `:` there.  A search on Boolean mirrors,
not a proof; nothing here is a payer.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.SavedOnLineRows
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The asked rows of `closeKeyRest` behind an open that saved its key: (open's class, lines, what
the mirror reads).  `on the open's line`: the close and the next landing both stand on it, which is
`SavedOnLine`'s reach when a `:` is next. -/
def rowsOf (saved : Bool) (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut v := false
  let mut sv := false
  let mut vl := false
  let mut ol := 0
  let mut oc := ""
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        v := (p.simpleKeyAllowed && p.implicitValueLine == some p.line) || (p.simpleKeyAllowed &&
          (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false))
        sv := p.simpleKeyAllowed
        vl := p.implicitValueLine == some p.line
        ol := p.line
        oc := P957.owedClass s p
      if s.flowLevel != 0 && t.flowLevel == 0 && b && !v && sv == saved && (saved || !vl) then
        let q := P205.prepS t
        let ln := if t.line != ol then "the close on a later line"
          else if q.line != ol then "the landing on a later line" else "on the open's line"
        out := out ++ [s!"{oc} | {ln} | {if t.simpleKeyAllowed then "the key allowed behind the close" else P957.why t}"]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

def rows : String → List String := rowsOf true

/-- A key behind a tab or a document's start, in a run of blanks of either kind, at depth 0 and
inside a block mapping or sequence. -/
def fronts : List String :=
  ["\t", "\t ", " \t", "\t\t", "  \t ", "--- ", "---\t", "---  ", "--- \t", "...\n--- ", "... # c\n--- ",
   "a\n--- ", "a\r\n--- ", "a\r--- ", "a: b\n--- ", "- a\n--- ", "--- # c\n", "--- # c\n\t",
   "a: b\n\t", "a: b\r\n\t", "a: b\r\t ", "a:\n\t", "a:\n \t", "a:\n  b: c\n \t", "- a\n\t", "-\t", "- \t",
   "- a\r\n \t", "a:\n- b\n\t", "? \t", "?\t"]

/-- Flow keys nested one to three, on one line and over several. -/
def keys : List String :=
  ["[a]", "{a: b}", "[]", "{}", "[[a]]", "[[[a]]]", "{a: [b]}", "[{a: [b]}]", "[a, b]",
   "[a,\n b]", "[\n a\n ]", "[[a\n ]]", "[[[a]\n ]\n ]", "[a\r\n ,b]", "{a:\r b}", "{a: [b,\n c]}", "[\n\t]"]

def ends : List String :=
  [": b", "", ":", " : b", ":\n  b", "\n: b", ":\r\n  b", ": b\n", ": [c]: d", " # c", ":\tb", "\t: b"]

/-- The directed population that reaches `SavedOnLine`. -/
def saved : List String :=
  fronts.flatMap fun f => keys.flatMap fun k => ends.map fun e => f ++ k ++ e

/-- Per row label: (accepted, refused) inputs' rows, sorted. -/
def histOf (sv : Bool) (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ls := rowsOf sv r
    if ls.isEmpty then m else
    let ok := P869.cls r == 0
    ls.foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

def hist : List String → List (String × Nat × Nat) := histOf true

/-- The first `n` inputs with a row whose label contains `pat`. -/
def examples (sv : Bool) (pat : String) (n : Nat) (rs : List String) : List String :=
  (rs.filter fun r => (rowsOf sv r).any fun l => (l.splitOn pat).length > 1).take n

/-- The rows on the open's line the mirror clears by none of its deciders. -/
def stopsOf (sv : Bool) (rs : List String) : List (String × Bool) :=
  (rs.filter fun r => (rowsOf sv r).any fun l => P957.isStop l).map fun r => (r, P869.cls r == 0)

def stops : List String → List (String × Bool) := stopsOf true

/-- Item 957's pinned inputs. -/
def pinned : List String := P957.shapes ++ P957.opens ++ P957.named

#guard hist pinned ==
  [("a tab in the landing's run | on the open's line | no `:` next", 1, 0),
   ("a tab in the landing's run | on the open's line | the `:` refused (tabInIndentation)", 0, 6),
   ("on the park's line behind `---` | on the open's line | no `:` next", 1, 0),
   ("on the park's line behind `---` | on the open's line | the `:` refused (contentOnDocumentStartLine)", 0, 2),
   ("on the park's line behind `---` | the close on a later line | the `:` refused (invalidImplicitKey)", 0, 2)]

#guard stops pinned == []

/-- One front in six, one key in four: the pinned part of `saved` (the whole is the sweep's). -/
def savedPinned : List String :=
  ["\t", "--- ", "...\n--- ", "a: b\n\t", "- \t", "--- \t"].flatMap fun f =>
    ["[a]", "{a: b}", "[[[a]]]", "[a,\n b]"].flatMap fun k => ends.map fun e => f ++ k ++ e

#guard (stopsOf true savedPinned, stopsOf false savedPinned, stopsOf false P960.unsaved) == ([], [], [])

/-! ## The disjuncts of `KeyOpenOwed` at a saved key, priced by rows (a search)

Off a level's column no population built for it reaches a finished node at the cursor, a park at a
line's start, a landing at or left of the level or `directivesPresent` at an owed open: those inputs
are refused before the open, stand at a level's column (where only the white run is owed) or at a
sequence level's column.  Not reached is not evidence that the disjunct is empty. -/

/-- The sides of `KeyOpenOwed` the deciders read at a base open, each by name (all that hold, not
the first), whatever the level. -/
def rawSides (s p : ScannerState) : List String :=
  (if s.directivesPresent then ["directivesPresent"] else []) ++
  (if s.col != 0 && p.col + s.offset == s.col + p.offset then ["white run on the park's line"] else []) ++
  (if !P278.noTabB p then ["tab in the run"] else []) ++
  (if s.offset != 0 && P269.finLastB s then ["finished node at the cursor"] else []) ++
  (if s.col == 0 && !s.allowDirectives then ["park at a line's start"] else []) ++
  (if decide ((p.col : Int) ≤ p.currentIndent) then ["at or left of the level"] else []) ++
  (if p.peek? == some '&' || p.peek? == some '!' then ["`&`/`!` at the landing"] else []) ++
  (if P278.propB s then ["a property behind the park"] else [])

/-- The disjuncts of `KeyOpenOwed` among them: at a level's column only the white run counts
(`KeyStayResidue`). -/
def disjuncts (s p : ScannerState) : List String :=
  (rawSides s p).filter fun d => !(P278.topB p || P278.seqTopB p) || d == "directivesPresent" ||
    d == "white run on the park's line" || d == "tab in the run"

/-- Per disjunct at an open that saved its key off a value's line and a sequence level's column
(`SavedOnLine`'s opens): `open` rows, one per such open, with the level and whether the walk's flag
calls it owed; and for the owed ones `close` rows, by lines and by what the mirror reads of the `:`. -/
def disjRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut ds : List String := []
  let mut ol := 0
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        let v := (p.implicitValueLine == some p.line) ||
          (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
        let fl := P287.nextFlag s b t
        let lv := if P278.topB p || P278.seqTopB p then "at a level's column" else "off a level's column"
        ds := []
        ol := p.line
        if p.simpleKeyAllowed && !v then
          out := out ++ (rawSides s p).map fun d => s!"{d} | open {lv}, {if fl then "owed" else "not owed"}"
          if fl then
            ds := disjuncts s p
            if ds.isEmpty then ds := ["no named disjunct"]
        else
          out := out ++ (rawSides s p).map fun d => s!"{d} | open {lv}, the key not saved or on a value's line"
      if s.flowLevel != 0 && t.flowLevel == 0 then
        let q := P205.prepS t
        let ln := if t.line != ol || q.line != ol then "off the open's line" else "on the open's line"
        let w := if t.simpleKeyAllowed then "the key allowed behind the close" else P957.why t
        out := out ++ ds.map fun d => s!"{d} | {ln} | {w}"
        ds := []
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

def dKeys : List String := ["[a]", "{a: b}", "[[a]]", "[]", "[a,\n b]"]
def dEnds : List String := [": b", "", ":", " : b", ":\n  b", "\n: b", ": b\n", " # c"]
def mk (fs : List String) : List String := fs.flatMap fun f => dKeys.flatMap fun k => dEnds.map fun e => f ++ k ++ e

/-- A directive, with and without its `---`, in front of a flow key. -/
def dirs : List String := mk
  ["%YAML 1.2\n---\n", "%YAML 1.2\n--- ", "%TAG ! x\n---\n", "%YAML 1.2\n", "%TAG !e! x\n", "%TAG !e! x\n--- \t",
   "%YAML 1.2\n---\n\t", "%FOO\n---\n", "%FOO\n", "%YAML 1.2\n--- # c\n", "a\n...\n%YAML 1.2\n---\n", "%YAML 1.2\n\t", "%YAML 1.2\n "]

/-- A flow key at or left of an open block level. -/
def lefts : List String := mk
  ["a:\n  b: c\n ", "a:\n  b: c\n", "- a\n", "- - a\n ", "- - a\n", "a:\n  - b\n ", "a:\n  - b\n", "a:\n    b\n  ",
   "- a:\n    b\n ", "- a: b\n", "- a: b\n ", "a:\n- b\n", "? a\n", "? a\n: b\n", "  a: b\n", "  a: b\n ", "- a\n ", " - a\n", "a:\n    - b\n  ", "a:\n  b:\n    c\n ", "- a:\n    - b\n  ", "- - a\n  - b\n ",
   "a:\n  b: c\n\t", "- a\n\t", "  a: b\n\t"]

/-- A flow key at a line's start (and off it) behind a finished node. -/
def fins : List String := mk
  ["a\n", "'a'\n", "\"a\"\n", "[a]\n", "{a: b}\n", "a\n\n", "a # c\n", "a\r\n", "a\r", "&x a\n", "!t a\n", "|\n a\n",
   "--- a\n", "--- |\n a\n", "a\n ", "a\n\t", "[a]\n ", "--- [a]\n", "a: b\n", "a: b\n ", "- a\n  ", "a:\n  b\n",
   "a:\n  b\n  ", "--- a\n  ", "a\n...\n", "a\n---\n", "[a] ", "a ", "'a' ", "'a'", "- 'a'\n  ", "a:\n  'b'\n  ", "a: 'b'\n  ", "- [a]\n  ", "- 'a'\n ", "--- 'a'\n  ",
   "'a'\n  ", "- 'a' ", "a: 'b' ", "- |\n  a\n  ", "a: !t\n  'b'\n  ", "- a: 'b'\n   ", "? 'a'\n  ", "- ? 'a'\n   "]

/-- A flow key behind a park at a line's start. -/
def parks : List String := mk
  ["---\n", "a:\n", "-\n", "?\n", "--- \n", "...\n---\n", "a:\n\n", "- a\n-\n", "&x\n", "!t\n", "---\n\n", "--- # c\n",
   "a: # c\n", "a:\n ", "-\n ", "?\n ", "---\n ", "&x\n ", "a:\r\n", "a:\r", "- a\n- ", "a: b\nc:\n", "a:\n  b:\n", "a:\n  b:\n  ", "a:\n  b:\n   ", "a: |\n b\n", "- |\n a\n", "--- |\n a\n", "|\n a\n", "-   a: |\n      b\n  ",
   "- |\n a\n ", "a: |\n b\n ", "- - |\n   a\n ", "? |\n a\n ", "--- >\n a\n ", "- a: |\n    b\n ", "a:\n  - |\n   b\n "]

/-- A property directly in front of a flow key: on the key's line, on the previous line, behind a
tab and behind `---`. -/
def props : List String := mk
  ["&x ", "!t ", "&x !t ", "!t &x ", "&x\n", "!t\n", "&x !t\n", "&x\n ", "!t\n  ", "\t&x ", "\t!t ", "--- &x ", "--- !t ",
   "---\t&x ", "--- &x\n", "--- !t\n ", "--- &x !t ", "&x\t", "!t\t", "&x", "!t", "! ", "!", "&x # c\n", "&x\r\n", "!t\r",
   "a: &x ", "a:\n  &x ", "a:\n  &x\n  ", "- &x ", "- !t\n  ", "- &x\n", "a: !t\n", "? &x ", "? &x\n", "&x !t\n&y ",
   "a:\n  !t\n ", "- - &x\n ", "!!str ", "!<x> ", "!e!t "]

def dHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (disjRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- On the open's line, the mirror clears the `:` by none of its deciders. -/
def dStops (rs : List String) : List (String × Bool × List String) :=
  (rs.filterMap fun r =>
    let ls := (disjRows r).filter fun l => (l.splitOn "on the open's line").length > 1 && P957.isStop l
    if ls.isEmpty then none else some (r, P869.cls r == 0, ls))

#guard ([dirs, lefts, fins, parks, props].map fun rs => (rs.length, (rs.filter (P869.cls · == 0)).length)) ==
  [(520, 180), (1000, 136), (1760, 266), (1480, 770), (1640, 881)]

/-- The rows at an owed open, and the sides read at an open the walk does not owe, by count
(the full table is `lake exe savedonlinesweep disj POP`, read twice). -/
def dSummary (rs : List String) : List (String × Nat × Nat) :=
  (dHist rs).filter fun e => (e.1.splitOn " | open ").length > 1

#guard [dirs, lefts, fins, parks, props].map dSummary ==
  [[("tab in the run | open off a level's column, owed", 20, 60),
      ("white run on the park's line | open off a level's column, owed", 20, 60)],
    [("at or left of the level | open at a level's column, not owed", 116, 124),
      ("at or left of the level | open off a level's column, the key not saved or on a value's line", 0, 120),
      ("finished node at the cursor | open at a level's column, not owed", 116, 124),
      ("finished node at the cursor | open off a level's column, the key not saved or on a value's line", 0, 120)],
    [("at or left of the level | open at a level's column, not owed", 40, 40),
      ("finished node at the cursor | open at a level's column, not owed", 40, 40),
      ("white run on the park's line | open off a level's column, not owed", 0, 40),
      ("white run on the park's line | open off a level's column, owed", 0, 40)],
    [("a property behind the park | open off a level's column, not owed", 90, 30),
      ("at or left of the level | open at a level's column, not owed", 196, 204),
      ("at or left of the level | open off a level's column, the key not saved or on a value's line", 0, 120),
      ("finished node at the cursor | open at a level's column, not owed", 20, 20),
      ("finished node at the cursor | open off a level's column, the key not saved or on a value's line", 0, 40),
      ("park at a line's start | open at a level's column, not owed", 20, 20),
      ("park at a line's start | open off a level's column, the key not saved or on a value's line", 0, 40),
      ("white run on the park's line | open off a level's column, not owed", 26, 14)],
    [("a property behind the park | open at a level's column, not owed", 40, 40),
      ("a property behind the park | open off a level's column, not owed", 388, 132),
      ("a property behind the park | open off a level's column, the key not saved or on a value's line", 453, 427),
      ("at or left of the level | open at a level's column, not owed", 40, 40),
      ("at or left of the level | open off a level's column, the key not saved or on a value's line", 0, 40),
      ("finished node at the cursor | open off a level's column, the key not saved or on a value's line", 20, 20),
      ("tab in the run | open off a level's column, the key not saved or on a value's line", 90, 110),
      ("white run on the park's line | open off a level's column, the key not saved or on a value's line", 453, 387)]]

#guard [dirs, lefts, fins, parks, props].map dStops == [[], [], [], [], []]

/-! ## `Owed`'s new conjunct: the open's own step (a search)

`Owed` now says the open's scan step succeeded and entered a flow collection.  At every base landing
on `[` or `{`: (landings, the step entered a flow collection, the step was refused).  The third
count is what the conjunct removes from `Owed`'s reach; in an accepted input it is 0 by the scan. -/

/-- The preprocess succeeds and lands on a flow open. -/
def landsOnOpen (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) => c == '[' || c == '{'
  | _ => false

def stepRow (r : String) : Nat × Nat × Nat := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : Nat × Nat × Nat := (0, 0, 0)
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let here := s.flowLevel == 0 && landsOnOpen s
    match scanNextToken s with
    | .ok (some t) =>
      if here then out := (out.1 + 1, out.2.1 + (if t.flowLevel != 0 then 1 else 0), out.2.2)
      s := t
    | .ok none => fuel := 0
    | .error _ =>
      if here then out := (out.1 + 1, out.2.1, out.2.2 + 1)
      fuel := 0
  return out

/-- In accepted and in refused inputs. -/
def stepTally (rs : List String) : (Nat × Nat × Nat) × (Nat × Nat × Nat) :=
  rs.foldl (fun a r =>
    let (n, k, e) := stepRow r
    if P869.cls r == 0 then ((a.1.1 + n, a.1.2.1 + k, a.1.2.2 + e), a.2)
    else (a.1, (a.2.1 + n, a.2.2.1 + k, a.2.2.2 + e))) ((0, 0, 0), (0, 0, 0))

/-- The refused opens, by the error. -/
def stepErrs (rs : List String) : List (String × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat)) r => Id.run do
    let mut s := StreamBridge.scanSeed r
    let mut m := m
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      match scanNextToken s with
      | .ok (some t) => s := t
      | .ok none => fuel := 0
      | .error e =>
        if s.flowLevel == 0 && landsOnOpen s then
          let k := P260.kind e ++ (if (disjuncts s (P205.prepS s)).isEmpty then ", no disjunct read" else
            ", read: " ++ ", ".intercalate (disjuncts s (P205.prepS s)))
          m := if m.any (·.1 == k) then m.map fun x => if x.1 == k then (x.1, x.2 + 1) else x else m ++ [(k, 1)]
        fuel := 0
    return m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- 957's and 960's populations that pin `Owed`. -/
def owedPops : List (List String) :=
  [P957.shapes, P957.opens, P957.named, P960.pop, P960.unsaved, saved, P960.markers]

-- No accepted input has a refused open; the only refused opens are five in `opens`, behind a
-- finished node on the previous line (`"b"⏎[c]: d`), refused by `invalidBareDocument`.
#guard owedPops.map stepTally ==
  [((0, 0, 0), 3, 3, 0), ((25, 25, 0), 18, 13, 5), ((4, 4, 0), 5, 5, 0), ((1007, 1007, 0), 3409, 3409, 0),
   ((92, 92, 0), 1564, 1564, 0), ((844, 844, 0), 3653, 3653, 0), ((75, 75, 0), 609, 609, 0)]
#guard owedPops.map stepErrs ==
  [[], [("invalidBareDocument, read: finished node at the cursor", 3),
        ("invalidBareDocument, read: finished node at the cursor, park at a line's start", 2)],
   [], [], [], [], []]
#guard (P957.opens.filter fun r => (stepRow r).2.2 != 0) ==
  ["a: \"b\"\n [c]: d", "- \"b\"\n [c]: d", "\"b\"\n[c]: d", "--- |\n x\n[b]: c", "--- >\n x\n[b]"]

-- Item 960's `docStartLine` conjunct on `saved`: every owed close keeps it (a search).
#guard (P960.docTally saved, saved.length) == (((738, 738), 3507, 3507), 6324)

/-! ## The skeleton: `SavedOnLine` by disjunct (route compiles, not a payment; four OPEN) -/

open P957 P960
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.CouplingBridge

/-- A landing a base open owed the key's state at, by the side `R` of the park and the landing. -/
def OwedBy (R : ScannerState → ScannerState → Prop) (input : String) (p : ScannerState) : Prop :=
  ∃ sc0 c, ScanPrefix input sc0 ∧ sc0.flowLevel = 0 ∧
    scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ R sc0 p ∧
    ∃ s1, scanNextToken sc0 = .ok (some s1) ∧ 1 ≤ s1.flowLevel

/-- `SavedOnLine` with the open owed by `R` alone. -/
def SavedOnLineBy (R : ScannerState → ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', OwedBy R input p →
    (p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    p.simpleKey.pos.line = p.line → KeyKept q → False

/-- A side of `KeyOpenOwed` with what the open owes behind a property's step, which `KeyOpenOwed`
states beside every side.  Kept so that no side asks more than `Owed` gives; no row needs it. -/
def Side (input : String) (R : ScannerState → ScannerState → Prop) (sc p : ScannerState) : Prop :=
  R sc p ∧ (PropStepClear input sc → PropOpenOwed sc p)

/-- The landing stands off every level's column. -/
def OffLevel (p : ScannerState) : Prop :=
  (¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ ¬ SeqTop p

/-- **The measured sample: `directivesPresent` at a base open is empty.**  The flow dispatch runs
only behind `scanNextToken_checkNoPendingDirectives` (`step_kind`'s flow side says so), and the
preprocess keeps the flag. -/
lemma savedOnLine_directives (input : String) :
    SavedOnLineBy (fun sc _ => sc.directivesPresent = true) input := by
  intro p _ _ _ ⟨sc0, c, _, h0, hp, hd, s1, h_ok, h1⟩
  obtain ⟨p', c', hp', hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by simpa using hp'.symm.trans hp
  have hdp := L4YAML.Proofs.ScanStrictCoupling.preprocess_some_directivesPresent hp
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = sc0.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hdir⟩ | hm | ⟨hf, -⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hdir; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · rw [hdp, hd] at hf; cases hf
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- **`SavedOnLine` off its four open disjuncts.**  A reduction: `directivesPresent` is the proved
sample, the `&`/`!` side of `KeyResidue` contradicts its own branch of `KeyOpenResidue` (it asks for
the level the branch denies); none of the four is proved. -/
lemma savedOnLine_of_disjuncts {input : String}
    (W : SavedOnLineBy (Side input fun sc p => KeyWhiteRun sc p ∧ (OffLevel p → CompactGuard sc p)) input)
    (F : SavedOnLineBy (Side input fun sc p => OpenFinished ⟨input.toList, 0⟩ sc ∧ OffLevel p) input)
    (S : SavedOnLineBy (Side input fun sc p => (∃ sp, ScannerSurfCorr sc sp ∧ sp.col = 0 ∧ sc.allowDirectives = false) ∧
      OffLevel p) input)
    (L : SavedOnLineBy (Side input fun _ p => (p.col : Int) ≤ p.currentIndent ∧ OffLevel p) input) :
    SavedOnLine input := by
  intro p s' q s'' ⟨sc0, c, path, h0, hp, hr, hs⟩
  rcases hr with hd | ⟨hres, ho⟩
  · exact savedOnLine_directives input p s' q s'' ⟨sc0, c, path, h0, hp, hd, hs⟩
  rcases hres with ⟨hres', hw⟩ | ⟨hn1, hn2, hk | hl⟩
  · exact W p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨hw, fun h => (hres'.elim h.1 h.2).elim⟩, ho⟩, hs⟩
  · rcases hk with f | st | ⟨w, g⟩ | ⟨-, -, hm⟩
    · exact F p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨f, hn1, hn2⟩, ho⟩, hs⟩
    · exact S p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨st, hn1, hn2⟩, ho⟩, hs⟩
    · exact W p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨w, fun _ => g⟩, ho⟩, hs⟩
    · exact absurd hm hn1
  · exact L p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨hl, hn1, hn2⟩, ho⟩, hs⟩

/-! ## The four open facts, each split at the landing (skeletons; nothing proved)

The `:` of `SavedOnLine` is refused by one of two reads at the landing: the `---` marker on its line
(`scanValueValidate`, `contentOnDocumentStartLine`) or a tab in the white run in front of the saved
key (`scanValueIndentTabCheck`, `tabInIndentation`).  `ColonRefused` is the consumer, shared by the
four; `LandingReads R` is the producer for the side `R`: an owed open by `R` that saved its key on
its own line reads one of the two, or does not exist. -/

/-- What the `:` reads at the landing of a saved key. -/
def ColonReads (input : String) (p : ScannerState) : Prop :=
  p.markerOnLine = true ∨
    ScannerState.hasTabInPrecedingWhitespaceLoop input p.simpleKey.pos.offset p.simpleKey.pos.offset = true

/-- The consumer, PROVED by item 979 (`colonRefused`).  Narrowed to a key on the `:`'s line: with the
key on an earlier line the tab read is refused as a multi-line implicit key, which is outside this
statement and has no lemma found by search.  `KeyKept` is not a hypothesis: neither half reads it. -/
def ColonRefused (input : String) : Prop :=
  ∀ p s' q s'', ColonReads input p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    q.simpleKey.pos.line = q.line → False

/-- A state of the scan holds the input. -/
lemma input_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    s.input = input := by
  induction path with
  | seed => exact (L4YAML.Proofs.CursorReplay.scanSeed_cur input).2
  | step hp hs ih =>
    obtain ⟨sp, hc⟩ := corr_of_prefix hp
    rw [scanNextToken_input hc hs, ih]

/-- The marker's refusal as the sample needs it: no library lemma states it; proved below (`markerRefuses`). -/
def MarkerRefuses : Prop :=
  ∀ s : ScannerState, scanValueValidate s = .ok () → s.inFlow = false → s.markerOnLine = false

/-- The measured sample (item 979): `ColonRefused` from the marker's refusal.  The tab side is the
library's `scanValue_tab_keyrun_ne`. -/
lemma colonRefused_of_marker (hM : MarkerRefuses) (input : String) : ColonRefused input := by
  intro p s' q s'' hR path' h0' he hdoc hq hi hqk hposs h_cl h_kl
  have hv := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hi.2
  generalize hq' : (if q.allowDirectives then
    { q with allowDirectives := false, documentEverStarted := true } else q) = q' at hv
  have hf : q'.inFlow = false := by
    have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s' q ':' hq
    subst hq'; unfold ScannerState.inFlow; split <;> simp <;> omega
  have hk : q'.simpleKey = q.simpleKey := by subst hq'; split <;> rfl
  have hl : q'.line = q.line := by subst hq'; split <;> rfl
  rcases hR with hm | ht
  · have hd : q'.docStartLine = p.docStartLine := by
      rw [← hdoc, ← L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine s' q ':' hq]
      subst hq'; split <;> rfl
    obtain ⟨h_fl, _, h_ln, _⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_scan_fields q'
    have := hM _ (L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok hv) (by rw [h_fl]; exact hf)
    have hc : (scanValueClearKey q').docStartLine = q'.docStartLine := by
      unfold scanValueClearKey; split <;> (try split) <;> (try split) <;> rfl
    unfold ScannerState.markerOnLine at this hm
    rw [hc, h_ln, hd, hl, h_cl, hm] at this
    exact absurd this (by simp)
  · have hin : q'.input = input := by
      rw [← input_of_prefix path', ← L4YAML.Proofs.TabIndentBridge.preprocess_input hq]
      subst hq'; split <;> rfl
    exact L4YAML.Proofs.StreamAccum.scanValue_tab_keyrun_ne hf (by rw [hk]; exact hposs)
      (by rw [hk, hl]; exact h_kl) (by rw [hin, hk, hqk, he]; exact ht) hv

/-- The marker's refusal, off the validate's join points one at a time (inlining them all at once
exceeds `simp`'s step limit).  Moves to the library with its caller at payment. -/
lemma markerRefuses : MarkerRefuses := by
  intro s h hf
  cases hm : s.markerOnLine with
  | false => rfl
  | true =>
    unfold scanValueValidate at h
    extract_lets a b c d e f g k at h
    iterate 8
      all_goals ((repeat' split at h) <;> first
        | (simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h; done)
        | simp only [a] at h | simp only [b] at h | simp only [c] at h | simp only [d] at h
        | simp only [e] at h | simp only [f] at h | simp only [g] at h | simp only [k] at h | skip)
    all_goals simp_all

/-- `ColonRefused`, proved (item 979).  `SavedOnLine` still waits for the four producers. -/
lemma colonRefused (input : String) : ColonRefused input := colonRefused_of_marker markerRefuses input

/-- OPEN, the producer for the side `R`. -/
def LandingReads (R : ScannerState → ScannerState → Prop) (input : String) : Prop :=
  ∀ p, OwedBy R input p → (p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) →
    p.simpleKey.pos.line = p.line → ColonReads input p

/-- A side of `SavedOnLine` off its consumer and its producer. -/
lemma savedOnLineBy_of_reads {R : ScannerState → ScannerState → Prop} {input : String}
    (hC : ColonRefused input) (hL : LandingReads R input) : SavedOnLineBy R input := by
  intro p s' q s'' hO hP path' h0' he _ _ hdoc hq hi hqk hposs h_cl h_kl _
  exact hC p s' q s'' (hL p hO hP h_kl) path' h0' he hdoc hq hi hqk hposs h_cl
    (by rw [hqk, he, h_cl]; exact h_kl)

/-- `ColonReads`, decided. -/
def colonReadsB (r : String) (p : ScannerState) : String :=
  match p.markerOnLine, ScannerState.hasTabInPrecedingWhitespaceLoop r p.simpleKey.pos.offset p.simpleKey.pos.offset with
  | true, true => "marker and tab" | true, false => "marker" | false, true => "tab" | false, false => "NEITHER"

/-- `LandingReads`' rows (a search): per owed open that saved its key on its own line, off a value's
line and a sequence level's column, the disjuncts the deciders read and what `ColonReads` reads. -/
def readRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        let v := (p.implicitValueLine == some p.line) ||
          (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
        if p.simpleKeyAllowed && !v && P287.nextFlag s b t && p.simpleKey.pos.line == p.line then
          let ds := disjuncts s p
          out := out ++ (if ds.isEmpty then ["no named disjunct"] else ds).map fun d => s!"{d} | {colonReadsB r p}"
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

def readHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (readRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- Inputs with an owed landing where `ColonReads` reads neither. -/
def readStops (rs : List String) : List (String × Bool) :=
  rs.filterMap fun r => if (readRows r).any (fun l => (l.splitOn "NEITHER").length > 1) then some (r, P869.cls r == 0) else none

#guard [pinned, savedPinned, dirs, lefts, fins, parks, props].map readHist ==
  [[("tab in the run | tab", 1, 6), ("white run on the park's line | marker", 1, 4),
    ("white run on the park's line | tab", 0, 2)],
   [("tab in the run | marker and tab", 8, 40), ("tab in the run | tab", 16, 80),
    ("white run on the park's line | marker", 16, 80), ("white run on the park's line | marker and tab", 8, 40),
    ("white run on the park's line | tab", 8, 40)],
   [("tab in the run | marker and tab", 10, 30), ("tab in the run | tab", 10, 30),
    ("white run on the park's line | marker", 10, 30), ("white run on the park's line | marker and tab", 10, 30)],
   [], [("white run on the park's line | marker", 0, 40)], [], []]

-- No owed landing reads neither (a search: the other three sides are not reached at all).
#guard ([pinned, savedPinned, dirs, lefts, fins, parks, props].map readStops) == [[], [], [], [], [], [], []]

/-- The same rows without the walk's flag: every base open that saved its key on its own line. -/
def rawReadRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        let v := (p.implicitValueLine == some p.line) ||
          (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
        if p.simpleKeyAllowed && !v && p.simpleKey.pos.line == p.line then
          out := out ++ (rawSides s p).map fun d =>
            s!"{d} | {if P287.nextFlag s b t then "owed" else "not owed"} | {colonReadsB r p}"
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

def rawHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    ((rawReadRows r).filter fun l => (l.splitOn "NEITHER").length > 1).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

-- The white run alone is not enough: behind a `-` / `?` on the landing's line an ACCEPTED input saves
-- its key and reads neither (the mirror's reading).  `CompactGuard` is what excludes it, so the
-- white side carries it.
#guard (["- [a]: b", "- [a]", "? [a]: b", "a:\n  - [b]: c", "- - [a]: b"].map fun r => (P869.cls r == 0, rawReadRows r)) ==
  List.replicate 5 (true, ["white run on the park's line | not owed | NEITHER"])

-- Behind a property on the landing's line the key is not allowed at the landing: no row here
-- (`UnsavedOnLine`'s opens).
#guard (["&x [a]: b", "!t [a]: b", "- &x [a]: b"].map fun r => (P869.cls r == 0, rawReadRows r)) ==
  List.replicate 3 (true, [])

-- Every base open that reads neither is one the walk does not owe.
#guard ([pinned, savedPinned, dirs, lefts, fins, parks, props].map fun rs =>
  ((rawHist rs).filter fun e => (e.1.splitOn "not owed").length == 1).length) == [0, 0, 0, 0, 0, 0, 0]

/-- The white run / tab side.  Would read `KeyWhiteRun`'s two shapes: the tab shape gives the tab
read off `GStar SSWhite` and the corr of the landing; the park's-line shape with `CompactGuard`
gives `RunTab` (a tab again) or a park not behind an entry.  Missing: at a park behind neither an
entry nor a finished node, that the last token is `---` on the landing's line
(`MarkerLine.of_docStart` is its only library relative), and the saved key standing at the landing. -/
def WhiteReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => KeyWhiteRun sc p ∧ (OffLevel p → CompactGuard sc p)) input

/-- The finished-node side, off a level's column.  Expected empty: behind a finished node a saved
key right of the level is refused by the open's own step (`invalidBareDocument` in the rows).
Would read `OpenFinished`'s `FinishedLast`, `step_kind`'s flow side.  Missing: an inversion of the
flow open's dispatch to its bare-document check; nothing in the library states it. -/
def FinishedReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => OpenFinished ⟨input.toList, 0⟩ sc ∧ OffLevel p) input

/-- The line-start side, off a level's column.  Expected empty for the same reason as the
finished-node side when the park is behind a node; behind `---` or a directive's end the landing
reads the marker.  Missing: the same inversion, and the park's last token by cases. -/
def StartReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => (∃ sp, ScannerSurfCorr sc sp ∧ sp.col = 0 ∧ sc.allowDirectives = false) ∧
    OffLevel p) input

/-- The at-or-left side, off a level's column.  Expected empty: the open's preprocess unwinds the
levels right of the landing, so the landing at or left of the level stands at a level's column, at
a sequence level's column or left of every level (the root).  Would read the unwind's shape
(`preprocess_some_savedKey_shape`, the `levelsOf` lemmas).  Missing: the root case, a landing left
of every level with a key saved. -/
def LeftReads (input : String) : Prop :=
  LandingReads (Side input fun _ p => (p.col : Int) ≤ p.currentIndent ∧ OffLevel p) input

/-- **`SavedOnLine` off five open facts**: the consumer and one producer per side.  Route compiles,
not a payment. -/
lemma savedOnLine_of_reads {input : String} (hC : ColonRefused input) (W : WhiteReads input)
    (F : FinishedReads input) (S : StartReads input) (L : LeftReads input) : SavedOnLine input :=
  savedOnLine_of_disjuncts (savedOnLineBy_of_reads hC W) (savedOnLineBy_of_reads hC F)
    (savedOnLineBy_of_reads hC S) (savedOnLineBy_of_reads hC L)

/-! ## `ColonRefused`'s rows (a search; NOT filtered by the walk's owed flag)

Every base state of the scan whose preprocess lands on a `:` with its key possible and kept, whatever
opened before it: what `ColonReads` reads there (through `s'.docStartLine`, `q.line` and the key, as
the statement does) against what the step does.  A stop is a read with the step passing. -/

def keyKeptB (q : ScannerState) : Bool :=
  match q.explicitKeyLine with
  | none => true
  | some l => l == q.line || (q.simpleKey.pos.offset != q.offset && q.simpleKey.pos.line != l)

def colonRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let res := scanNextToken s
    if s.flowLevel == 0 then
      match scanNextToken_preprocess s with
      | .ok (some (q, ':')) =>
        if q.simpleKey.possible && q.simpleKey.pos.offset == s.simpleKey.pos.offset && s.simpleKey.possible && keyKeptB q then
          let m := s.docStartLine == some q.line
          let t := ScannerState.hasTabInPrecedingWhitespaceLoop r q.simpleKey.pos.offset q.simpleKey.pos.offset
          let rd := match m, t with
            | true, true => "marker and tab" | true, false => "marker" | false, true => "tab" | false, false => "neither"
          let kl := if q.simpleKey.pos.line == q.line then "the key on the `:`'s line" else "the key on an earlier line"
          let st := match res with
            | .ok (some _) => "the step PASSES" | .ok none => "the step ends" | .error e => s!"refused ({P260.kind e})"
          out := out ++ [s!"{rd} | {kl} | {st}"]
      | _ => pure ()
    match res with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

def colonHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (colonRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- A read with the step passing. -/
def colonStops (rs : List String) : List (String × Bool × List String) :=
  rs.filterMap fun r =>
    let ls := (colonRows r).filter fun l => (l.splitOn "neither").length == 1 && (l.splitOn "PASSES").length > 1
    if ls.isEmpty then none else some (r, P869.cls r == 0, ls)

/-- The compact shapes that exposed the white side's first statement, and their marker / tab kin,
in front of plain, quoted and flow keys. -/
def compacts : List String :=
  ["- ", "? ", "- - ", "a:\n  - ", "- ? ", "-\t", "?\t", "- \t", "? \t", "--- ", "---\t", "--- - ", "--- ? ",
   "---\n- ", "\t", " \t", "-\n\t", "- a\n- ", "? a\n: b\n? "].flatMap fun f =>
  ["a", "\"a\"", "'a'", "[a]", "{a: b}", "[a,\n b]", "a b", "&x a", "*a"].flatMap fun k =>
  [": b", " : b", ":", ":\n  b", ":\tb", "\t: b", ": [b]"].map fun e => f ++ k ++ e

#guard (compacts.length, (compacts.filter (P869.cls · == 0)).length) == (1197, 336)

#guard colonHist compacts ==
  [("marker and tab | the key on the `:`'s line | refused (contentOnDocumentStartLine)", 0, 49),
   ("marker | the key on the `:`'s line | refused (contentOnDocumentStartLine)", 0, 49),
   ("neither | the key on an earlier line | refused (invalidImplicitKey)", 0, 28),
   ("neither | the key on the `:`'s line | the step PASSES", 378, 77),
   ("tab | the key on an earlier line | refused (invalidImplicitKey)", 0, 35),
   ("tab | the key on the `:`'s line | refused (tabInIndentation)", 0, 217)]

-- Directed: a read is refused, by whatever error.  Here the tab is read and the refusal is the
-- second `:` on a value's line, not the tab's own: `ColonRefused` concludes "refused", no named error.
#guard (colonHist pinned).filter (fun e => (e.1.splitOn "nestedMappingOnLine").length > 1 &&
    (e.1.splitOn "neither").length == 1) ==
  [("tab | the key on the `:`'s line | refused (nestedMappingOnLine)", 0, 1)]

-- No read with the step passing (a search).  The full tables are the sweep's (`colon POP`).
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map colonStops) ==
  [[], [], [], [], [], [], [], []]

/-! ## `MarkerRefuses`' rows (a search; every base `:` landing, key or no key)

Per base state whose preprocess lands on `:`: the marker read at the state the validate sees, against
the validate.  The statement quantifies over every state; these are the states a scan reaches. -/

def markerRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 then
      match scanNextToken_preprocess s with
      | .ok (some (q, ':')) =>
        let q' := scanValueClearKey (if q.allowDirectives then
          { q with allowDirectives := false, documentEverStarted := true } else q)
        out := out ++ [s!"{if q'.markerOnLine then "marker" else "no marker"} | {
          match scanValueValidate q' with | .ok _ => "the validate PASSES" | .error e => s!"refused ({P260.kind e})"}"]
      | _ => pure ()
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

def markerHist (rs : List String) : List (String × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat)) r =>
    (markerRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e => if e.1 == l then (e.1, e.2 + 1) else e
      else m ++ [(l, 1)]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

-- No marker read with the validate passing; 302 marker reads, all refused (a search).
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map fun rs =>
    ((markerHist rs).filter fun e => e.1.startsWith "marker").map (·.2)) ==
  [[98], [3], [81], [40], [], [], [], [80]]
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].flatMap markerHist).all fun e =>
  !(e.1 == "marker | the validate PASSES")

/-! ## `MarkerRefuses` at constructed states (directed; NOT states of a scan)

`flowLevel = 0` and the marker on the line, every other field the validate reads varied, including
shapes no scan reaches (no indent level, a sequence level at the key's column, a stale flow stack). -/

def builtStates : List ScannerState :=
  [0, 3].flatMap fun ln => [0, 4].flatMap fun cl =>
  ([{}, { possible := true, pos := ⟨0, ln, 0⟩ }, { possible := true, pos := ⟨2, ln, 4⟩, tokenIndex := 1 },
    { possible := true, pos := ⟨0, ln + 1, 0⟩ }, { possible := true, pos := ⟨7, ln, cl⟩, tokenIndex := 2 }] :
      List SimpleKeyState).flatMap fun k =>
  ([#[], #[⟨-1, false⟩], #[⟨-1, false⟩, ⟨0, true⟩], #[⟨-1, false⟩, ⟨4, false⟩, ⟨4, true⟩], #[⟨4, true⟩],
    #[⟨-1, false⟩, ⟨0, false⟩, ⟨7, false⟩]] : List (Array IndentEntry)).flatMap fun ind =>
  ([none, some ln, some (ln + 1)] : List (Option Nat)).flatMap fun ek =>
  ([none, some ln, some (ln + 2)] : List (Option Nat)).flatMap fun iv =>
  ([#[], #[{ pos := ⟨0, 0, 0⟩, val := .streamStart }, { pos := ⟨0, 0, 0⟩, val := .value }, { pos := ⟨0, 0, 0⟩, val := .key }]] :
      List (Array (Positioned YamlToken))).flatMap fun tk =>
  ([#[], #[true], #[false]] : List (Array Bool)).map fun fs =>
    { input := "--- a: b", inputEnd := 8, offset := 5, line := ln, col := cl, indents := ind, simpleKey := k,
      explicitKeyLine := ek, implicitValueLine := iv, tokens := tk, flowStack := fs,
      docStartLine := some ln, simpleKeyAllowed := cl == 0, allowDirectives := ln == 0 }

#guard builtStates.length == 6480
#guard builtStates.all fun s => s.inFlow == false && s.markerOnLine
#guard builtStates.all fun s => match scanValueValidate s with | .ok _ => false | .error _ => true
-- The marker's own error is reached, not only earlier refusals.
#guard (builtStates.filter fun s => match scanValueValidate s with
  | .error (.contentOnDocumentStartLine ..) => true | _ => false).length == 2232
/-! ## `WhiteReads`' rows (item 980; a search; off the statement's own sides, NOT the walk's flag) -/

/-- A tab between the park's cursor and the landing (`RunTab`, decided on the input). -/
def runTabB (r : String) (s p : ScannerState) : Bool :=
  let cs := r.toList
  (List.range (cs.length + 1)).any fun i => (List.range (cs.length + 1)).any fun j =>
    L4YAML.Proofs.CouplingBridge.listByteSize (cs.take i) == s.offset &&
    L4YAML.Proofs.CouplingBridge.listByteSize (cs.take j) == p.offset && ((cs.take j).drop i).contains '\t'

/-- Per base open that saved its key on its line, off a value's line and a sequence level's column,
and whose step entered a flow collection: the white side as the statement states it (the shape, the
level, `CompactGuard`), the park's last token, and what `ColonReads` reads.  The property conjunct of
`Side` is not decided: the rows cover at least the statement's opens. -/
def whiteRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        let v := (p.implicitValueLine == some p.line) ||
          (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
        let a := s.col != 0 && p.col + s.offset == s.col + p.offset
        let b := !P278.noTabB p
        if p.simpleKeyAllowed && !v && p.simpleKey.pos.line == p.line && (a || b) then
          let off := !(P278.topB p || P278.seqTopB p)
          let g := s.allowDirectives || !P165.entryLastB s || P278.topB p || s.line < p.line || runTabB r s p
          let last := match s.tokens.back? with
            | some t => (match t.val with
              | .documentStart => "---" | .blockEntry => "-" | .key => "?" | .value => ":"
              | .streamStart => "stream start" | _ => "other")
            | none => "none"
          out := out ++ [s!"{if a && b then "both shapes" else if a then "park's line" else "tab from the line's start"} | {
            if off then "off a level" else "at a level"} | {
            if !off then "side holds" else if g then "guard holds, side holds" else "guard FAILS, side fails"} | last {last} | {
            colonReadsB r p}"]
      s := t
    | _ => fuel := 0
  return out

def whiteHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (whiteRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- Inputs where the side holds and the landing reads neither. -/
def whiteStops (rs : List String) : List (String × Bool) :=
  rs.filterMap fun r => if (whiteRows r).any (fun l => (l.splitOn "side holds").length > 1 &&
    (l.splitOn "NEITHER").length > 1) then some (r, P869.cls r == 0) else none

/-- Built to put the landing at a level's column behind a tab or on the park's line (the side with no
`CompactGuard`). -/
def levels : List String := mk
  ["a:\n  b: 1\n \t", "a:\n  b: 1\n\t\t", "- a: 1\n \t", "- a: 1\n\t ", "- a:\n  - x\n \t", "a:\n \tb: 1\n \t",
   "a:\n  b: 1\n  \t", "- - a: 1\n  \t", "? a: 1\n \t", "a:\n  ? b\n  :\t", "a:\n  ? b\n  : c\n \t", "--- a: 1\n\t",
   "a: 1\n\t", "- a: 1\n- b: 2\n \t", "a:\n\tb: 1\n\t"]

-- Reaches no base open at all: the tab in the indentation is refused first (a search).
#guard (levels.length, (levels.filter fun r => P869.cls r == 0).length) == (600, 0)
#guard whiteHist levels == []
#guard whiteStops levels == []
-- Rows where the side holds / inputs the walk's flag owes at / inputs where the side holds.
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props, levels].map fun rs =>
  ((rs.flatMap whiteRows).filter (fun l => (l.splitOn "side holds").length > 1) |>.length,
   (rs.filter fun r => !(readRows r).isEmpty).length,
   (rs.filter fun r => (whiteRows r).any fun l => (l.splitOn "side holds").length > 1).length)) ==
  [(147, 147, 147), (12, 12, 12), (240, 240, 240), (120, 120, 120), (0, 0, 0), (40, 40, 40), (0, 0, 0), (0, 0, 0), (0, 0, 0)]
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map whiteHist) ==
  [[("both shapes | off a level | guard holds, side holds | last - | tab", 0, 42), ("both shapes | off a level | guard holds, side holds | last --- | marker and tab", 0, 21), ("both shapes | off a level | guard holds, side holds | last ? | tab", 0, 21), ("park's line | off a level | guard FAILS, side fails | last - | NEITHER", 60, 45), ("park's line | off a level | guard FAILS, side fails | last ? | NEITHER", 36, 27), ("park's line | off a level | guard holds, side holds | last --- | marker", 0, 21), ("tab from the line's start | off a level | guard holds, side holds | last stream start | tab", 0, 42)], [("both shapes | off a level | guard holds, side holds | last - | tab", 0, 2), ("park's line | off a level | guard FAILS, side fails | last - | NEITHER", 1, 1), ("park's line | off a level | guard FAILS, side fails | last : | NEITHER", 4, 0), ("park's line | off a level | guard FAILS, side fails | last ? | NEITHER", 1, 0), ("park's line | off a level | guard holds, side holds | last --- | marker", 1, 4), ("tab from the line's start | off a level | guard holds, side holds | last : | tab", 0, 2), ("tab from the line's start | off a level | guard holds, side holds | last stream start | tab", 1, 2)], [("both shapes | off a level | guard holds, side holds | last - | tab", 8, 40), ("both shapes | off a level | guard holds, side holds | last --- | marker and tab", 8, 40), ("park's line | off a level | guard holds, side holds | last --- | marker", 16, 80), ("tab from the line's start | off a level | guard holds, side holds | last stream start | tab", 8, 40)], [("both shapes | off a level | guard holds, side holds | last --- | marker and tab", 10, 30), ("park's line | off a level | guard holds, side holds | last --- | marker", 10, 30), ("tab from the line's start | off a level | guard holds, side holds | last --- | tab", 10, 30)], [], [("park's line | off a level | guard FAILS, side fails | last - | NEITHER", 0, 40), ("park's line | off a level | guard holds, side holds | last --- | marker", 0, 40)], [("park's line | off a level | guard FAILS, side fails | last - | NEITHER", 26, 14)], []]
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map whiteStops) ==
  [[], [], [], [], [], [], [], []]
/-! ## The measured sample (item 980): `WhiteReads` off its park's-line shape -/

/-- A base landing that keeps the flag saved its key at the cursor (`preprocess_saved_key_line_post`
for the offset). -/
lemma saved_at_landing {sc p : ScannerState} {c : Char} (h_a : p.simpleKeyAllowed = true)
    (h_noflow : p.inFlow = false) (h : scanNextToken_preprocess sc = .ok (some (p, c))) :
    p.simpleKey.pos.offset = p.offset := by
  obtain ⟨s_u, s_skip, _, h_save, _⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_fl : s_u.inFlow = false := by
    rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow s_u,
      ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← h_save]; exact h_noflow
  have h_al : s_u.simpleKeyAllowed = true := by
    cases h_s : s_u.simpleKeyAllowed with
    | true => rfl
    | false =>
      rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at h_a
      exact absurd h_a (by simp)
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_offset]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [h_fl]), ite_eq_left h_al]
  rfl

/-- OPEN, what the sample stops on: the white side's park's-line shape.  The park is off column 0 on
the landing's line across white space, and off a level's column `CompactGuard` holds: the landing
reads the marker, or a tab in the run. -/
def ParkLineReads (input : String) : Prop :=
  LandingReads (Side input fun sc p =>
    (∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr p sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0) ∧ (OffLevel p → CompactGuard sc p)) input

/-- **The measured sample: `WhiteReads` off `ParkLineReads`.**  The tab shape of `KeyWhiteRun` reads
the tab: the run is in front of the landing, where the key is saved. -/
lemma whiteReads_of_parkLine {input : String} (hPL : ParkLineReads input) : WhiteReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨hw, hg⟩, ho⟩, hs⟩ hP hkl
  obtain ⟨sp_scan, sp_prep, sp_l, h₁, h₂, hws, ⟨rfl, hc⟩ | ⟨-, hsuf, htab⟩⟩ := hw
  · exact hPL p ⟨sc0, c, path, h0, hp, ⟨⟨⟨_, _, h₁, h₂, hws, hc⟩, hg⟩, ho⟩, hs⟩ hP hkl
  · right
    obtain ⟨ws, hrun, hwh, htab'⟩ := L4YAML.Proofs.TabIndentBridge.located_tab_run htab
    have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
    have hf : p.inFlow = false := by
      have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc0 p c hp
      unfold ScannerState.inFlow; simp; omega
    have ht := (L4YAML.Proofs.TabIndentBridge.tab_scans_of_run h₂
      (by rw [hin]; exact hsuf.trans (L4YAML.Proofs.TabIndentBridge.corr_chars_suffix h₁)) hrun hwh htab').1
    rw [saved_at_landing hP.1 hf hp, ← input_of_prefix path, ← hin]; exact ht

end Tests.AdversarialInstantiation.SavedOnLineRows
