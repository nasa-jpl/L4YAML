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
/-! ## The fact `ParkLineReads` is missing, as rows (item 980; a search; no filter at all)

Every base landing on `[` / `{`, whatever its step does: the park's last token, whether the park is
off column 0 on the landing's line across spaces (the shape), the tab, the key, the level, and the
read.  A MEMBER of the fact: step entered a flow collection, the shape, key allowed and saved on the
line off a value's line and a sequence level's column, last token not `-` / `?` / explicit `:`, no
tab in the run. -/

def lastTok (s : ScannerState) : String :=
  match s.tokens.back? with
  | some t => (match t.val with
    | .documentStart => "---" | .documentEnd => "..." | .blockEntry => "-" | .key => "?"
    | .value => if s.implicitValueLine != some s.line then "explicit :" else "implicit :"
    | .streamStart => "stream start" | .versionDirective .. => "%YAML" | .tagDirective .. => "%TAG"
    | .scalar .. => "scalar" | .anchor .. => "anchor" | .tag .. => "tag" | .alias .. => "alias"
    | .flowSequenceEnd | .flowMappingEnd => "flow close" | .placeholder => "placeholder" | _ => "other")
  | none => "none"

def parkRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 && landsOnOpen s then
      let p := P205.prepS s
      let v := (p.implicitValueLine == some p.line) ||
        (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
      let a := s.col != 0 && p.col + s.offset == s.col + p.offset
      let tab := runTabB r s p || !P278.noTabB p
      let lt := lastTok s
      let ent := lt == "-" || lt == "?" || lt == "explicit :"
      let entered := match scanNextToken s with | .ok (some t) => t.flowLevel != 0 | _ => false
      let key := p.simpleKeyAllowed && !v && p.simpleKey.pos.line == p.line
      let lv := if P278.topB p || P278.seqTopB p then "at a level" else "off a level"
      let shape := if a then "park's line" else if s.col == 0 then "park at column 0" else "park on an earlier line"
      let mem := entered && a && key && !ent && !tab
      out := out ++ [s!"{if mem then "MEMBER" else "non-member"} | last {lt} | {shape} | {lv} | {
        if !entered then "step refused" else if !p.simpleKeyAllowed then "key not allowed" else if v then
          "value's line or sequence level" else if !key then "key on another line" else "key saved"}{
        if tab then ", tab" else ""} | {if p.docStartLine == some p.line then "--- on the line" else "no --- on the line"} | {
        colonReadsB r p}"]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

def parkHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (parkRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- A member whose last token is not `---` on the line, or that does not read the marker. -/
def parkStops (rs : List String) : List (String × Bool) :=
  rs.filterMap fun r => if (parkRows r).any (fun l => l.startsWith "MEMBER" &&
    !((l.splitOn "last --- ").length > 1 && (l.splitOn "| --- on the line | marker").length > 1))
    then some (r, P869.cls r == 0) else none

/-- Parks of every kind in front of the open, on its line. -/
def parkPop : List String := mk
  ["--- ", "---  ", "... ", "...\n", "a\n... ", "%YAML 1.2\n--- ", "%YAML 1.2 ", "%TAG ! x\n--- ", "%TAG ! x ",
   "--- # c\n", "", " ", "  ", "a ", "\"a\" ", "&x ", "!t ", "[a] ", "*x ", "- ", "? ", "? a\n: ", "a: ", "a:\n  ",
   "---\n", "--- |\n x\n", "...\n--- ", "a\n--- ", "--- - ", "--- ? ", "--- a: ", "--- &x ", "--- !t ", "--- \"a\" ",
   "--- [a] ", "a\n...\n", "%YAML 1.2\n---\n", "--- *x ", "- a\n  ", "? a\n: b\n  "]

/-- Space-only, built to put the landing at a level's column (replaces `levels`, which reached no
open and tested nothing). -/
def levelPop : List String := mk
  ["a:\n", "a: 1\n", "- a\n", "- a: 1\n  ", "a:\n  b: 1\n  ", "a:\n- b\n", "- - a\n  ", "- a:\n    b: 1\n    ",
   "--- a: 1\n", "---\na: 1\n", "a:\n  - b\n  ", "a:\n  b:\n    c: 1\n  ", "? a\n", "? a\n: b\n", "- ? a\n  ",
   "a: 1\n  ", "- a: 1\n ", "a:\n  b: 1\n ", "--- [a]: b\n", " a: 1\n ", "- a: 1\n  b: 2\n  ", "a:\n  - b: 1\n    ",
   "--- - a: 1\n    ", "- - a: 1\n    ", "a:\n  ? b\n  : c\n  "]

#guard ((parkPop.length, (parkPop.filter fun r => P869.cls r == 0).length, levelPop.length, (levelPop.filter fun r => P869.cls r == 0).length)) ==
  (1600, 556, 1000, 296)
#guard (parkHist parkPop) ==
  [("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 60, 220),
   ("non-member | last - | park's line | off a level | key saved | no --- on the line | NEITHER", 26, 14),
   ("non-member | last --- | park on an earlier line | off a level | key saved | no --- on the line | NEITHER", 90, 30),
   ("non-member | last ... | park on an earlier line | off a level | key saved | no --- on the line | NEITHER", 60, 20),
   ("non-member | last ? | park's line | off a level | key saved | no --- on the line | NEITHER", 31, 9),
   ("non-member | last anchor | park's line | off a level | key not allowed | --- on the line | marker", 10, 30),
   ("non-member | last anchor | park's line | off a level | key not allowed | no --- on the line | NEITHER", 30, 10),
   ("non-member | last explicit : | park's line | off a level | key saved | no --- on the line | NEITHER", 31, 9),
   ("non-member | last implicit : | park on an earlier line | off a level | key saved | no --- on the line | NEITHER", 31, 9),
   ("non-member | last implicit : | park's line | off a level | value's line or sequence level | no --- on the line | NEITHER", 15, 25),
   ("non-member | last scalar | park at column 0 | off a level | step refused | no --- on the line | NEITHER", 0, 40),
   ("non-member | last stream start | park at column 0 | off a level | key saved | no --- on the line | NEITHER", 86, 74),
   ("non-member | last tag | park's line | off a level | key not allowed | --- on the line | marker", 10, 30),
   ("non-member | last tag | park's line | off a level | key not allowed | no --- on the line | NEITHER", 30, 10)]
#guard (parkHist levelPop) ==
  [("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 0, 40),
   ("non-member | last implicit : | park on an earlier line | at a level | key saved | no --- on the line | NEITHER", 20, 20),
   ("non-member | last scalar | park on an earlier line | at a level | key saved | no --- on the line | NEITHER", 264, 336),
   ("non-member | last scalar | park on an earlier line | off a level | value's line or sequence level | no --- on the line | NEITHER", 0, 120)]
#guard ([parkPop, levelPop, compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map parkStops) ==
  [[], [], [], [], [], [], [], [], [], []]
#guard ([compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map fun rs =>
  (parkHist rs).filter fun e => e.1.startsWith "MEMBER" || (e.1.splitOn "park's line | at a level").length > 1) ==
  [[("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 0, 21)], [("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 1, 4)], [("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 16, 80)], [("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 10, 30)], [], [("MEMBER | last --- | park's line | off a level | key saved | --- on the line | marker", 0, 40)], [], []]

/-! ## The two facts the off-level half reads, as rows (item 980; a search)

`ParkToken`: every base scan state with the key allowed off column 0 has an entry last behind the
directives, stands on an implicit value's line, or stands on `---`'s line.  `LineKept`: a landing
across spaces and tabs only stays on the scan state's line. -/

def entryLastB (s : ScannerState) : Bool :=
  let lt := lastTok s
  lt == "-" || lt == "?" || lt == "explicit :"

/-- (states the fact speaks of, states where it fails), accepted and refused inputs. -/
def parkTokenRows (land : Nat) (rs : List String) : (Nat × Nat) × (Nat × Nat) × List String := Id.run do
  let mut a := (0, 0); let mut b := (0, 0); let mut bad : List String := []
  for r in rs do
    let ok := P869.cls r == 0
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      let lands := match scanNextToken_preprocess s with
        | .ok (some (p, c)) => p.line == s.line && p.simpleKeyAllowed && (land == 1 || c == '[' || c == '{')
        | _ => false
      if s.flowLevel == 0 && s.col != 0 && (if land == 0 then s.simpleKeyAllowed else lands) then
        let holds := (entryLastB s && !s.allowDirectives) || s.implicitValueLine == some s.line ||
          s.docStartLine == some s.line
        if ok then a := (a.1 + 1, if holds then a.2 else a.2 + 1)
        else b := (b.1 + 1, if holds then b.2 else b.2 + 1)
        if !holds && bad.length < 12 then bad := bad ++ [s!"{repr r} last {lastTok s} dirs {s.allowDirectives}"]
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => fuel := 0
  return (a, b, bad)

/-- (landings across spaces and tabs only, those on another line). -/
def lineKeptRows (rs : List String) : Nat × Nat := Id.run do
  let mut a := (0, 0)
  for r in rs do
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      match scanNextToken_preprocess s with
      | .ok (some (p, _)) =>
        let cs := r.toList
        if (List.range (cs.length + 1)).any fun i => (List.range (cs.length + 1)).any fun j =>
          L4YAML.Proofs.CouplingBridge.listByteSize (cs.take i) == s.offset &&
          L4YAML.Proofs.CouplingBridge.listByteSize (cs.take j) == p.offset &&
          ((cs.take j).drop i).all fun c => c == ' ' || c == '\t' then
          a := (a.1 + 1, if p.line == s.line then a.2 else a.2 + 1)
      | _ => pure ()
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => fuel := 0
  return a

#guard (([parkPop, levelPop, compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map (parkTokenRows 0)).map fun r => (r.1, r.2.1)) ==
  [((790, 120), (858, 120)), ((884, 0), (1320, 0)), ((966, 0), (875, 0)), ((145, 1), (45, 0)), ((40, 8), (248, 40)), ((490, 210), (490, 350)), ((368, 0), (1476, 0)), ((307, 54), (869, 10)), ((1432, 150), (952, 10)), ((896, 0), (429, 0))]
#guard (([parkPop, levelPop, compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map (parkTokenRows 1)).map fun r => (r.1, r.2.1)) ==
  [((451, 0), (679, 0)), ((636, 0), (1000, 0)), ((826, 0), (714, 0)), ((96, 0), (34, 0)), ((32, 0), (208, 0)), ((80, 0), (60, 0)), ((236, 0), (1080, 0)), ((153, 0), (761, 0)), ((554, 0), (478, 0)), ((599, 0), (374, 0))]
#guard (([parkPop, levelPop, compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map (parkTokenRows 2)).map fun r => (r.1, r.2.1)) ==
  [((163, 0), (277, 0)), ((0, 0), (40, 0)), ((152, 0), (177, 0)), ((8, 0), (9, 0)), ((32, 0), (160, 0)), ((20, 0), (60, 0)), ((0, 0), (0, 0)), ((0, 0), (80, 0)), ((26, 0), (14, 0)), ((0, 0), (0, 0))]
#guard ([parkPop, levelPop, compacts, pinned, savedPinned, dirs, lefts, fins, parks, props].map lineKeptRows) ==
  [(6450, 0), (6231, 0), (4704, 0), (504, 0), (1656, 0), (1756, 0), (4392, 0), (4711, 0), (7125, 0), (8922, 0)]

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

/-- The park's-line shape of `KeyWhiteRun`: the park off column 0, the landing across white space. -/
def ParkLine (sc p : ScannerState) : Prop :=
  ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr p sp_prep ∧
    GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0

/-- The white side's park's-line shape reads the marker or a tab in the run. -/
def ParkLineReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => ParkLine sc p ∧ (OffLevel p → CompactGuard sc p)) input

/-- Its off-level half: `CompactGuard` holds.  The side is read off the library's `KeyOpenResidue`:
at a level's column (`(∃ ks, levelsOf s_prep = .map s_prep.col :: ks) ∨ SeqTop s_prep`)
`KeyStayResidue`, which is `KeyWhiteRun sc s_prep` alone; off one, `KeyResidue`, whose white
disjunct is `KeyWhiteRun sc s_prep ∧ CompactGuard sc s_prep` (the others: `OpenFinished`, a park at
a line's start, a property at a level), or a landing at or left of the top level.  READ here:
`KeyWhiteRun`'s park's-line shape (`sp_l = sp_scan ∧ sp_scan.col ≠ 0`) with `CompactGuard`.
DROPPED: the tab shape (proved apart, `whiteReads_of_parkLine`) and the at-a-level case, where the
library gives no `CompactGuard` (`ParkLineAt`, unreached).  Item 967's first extraction dropped
`CompactGuard` itself and was false at `- [a]: b`. -/
def ParkLineOff (input : String) : Prop :=
  LandingReads (Side input fun sc p => ParkLine sc p ∧ OffLevel p ∧ CompactGuard sc p) input

/-- OPEN, and unreached by every row (a search): its at-a-level half, where the statement asks no
`CompactGuard`. -/
def ParkLineAt (input : String) : Prop :=
  LandingReads (Side input fun sc p => ParkLine sc p ∧ ¬ OffLevel p) input

lemma parkLine_of_split {input : String} (hO : ParkLineOff input) (hA : ParkLineAt input) :
    ParkLineReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨hs, hg⟩, ho⟩, hs1⟩ hP hkl
  by_cases hoff : OffLevel p
  · exact hO p ⟨sc0, c, path, h0, hp, ⟨⟨hs, hoff, hg hoff⟩, ho⟩, hs1⟩ hP hkl
  · exact hA p ⟨sc0, c, path, h0, hp, ⟨⟨hs, hoff⟩, ho⟩, hs1⟩ hP hkl

lemma lineBreaks_whites (pre : List Char) : ∀ ws : List Char, (∀ c ∈ ws, c = ' ' ∨ c = '\t') →
    lineBreaks (pre ++ ws) = lineBreaks pre := by
  intro ws
  induction ws using chars_snoc_induction with
  | h0 => simp
  | hs l a ih =>
    intro h
    rw [← List.append_assoc, lineBreaks_snoc, ih (fun c hc => h c (by simp [hc]))]
    rcases h a (by simp) with rfl | rfl <;> simp

/-- Two cursors of one input a white run apart are on one line (`ScannerSurfCorr.line_col`). -/
lemma line_of_whites {sc p : ScannerState} {a b : SurfPos} (h₁ : ScannerSurfCorr sc a)
    (h₂ : ScannerSurfCorr p b) (h_in : p.input = sc.input) (hws : GStar SSWhite a b) :
    p.line = sc.line := by
  obtain ⟨ws, hch, hwh, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hws
  obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
  rw [(h₁.line_col pre hpre).2.2.2.1,
    (h₂.line_col (pre ++ ws) (by rw [h_in, hpre, hch, List.append_assoc])).2.2.2.1,
    lineBreaks_whites pre ws hwh]

/-- OPEN, what the sample stops on: a base scan state off column 0 whose landing is on its line with
the key allowed has an entry last behind the directives, or stands on an implicit value's line, or
on `---`'s line.  Without the landing it is false at accepted inputs (`...⏎[a]`, `%YAML 1.2⏎---⏎[a]`,
`a: |⏎ x⏎ [b]: c`; the rows); without the landing's character it is false at refused inputs (a block
scalar stopped by a non-printable character or a BOM, `|⏎ x\x01`; the rows).  The character is
`open_step_bracket`'s, whose conclusion is `sc.directivesPresent = false ∧ ∀ s_prep c,
scanNextToken_preprocess sc = .ok (some (s_prep, c)) → OpenLanding c`.  READ: `OpenLanding c`.
DROPPED: `sc.directivesPresent = false` — the three disjuncts do not speak of it and no row needs it
(item 967 proved that side empty); the first extraction dropped the character too, which was the loss. -/
def ParkToken (input : String) : Prop :=
  ∀ sc p c, ScanPrefix input sc → sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) →
    OpenLanding c → p.line = sc.line → p.simpleKeyAllowed = true → sc.col ≠ 0 →
    (EntryLast sc ∧ sc.allowDirectives = false) ∨ sc.implicitValueLine = some sc.line ∨
      sc.docStartLine = some sc.line

/-- **The measured sample, second part: the off-level half off `ParkToken`.** -/
lemma parkLineOff_of_token {input : String} (hT : ParkToken input) : ParkLineOff input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨a, b, h₁, h₂, hws, hc⟩, hoff, hg⟩, _⟩, s1, hs1, h1⟩ hP hkl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hl := line_of_whites h₁ h₂ hin hws
  rcases hT sc0 p c path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hl hP.1 (by rw [← h₁.col_eq]; exact hc) with ⟨he, hd⟩ | hv | hd
  · right
    obtain ⟨ws, hch, hwh, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hws
    by_cases htab : '\t' ∈ ws
    · have hf : p.inFlow = false := by
        have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc0 p c hp
        unfold ScannerState.inFlow; simp; omega
      have ht := (L4YAML.Proofs.TabIndentBridge.tab_scans_of_run h₂
        (by rw [hin]; exact L4YAML.Proofs.TabIndentBridge.corr_chars_suffix h₁) hch hwh htab).1
      rw [saved_at_landing hP.1 hf hp, ← input_of_prefix path, ← hin]; exact ht
    · exfalso
      rcases hg hd he hoff.1 with hlt | ⟨pre', ws', rest, hi, hb, hb', ht'⟩
      · omega
      · obtain ⟨pre, hpre, hbs⟩ := h₁.input_prefix
        obtain ⟨pre2, hpre2, hbs2⟩ := h₂.input_prefix
        have e1 : pre' = pre := L4YAML.Proofs.CursorReplay.prefix_unique (r := ws' ++ rest)
          (r' := a.chars) (by rw [← hpre, hi, List.append_assoc]) (by rw [hb, hbs])
        have e2 : pre' ++ ws' = pre2 := L4YAML.Proofs.CursorReplay.prefix_unique (r := rest)
          (r' := b.chars) (by rw [← hi, ← hin, hpre2]) (by rw [hb', hbs2])
        have e3 : pre2 = pre ++ ws := List.append_cancel_right (bs := b.chars)
          (by rw [← hpre2, hin, hpre, hch, List.append_assoc])
        rw [e1, e3] at e2
        exact htab (List.append_cancel_left e2 ▸ ht')
  · have hv' : p.implicitValueLine = some p.line := by
      rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine sc0 p c hp, hl]; exact hv
    exact absurd ⟨hv', hP.1⟩ hP.2.1
  · left
    unfold ScannerState.markerOnLine
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc0 p c hp, hl, hd]; simp

/-- A landing on the scan state's line with the key allowed: the flag was up at the scan state. -/
lemma allowed_of_line {sc p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line)
    (ha : p.simpleKeyAllowed = true) : sc.simpleKeyAllowed = true := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hl_u : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  have hls : s_skip.line = sc.line := by
    rw [← hl_u, ← hl, h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  unfold skipToContent at h_skip
  rw [← skipToContentLoop_allowed_of_line_eq _ h_skip hls]
  cases h_s : s_u.simpleKeyAllowed with
  | true => rcases h_u with rfl | rfl
            · exact h_s
            · rwa [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed] at h_s
  | false =>
    rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
      L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at ha
    exact absurd ha (by simp)

/-- OPEN, where the sample halts: `ParkToken` at a step that is not `---`, the flag at the scan
state.  One arm per step kind (`step_kind`): `%`, `...`, a flow close to the base, a block indicator,
content. -/
def ParkTokenArms (input : String) : Prop :=
  ∀ s sc p c, ScanPrefix input s → scanNextToken s = .ok (some sc) → (∀ q, sc ≠ scanDocumentStart q) →
    sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) → OpenLanding c →
    p.line = sc.line → sc.simpleKeyAllowed = true → sc.col ≠ 0 →
    (EntryLast sc ∧ sc.allowDirectives = false) ∨ sc.implicitValueLine = some sc.line ∨
      sc.docStartLine = some sc.line

lemma parkToken_of_arms {input : String} (hA : ParkTokenArms input) : ParkToken input := by
  intro sc p c path h0 hp hb hl ha hc
  cases path with
  | seed => exact absurd (by delta StreamBridge.scanSeed; split <;> rfl) hc
  | step hprev hs =>
    by_cases hm : ∃ q, sc = scanDocumentStart q
    · obtain ⟨q, rfl⟩ := hm
      exact .inr (.inr (L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine q))
    · exact hA _ sc p c hprev hs (fun q h => hm ⟨q, h⟩) h0 hp hb hl (allowed_of_line hp hl ha) hc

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

/-! ## The restated `ParkToken`, re-read with the landing's character (item 980; rows; a search)

The first restatement was over every landing character and is false at refused inputs: a block
scalar stopped by a non-printable character or a BOM (`|⏎ x\x01`).  MEMBER: the landing reads `[` or
`{`. -/

/-- Content of every kind, block scalars with every ending, in front of every kind of character. -/
def contentPop : List String :=
  ["|\n x", "a: |\n x", "- |\n x", "--- |\n x", ">\n x", "a: |-\n x", "a: |+\n x\n", "|\n x\n", "a: |\n x\n ",
   "a: |2\n  x", "a: |\n", "a: |", "a: | ", "a: | #c", "a: >\n x\n\n y", "a", "\"a\"", "'a'", "&x", "!t", "&x a",
   "&x a\n*x", "a\n b", "a: b", "- a", "a #c", "- &x", "a: !t", "- \"a\"", "? 'a'"].flatMap fun f =>
  ["", " ", "\t", "\x01", " \x01", "\uFEFF", " \uFEFF", "\x07", "\x7f", " [a]: b", "[a]", " {a: b}", " x", " : b",
   " #c", "\n", "\n[a]", "\n [a]: b", "\u0085", "\r", " \t[a]", "\x01[a]", "\uFEFF[a]: b", "  "].map fun e => f ++ e

/-- Every park kind in front of a non-printable character or a BOM, and of an open. -/
def npPop : List String :=
  ["- ", "? ", "? a\n: ", "a: ", "--- ", "... ", "...\n", "a\n... ", "&x ", "!t ", "[a] ", "- [a] ", "a: [b] ", "|\n x",
   "a: |\n x", "--- |\n x", "- |\n x ", "a: |\n x ", "a: |\n  x\n ", "|\n x\n", "- |\n  x\n ", "a: |1\n x\n  ", "a ",
   "\"a\" ", "", " ", "%YAML 1.2\n--- ", "%YAML 1.2 ", "a: |\n x\n\t", ">\n x\n\n "].flatMap fun f =>
  ["\x01", "\uFEFF", "\x01[a]", "\uFEFF[a]: b", "\x01 [a]: b", "\uFEFF {a: b}", "[a]", "[a]: b", "{a: b}", "\t[a]",
   "\x07", "\x7f[a]", " \x01", " \uFEFF[a]", "[a]\x01", "[a]: \uFEFFb"].map fun e => f ++ e

/-- `lastTok`, block scalars apart. -/
def lastTokB (s : ScannerState) : String :=
  match s.tokens.back? with
  | some t => (match t.val with
    | .scalar _ .literal => "block scalar" | .scalar _ .folded => "block scalar" | _ => lastTok s)
  | none => lastTok s

/-- Every base state off column 0 whose landing is on its line with the key allowed, whatever the
landing reads: member or not, the last token, the landing's character, whether the conclusion holds. -/
def armRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) =>
      if s.flowLevel == 0 && s.col != 0 && p.line == s.line && p.simpleKeyAllowed then
        let holds := (entryLastB s && !s.allowDirectives) || s.implicitValueLine == some s.line ||
          s.docStartLine == some s.line
        let o := c == '[' || c == '{'
        out := out ++ [s!"{if o then "MEMBER" else "non-member"} | last {lastTokB s} | lands on {
          if o then "[ or {" else if L4YAML.CharPredicates.isPrintableBool c && c != '\uFEFF' then
          "another printable" else "a non-printable or BOM"} | {if holds then "holds" else "FAILS"}"]
    | _ => pure ()
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

def rowHist (f : String → List String) (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (f r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []
  m.mergeSort fun a b => a.1 ≤ b.1

/-- Base states behind a block scalar with the key allowed off column 0: all, those whose preprocess
lands at all on the scalar's line, those landing there on `[` / `{`. -/
def blockParkRows (rs : List String) : (Nat × Nat × Nat) × (Nat × Nat × Nat) := Id.run do
  let mut a := (0, 0, 0); let mut b := (0, 0, 0)
  for r in rs do
    let ok := P869.cls r == 0
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      if s.flowLevel == 0 && s.col != 0 && s.simpleKeyAllowed && lastTokB s == "block scalar" then
        let (l, o) := match scanNextToken_preprocess s with
          | .ok (some (p, c)) => (p.line == s.line, p.line == s.line && (c == '[' || c == '{'))
          | _ => (false, false)
        let d := (1, (if l then 1 else 0), if o then 1 else 0)
        if ok then a := (a.1 + d.1, a.2.1 + d.2.1, a.2.2 + d.2.2) else b := (b.1 + d.1, b.2.1 + d.2.1, b.2.2 + d.2.2)
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => fuel := 0
  return (a, b)

#guard ((contentPop.length, (contentPop.filter fun r => P869.cls r == 0).length, npPop.length, (npPop.filter fun r => P869.cls r == 0).length)) ==
  (720, 396, 480, 76)
#guard (rowHist armRows contentPop) ==
  [("non-member | last - | lands on another printable | holds", 51, 45),
  ("non-member | last --- | lands on another printable | holds", 15, 9),
  ("non-member | last ? | lands on another printable | holds", 8, 16),
  ("non-member | last block scalar | lands on a non-printable or BOM | FAILS", 0, 66),
  ("non-member | last implicit : | lands on another printable | holds", 182, 129)]
#guard (rowHist armRows npPop) ==
  [("MEMBER | last - | lands on [ or { | holds", 4, 18), ("MEMBER | last --- | lands on [ or { | holds", 6, 6),
  ("MEMBER | last ? | lands on [ or { | holds", 4, 2), ("MEMBER | last explicit : | lands on [ or { | holds", 4, 2),
  ("MEMBER | last implicit : | lands on [ or { | holds", 3, 19),
  ("non-member | last - | lands on a non-printable or BOM | holds", 0, 10),
  ("non-member | last - | lands on another printable | holds", 4, 28),
  ("non-member | last --- | lands on a non-printable or BOM | holds", 0, 20),
  ("non-member | last --- | lands on another printable | holds", 4, 12),
  ("non-member | last ? | lands on a non-printable or BOM | holds", 0, 10),
  ("non-member | last ? | lands on another printable | holds", 4, 12),
  ("non-member | last block scalar | lands on a non-printable or BOM | FAILS", 0, 76),
  ("non-member | last explicit : | lands on a non-printable or BOM | holds", 0, 10),
  ("non-member | last implicit : | lands on a non-printable or BOM | holds", 0, 19),
  ("non-member | last implicit : | lands on another printable | holds", 23, 68)]
#guard (rowHist armRows (parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ dirs ++ lefts ++ fins ++ parks ++ props)) ==
  [("MEMBER | last - | lands on [ or { | holds", 121, 198), ("MEMBER | last --- | lands on [ or { | holds", 105, 526),
  ("MEMBER | last ? | lands on [ or { | holds", 68, 57), ("MEMBER | last explicit : | lands on [ or { | holds", 35, 9),
  ("MEMBER | last implicit : | lands on [ or { | holds", 72, 27),
  ("non-member | last - | lands on another printable | holds", 656, 2046),
  ("non-member | last --- | lands on another printable | holds", 171, 922),
  ("non-member | last ? | lands on another printable | holds", 389, 377),
  ("non-member | last explicit : | lands on another printable | holds", 137, 113),
  ("non-member | last implicit : | lands on another printable | holds", 1909, 1113)]
#guard ([contentPop, npPop, parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ dirs ++ lefts ++ fins ++ parks ++ props].map blockParkRows) ==
  [((176, 0, 0), 66, 66, 0), ((28, 0, 0), 76, 76, 0), ((145, 0, 0), 0, 0, 0)]

/-! ## Item 981: the content arm of `ParkTokenArms`, and what excludes `ParkLineAt` (rows; a search) -/

/-- Base states behind a content token with the key allowed, by token and column (`S1`, `S3`). -/
def contentFlagRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let lt := lastTokB s
    if s.flowLevel == 0 && (lt == "scalar" || lt == "block scalar" || lt == "anchor" || lt == "tag" || lt == "alias") then
      let bs : Bool := match s.tokens.back? with
        | some t => (match t.val with
          | .scalar _ .literal => true | .scalar _ .folded => true | _ => false)
        | none => false
      out := out ++ [s!"last {if bs then "block scalar" else lt} | key {
        if s.simpleKeyAllowed then "allowed" else "not allowed"} | {if s.col == 0 then "column 0" else "off column 0"}"]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- What excludes `ParkLineAt`: at a base state off column 0 whose landing is on its line across
spaces and tabs with the key allowed, where the top indent stands against the landing. -/
def atRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (p, _)) =>
      if s.flowLevel == 0 && s.col != 0 && p.line == s.line && p.simpleKeyAllowed &&
          p.col + s.offset == s.col + p.offset then
        let top : Int := match p.indents.back? with | some e => e.column | none => -1
        out := out ++ [s!"last {lastTokB s} | top indent {if top < (s.col : Int) then "left of the park" else
          if top < (p.col : Int) then "between park and landing" else "AT OR RIGHT of the landing"} | {
          if P278.topB p || P278.seqTopB p then "AT A LEVEL" else "off a level"}"]
    | _ => pure ()
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

#guard (rowHist contentFlagRows (contentPop ++ npPop)) ==
  [("last anchor | key not allowed | off column 0", 60, 38), ("last block scalar | key allowed | column 0", 33, 105),
  ("last block scalar | key allowed | off column 0", 204, 142),
  ("last scalar | key not allowed | off column 0", 353, 343), ("last tag | key not allowed | off column 0", 29, 19)]
#guard (rowHist atRows (contentPop ++ npPop ++ parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ dirs ++ lefts ++ fins ++ parks ++ props)) ==
  [("last - | top indent left of the park | off a level", 836, 2345),
  ("last --- | top indent left of the park | off a level", 301, 1495),
  ("last ? | top indent left of the park | off a level", 473, 474),
  ("last block scalar | top indent left of the park | off a level", 0, 142),
  ("last explicit : | top indent left of the park | off a level", 176, 134),
  ("last implicit : | top indent left of the park | off a level", 2189, 1375)]

/-- The characters of `r` from byte offset `off`. -/
def restAt (r : String) (off : Nat) : List Char :=
  (r.toList.foldl (fun (acc : Nat × List Char) ch =>
    if acc.1 ≥ off then (acc.1, acc.2 ++ [ch]) else (acc.1 + ch.utf8Size, acc.2)) (0, [])).2

/-- Every scan state off column 0 whose preprocess lands on its line: is the stretch between the two
cursors white space only, and does the landing head the rest?  (accepted, refused) states. -/
def whiteLineRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) =>
      if s.col != 0 && p.line == s.line then
        let mid := (r.toList.drop (r.toList.length - (restAt r s.offset).length)).take
          ((restAt r s.offset).length - (restAt r p.offset).length)
        out := out ++ [s!"{if s.flowLevel == 0 then "base" else "flow"} | {
          if mid.all (fun x => x == ' ' || x == '\t') then "white only" else "NOT WHITE"} | {
          if (restAt r p.offset).head? == some c then "heads the rest" else "NOT THE HEAD"}"]
    | _ => pure ()
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

#guard (rowHist whiteLineRows (contentPop ++ npPop)) ==
  [("base | white only | heads the rest", 570, 948), ("flow | white only | heads the rest", 152, 186)]
#guard (rowHist whiteLineRows (parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ dirs ++ lefts ++ fins ++ parks ++ props)) ==
  [("base | white only | heads the rest", 7792, 10838), ("flow | white only | heads the rest", 8055, 8887)]

/-- `#` directly behind every content kind and flow close, behind white space and tabs, in front of
a break and an open; and aliases with same-line landings. -/
def hashPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["", "- ", "a: ", "--- ", "? ", "- - ", "a:\n  "] do
    for body in ["\"a\"", "'a'", "[a]", "{a: b}", "a", "&x a", "!t a", "&x", "!t", "|", ">-", "a: b", "\"a\": b",
        "[a]: b", "&x a\n*x", "*x"] do
      for sep in ["#b", " #b", "\t#b", " \t #b", "#", " #", "\uFEFF#b"] do
        for suf in ["", "\n", "\n[d]", "\n [d]", "\n [d]: e", "\r\n- [d]"] do
          out := out ++ [pre ++ body ++ sep ++ suf]
  return out

def aliasPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["&a x\n", "- &a x\n", "&a x\n- ", "- &a x\n- ", "k: &a x\nl: ", "&a x\n? ", "&a [x]\n"] do
    for al in ["*a", "*a ", "*a\t", "*a [b]", "*a : b", "*a: b", "*a #c", "*a#c", "*a\n", "*a\n[b]", "*a {b: c}",
        "*a \x01", "*a\uFEFF", "[*a] [b]", "*a\n- [b]"] do
      out := out ++ [pre ++ al]
  return out

/-- `BreakMovesLine` restated with `SSLComments sp sp_mid ∨ CommentOk sc` (a reduction item 981
dropped once `sameLineWhites` closed without it), through its scanner mirror: at every scan state off
column 0 with a landing, the rest of the line and whether the landing is on the state's line.  A stop
is a walk inside the hypotheses on the state's line. -/
def breakRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (p, _)) =>
      if s.col != 0 then
        let rest := restAt r s.offset
        let ws := rest.takeWhile fun x => x == ' ' || x == '\t'
        let aft := rest.drop ws.length
        let isBr := fun (x : Char) => x == '\n' || x == '\r'
        let cok : Bool := match s.peekBack? with
          | none => true
          | some ch => ch == ' ' || ch == '\t' || isBr ch || ch == '\uFEFF'
        let cls := match aft with
          | [] => "no walk (end)"
          | x :: _ =>
            if isBr x then "walk: break after whites"
            else if x == '#' then
              (match aft.dropWhile (fun y => !isBr y) with
              | [] => "no walk (comment to the end)"
              | _ => if !ws.isEmpty then "walk: separated comment, break"
                else if cok then "walk: adjacent comment, CommentOk"
                else "OUTSIDE: adjacent comment, not CommentOk")
            else "no walk (content)"
        out := out ++ [s!"{cls} | {if p.line == s.line then "SAME LINE" else "later line"}"]
    | _ => pure ()
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

#guard (hashPop.length, (hashPop.filter fun r => P869.cls r == 0).length, aliasPop.length,
  (aliasPop.filter fun r => P869.cls r == 0).length) == (4704, 1538, 105, 42)
#guard (rowHist breakRows hashPop) ==
  [("OUTSIDE: adjacent comment, not CommentOk | SAME LINE", 0, 280), ("no walk (comment to the end) | SAME LINE", 0, 56),
  ("no walk (content) | SAME LINE", 3990, 8218), ("walk: adjacent comment, CommentOk | later line", 48, 440),
  ("walk: break after whites | later line", 310, 796), ("walk: separated comment, break | later line", 200, 504)]
#guard (rowHist breakRows (aliasPop ++ contentPop ++ npPop)) ==
  [("no walk (content) | SAME LINE", 803, 1325), ("walk: adjacent comment, CommentOk | later line", 0, 2),
  ("walk: break after whites | later line", 30, 118)]
#guard (rowHist breakRows (parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ dirs ++ lefts ++ fins ++ parks ++ props)) ==
  [("no walk (content) | SAME LINE", 15847, 19725), ("walk: adjacent comment, CommentOk | later line", 0, 40),
  ("walk: break after whites | later line", 3572, 5838), ("walk: separated comment, break | later line", 143, 61)]
#guard (rowHist whiteLineRows (hashPop ++ aliasPop)) ==
  [("base | white only | heads the rest", 2793, 6165), ("flow | white only | heads the rest", 1278, 2580)]
#guard (rowHist contentFlagRows (aliasPop ++ hashPop)) ==
  [("last alias | key not allowed | off column 0", 12, 132), ("last anchor | key not allowed | off column 0", 404, 541),
  ("last block scalar | key allowed | column 0", 72, 80), ("last block scalar | key allowed | off column 0", 184, 0),
  ("last scalar | key not allowed | off column 0", 1375, 3060), ("last tag | key not allowed | off column 0", 326, 220)]
#guard (rowHist armRows (hashPop ++ aliasPop)) ==
  [("MEMBER | last - | lands on [ or { | holds", 289, 169), ("MEMBER | last --- | lands on [ or { | holds", 16, 110),
  ("MEMBER | last ? | lands on [ or { | holds", 28, 98),
  ("MEMBER | last implicit : | lands on [ or { | holds", 16, 111),
  ("non-member | last - | lands on another printable | holds", 624, 1184),
  ("non-member | last --- | lands on another printable | holds", 208, 338),
  ("non-member | last ? | lands on another printable | holds", 174, 372),
  ("non-member | last implicit : | lands on another printable | holds", 455, 823)]

/-- The grammar half of the first (dropped) `BreakMovesLine`'s refuter `"a"#b⏎`: from the position behind the
scalar (column 3, rest `#b⏎`) the walk reaches the next line's start with no separator. -/
example : L4YAML.Proofs.PreprocessProduction.SSLCommentsFrom ⟨['#', 'b', '\n'], 3⟩ ⟨[], 0⟩ :=
  .inr ⟨by decide, ⟨['\n'], 5⟩, ⟨[], 0⟩, .mk _ _ _ (.cons _ ⟨['\n'], 5⟩ _ (by constructor <;> decide) (.nil _)),
    .break _ _ (.lf [] 5), .nil _⟩

/-! ### The content arm (item 981's sample) -/

/-- A content step that is not a block scalar leaves the key not allowed. -/
lemma content_flag {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok s') (hb : ¬ (c = '|' ∨ c = '>')) :
    s'.simpleKeyAllowed = false := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (simp at h; done)
  all_goals try (simp only [Except.ok.injEq] at h)
  all_goals try subst h
  all_goals try dsimp only
  all_goals first
    | exact L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.EntryBoundaryLayout.scanTag_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.StreamAccum.scanDoubleQuoted_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.StreamAccum.scanSingleQuoted_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.StreamAccum.scanPlainScalar_simpleKeyAllowed_false ‹_›
    | (rename_i hc _; exact absurd (by simpa using hc) hb)

/-- A landing on the scan state's line, off column 0, is across white space only and heads the rest. -/
def SameLineWhites (input : String) : Prop :=
  ∀ sc p c sp, ScanPrefix input sc → ScannerSurfCorr sc sp →
    scanNextToken_preprocess sc = .ok (some (p, c)) → p.line = sc.line → sc.col ≠ 0 →
    ∃ sp', GStar SSWhite sp sp' ∧ sp'.chars.head? = some c

/-- `SameLineWhites`, off `preprocess_some_ssl_comments_anyCol`, whose conclusion is: a left disjunct
`SSLCommentsFrom sp sp_mid ∧ sp_mid.col = 0 ∧ (SSLComments sp sp_mid ∨ CommentOk sc) ∧ (fresh save,
flag, floor)` or a right one `sp_mid = sp ∧ (line, tokens, stack and key kept)`; then
`GStar SSWhite sp_mid sp_ws ∧ GOpt SCNbCommentText sp_ws sp_prep ∧ ScannerSurfCorr s_prep sp_prep ∧
(sp_prep = sp_ws ∨ s_prep.peek? = none) ∧ LandingTabFacts …`.  READ: the walk and `sp_mid = sp`, the
white run, the comment, the correspondence, the peek.  NOT READ: `sp_mid.col = 0`, `CommentOk`, the
save/flag/floor, the right disjunct's kept fields, `LandingTabFacts` — none speaks of the line.  The
left disjunct puts a break between the two cursors (`not_breakBetween_of_line`) or ends the input. -/
lemma sameLineWhites (input : String) : SameLineWhites input := by
  intro sc p c sp path hcorr hp hl hc
  obtain ⟨sp_mid, sp_ws, sp_prep, hd, hws, hcmt, hcp, hpk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp p c hcorr hp
  have hpeek := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcp] at hpeek
  rcases hd with ⟨hf, h0, -⟩ | ⟨rfl, -⟩
  · exfalso
    have hsuf : sp_prep.chars <:+ sp_mid.chars := by
      refine List.IsSuffix.trans ?_ (L4YAML.Proofs.SurfaceSpan.gstar_suffix
        (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) hws)
      cases hcmt with
      | none => exact List.suffix_refl _
      | some _ h => exact L4YAML.Proofs.SurfaceSpan.scNbCommentText_suffix h
    have hbe : L4YAML.Proofs.SurfaceSpan.BreakBetween sp sp_mid ∨ atEnd sp_mid := by
      rcases hf with hssl | ⟨-, sp_cmt, sp_brk, hct, hbc, hst⟩
      · rcases L4YAML.Proofs.SurfaceSpan.sslComments_inline_or_breakOrEnd hssl with ⟨-, hz⟩ | h
        · exact absurd (hcorr.col_eq ▸ hz) hc
        · exact h
      · exact L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_left
          (L4YAML.Proofs.SurfaceSpan.scNbCommentText_suffix hct)
          (L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right
            (L4YAML.Proofs.SurfaceSpan.gstar_suffix (fun _ _ => L4YAML.Proofs.SurfaceSpan.slComment_suffix) hst)
            (L4YAML.Proofs.SurfaceSpan.sbComment_breakOrEnd hbc))
    rcases L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right hsuf hbe with hb | he
    · exact not_breakBetween_of_line hcorr hcp (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
        (Nat.le_of_eq hl) hb
    · simp [atEnd] at he; rw [he] at hpeek; cases hpeek
  · rcases hpk with rfl | hn
    · exact ⟨sp_prep, hws, hpeek⟩
    · rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcp, hpeek] at hn; cases hn

/-- The content arm of `ParkTokenArms`: no content step is in it. -/
lemma contentArm {input : String} {s sc p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some sc))
    {q : ScannerState} {d : Char} (hd : scanNextToken_dispatchContent q d = .ok sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hb : OpenLanding c)
    (hl : p.line = sc.line) (ha : sc.simpleKeyAllowed = true) (hc : sc.col ≠ 0) : False := by
  by_cases hbs : d = '|' ∨ d = '>'
  · obtain ⟨sp, hcorr⟩ := corr_of_prefix (path.step hs)
    rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs hcorr.end_eq hd
      with h0 | hoff
    · exact hc h0
    · obtain ⟨sp', hws, hh⟩ := sameLineWhites input sc p c sp (path.step hs) hcorr hp hl hc
      have := (hoff.to_surface hcorr).across_whites hws hh
        (by rcases hb with rfl | rfl <;> decide)
      rcases hb with rfl | rfl <;> rcases this with h | h <;> revert h <;> decide
  · rw [content_flag hd hbs] at ha; cases ha

/-! ## Item 982: the three expected-empty sides (skeleton and rows; nothing proved) -/

/-- Per base landing on `[` / `{`, the step passing or not, where one of the three sides holds off a
level's column: the sides, the key, the step, the two checks, what `ColonReads` reads.  A stop is a
passing step with the key saved on its line off a value's line that reads neither. -/
def emptyRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 && landsOnOpen s then
      let p := P205.prepS s
      let sides := (if s.offset != 0 && P269.finLastB s then ["finished"] else []) ++
        (if s.col == 0 && !s.allowDirectives then ["line start"] else []) ++
        (if decide ((p.col : Int) ≤ p.currentIndent) then ["at or left"] else [])
      let off := !(P278.topB p || P278.seqTopB p)
      let v := (p.implicitValueLine == some p.line) ||
        (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
      let key := p.simpleKeyAllowed && !v && p.simpleKey.pos.line == p.line
      let step := match scanNextToken s with
        | .ok (some t) => if t.flowLevel != 0 then "passes" else "passes, no flow"
        | .ok none => "ends" | .error e => "refused " ++ P260.kind e
      let chk (x : Except ScanError Unit) := match x with | .ok _ => "ok" | .error _ => "REFUSES"
      if !sides.isEmpty then
        out := out ++ [s!"{", ".intercalate sides} | {if off then "off a level" else "at a level"} | {
          if key then "key saved on its line" else "key not saved or on a value's line"} | step {step} | dangling {
          chk (scanNextToken_checkDanglingNode s p)} | bare {chk (scanNextToken_checkBareDocument p)} | {colonReadsB r p}"]
      else out := out ++ ["none of the three"]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- Rows inside the three statements: off a level, key saved on its line. -/
def inside (h : List (String × Nat × Nat)) : List (String × Nat × Nat) :=
  h.filter fun e => (e.1.splitOn "off a level | key saved on its line").length > 1

def emptyStops (rs : List String) : List (String × Bool) :=
  rs.filterMap fun r => if (emptyRows r).any (fun l => (l.splitOn "off a level | key saved on its line | step passes |").length > 1 &&
    (l.splitOn "NEITHER").length > 1) then some (r, P869.cls r == 0) else none

/-- A finished node, a line start, a dedent, in front of a flow key at every column 0–4. -/
def emptyPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["a\n", "\"a\"\n", "[a]\n", "- a\n", "- - a\n", "a: b\n", "a:\n  b\n", "a:\n  b: c\n", "--- a\n", "---\n", "...\n",
      "%YAML 1.2\n---\n", "a\n---\n", "a\n...\n", "&x a\n", "!t\n", "a: |\n x\n", "- a:\n    b\n", "? a\n", "? a\n: b\n",
      "a:\n    b: c\n", "- a\n- b\n", "*x\n", "a: &x\n", "\"a\" ", "[a] ", "--- \"a\" ", "- [a] ", "a # c\n", "a\r\n"] do
    for ind in ["", " ", "  ", "   ", "    "] do
      for k in ["[c]", "{c: d}", "[c]: d", "{c: d}: e", "[c] : d", "[c]:\n  d", "[\n c]: d", "[c]\n: d"] do
        out := out ++ [pre ++ ind ++ k]
  return out

#guard ((emptyPop.length, (emptyPop.filter fun r => P869.cls r == 0).length)) ==
  (1200, 328)
#guard (rowHist emptyRows emptyPop) ==
  [("at or left | at a level | key saved on its line | step passes | dangling ok | bare ok | NEITHER", 4, 4),
  ("finished | off a level | key saved on its line | step refused invalidBareDocument | dangling ok | bare REFUSES | NEITHER",
  0, 120),
  ("finished, at or left | at a level | key saved on its line | step passes | dangling ok | bare ok | NEITHER", 33, 39),
  ("finished, at or left | off a level | key not saved or on a value's line | step passes | dangling ok | bare ok | NEITHER",
  0, 40),
  ("finished, line start, at or left | at a level | key saved on its line | step passes | dangling ok | bare ok | NEITHER",
  4, 4),
  ("none of the three", 187, 205)]
#guard (inside (rowHist emptyRows (fins ++ parks ++ lefts ++ dirs ++ props))) ==
  [("finished | off a level | key saved on its line | step refused invalidBareDocument | dangling ok | bare REFUSES | NEITHER",
  0, 720),
  ("finished, line start | off a level | key saved on its line | step refused invalidBareDocument | dangling ok | bare REFUSES | NEITHER",
  0, 160)]
#guard (inside (rowHist emptyRows (parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop))) ==
  [("finished | off a level | key saved on its line | step refused invalidBareDocument | dangling REFUSES | bare REFUSES | NEITHER",
  0, 40),
  ("finished | off a level | key saved on its line | step refused invalidBareDocument | dangling ok | bare REFUSES | NEITHER",
  0, 452),
  ("finished, line start | off a level | key saved on its line | step refused invalidBareDocument | dangling ok | bare REFUSES | NEITHER",
  0, 63)]
#guard ((rowHist emptyRows (fins ++ parks ++ lefts ++ dirs ++ props ++ parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop)).filter fun e => (e.1.splitOn "key saved on its line | step passes |").length > 1 || e.1 == "none of the three") ==
  [("at or left | at a level | key saved on its line | step passes | dangling ok | bare ok | NEITHER", 236, 281),
  ("finished, at or left | at a level | key saved on its line | step passes | dangling ok | bare ok | NEITHER", 420,
  659),
  ("finished, line start, at or left | at a level | key saved on its line | step passes | dangling ok | bare ok | NEITHER",
  20, 56),
  ("none of the three", 2849, 2971)]
#guard (emptyStops (emptyPop ++ fins ++ parks ++ lefts ++ dirs ++ props ++ parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop)) ==
  []

/-- The two checks an open's step runs at its landing. -/
def Checks (sc p : ScannerState) : Prop :=
  scanNextToken_checkDanglingNode sc p = .ok () ∧ scanNextToken_checkBareDocument p = .ok ()

/-- OPEN, the shared inversion: an open's step that passed, passed both checks.  The library states
both converses, `scanNextToken_ok_checkDanglingNode` and `scanNextToken_ok_checkBareDocument` (the
second asks that the structural dispatch declined, `scanNextToken_dispatchStructural p c = .ok none`,
which a step into a flow collection gives; no lemma found by search).  Both resolve under
`L4YAML.Proofs.EmitterScannability`. -/
def OpenChecks (input : String) : Prop :=
  ∀ sc p c s1, ScanPrefix input sc → sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) →
    scanNextToken sc = .ok (some s1) → 1 ≤ s1.flowLevel → Checks sc p

/-- A side with the checks beside it: what each of the three is left to refute or read. -/
def CheckedReads (R : ScannerState → ScannerState → Prop) (input : String) : Prop :=
  LandingReads (fun sc p => R sc p ∧ Checks sc p) input

/-- Route: a side off the shared inversion and its checked form.  Compiles; not a payment. -/
lemma reads_of_checks {R : ScannerState → ScannerState → Prop} {input : String}
    (hC : OpenChecks input) (hR : CheckedReads R input) : LandingReads R input := by
  intro p ⟨sc0, c, path, h0, hp, hr, s1, hs1, h1⟩ hP hkl
  exact hR p ⟨sc0, c, path, h0, hp, ⟨hr, hC sc0 p c s1 path h0 hp hs1 h1⟩, s1, hs1, h1⟩ hP hkl

/-- OPEN ×3: the finished-node, line-start and at-or-left sides, each with the checks. -/
def FinishedChecked (input : String) : Prop :=
  CheckedReads (Side input fun sc p => OpenFinished ⟨input.toList, 0⟩ sc ∧ OffLevel p) input
def StartChecked (input : String) : Prop :=
  CheckedReads (Side input fun sc p => (∃ sp, ScannerSurfCorr sc sp ∧ sp.col = 0 ∧ sc.allowDirectives = false) ∧
    OffLevel p) input
def LeftChecked (input : String) : Prop :=
  CheckedReads (Side input fun _ p => (p.col : Int) ≤ p.currentIndent ∧ OffLevel p) input

/-- The three sides off four open facts.  Route compiles; nothing proved. -/
lemma emptySides_of_checks {input : String} (hC : OpenChecks input) (hF : FinishedChecked input)
    (hS : StartChecked input) (hL : LeftChecked input) :
    FinishedReads input ∧ StartReads input ∧ LeftReads input :=
  ⟨reads_of_checks hC hF, reads_of_checks hC hS, reads_of_checks hC hL⟩


/-! ## Item 984: `OpenChecks` and the finished side (rows first; constructed states NOT of a scan) -/

/-- Constructed states, not states of a scan: base level, every offset of a few inputs, tokens,
indents, flags varied, including shapes no scan reaches. -/
def openStates : List ScannerState :=
  ["[a]", "a\n [b]", "--- [a]", "\"a\"\n{b: c}", "...\n[a]", "%YAML 1.2\n[a]", "- [a]", "&x\n [a]", "---\n[a]"].flatMap fun inp =>
  (List.range (inp.utf8ByteSize + 1)).flatMap fun off => [0, 2].flatMap fun cl =>
  ([#[], #[⟨-1, false⟩], #[⟨-1, false⟩, ⟨0, false⟩], #[⟨-1, false⟩, ⟨1, false⟩], #[⟨-1, false⟩, ⟨0, true⟩, ⟨2, false⟩]] :
      List (Array IndentEntry)).flatMap fun ind =>
  ([#[], #[{ pos := ⟨0, 0, 0⟩, val := .streamStart }], #[{ pos := ⟨0, 0, 0⟩, val := .streamStart }, { pos := ⟨0, 0, 0⟩, val := .scalar "a" .plain }],
    #[{ pos := ⟨0, 0, 0⟩, val := .streamStart }, { pos := ⟨0, 0, 0⟩, val := .flowSequenceEnd }],
    #[{ pos := ⟨0, 0, 0⟩, val := .streamStart }, { pos := ⟨0, 0, 0⟩, val := .anchor "x" }],
    #[{ pos := ⟨0, 0, 0⟩, val := .streamStart }, { pos := ⟨0, 0, 0⟩, val := .alias "x" }, { pos := ⟨0, 0, 0⟩, val := .placeholder }],
    #[{ pos := ⟨0, 0, 0⟩, val := .documentStart }]] : List (Array (Positioned YamlToken))).flatMap fun tk =>
  [true, false].flatMap fun ska => [true, false].flatMap fun ad => [true, false].map fun dp =>
    { input := inp, inputEnd := inp.utf8ByteSize, offset := off, line := 1, col := cl, indents := ind, tokens := tk,
      simpleKeyAllowed := ska, allowDirectives := ad, directivesPresent := dp }

/-- (states, steps into a flow collection, of those: structural dispatch not declined, dangling
check refusing, bare-document check refusing). -/
def openTally (ss : List ScannerState) : Nat × Nat × Nat × Nat × Nat :=
  ss.foldl (fun (a : Nat × Nat × Nat × Nat × Nat) s =>
    match scanNextToken_preprocess s, scanNextToken s with
    | .ok (some (p, c)), .ok (some t) =>
      if s.flowLevel == 0 && t.flowLevel != 0 then
        (a.1 + 1, a.2.1 + 1,
          a.2.2.1 + (match scanNextToken_dispatchStructural p c with | .ok none => 0 | _ => 1),
          a.2.2.2.1 + (match scanNextToken_checkDanglingNode s p with | .ok _ => 0 | _ => 1),
          a.2.2.2.2 + (match scanNextToken_checkBareDocument p with | .ok _ => 0 | _ => 1))
      else (a.1 + 1, a.2)
    | _, _ => (a.1 + 1, a.2)) (0, 0, 0, 0, 0)

#guard (openTally openStates) ==
  (41440, 3582, 0, 0, 0)

/-- Per base landing on `[` / `{` behind a node or a property, off a level's column: what the last
token is (`FinishedLast`'s two sides), the key, an indent at the landing's column anywhere in the
stack, the bare-document check, the step, what `ColonReads` reads. -/
def finRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 && landsOnOpen s && s.offset != 0 then
      let p := P205.prepS s
      let last := match s.tokens.back? with
        | some t => if t.val.isNodeBody || t.val == .flowSequenceEnd || t.val == .flowMappingEnd then "node"
            else if t.val.isNodeProperty then
              (if (danglingNodePos? s).isSome && !s.needIndentCheck && !s.simpleKeyAllowed then "property (StayProp)"
               else "property (not StayProp)")
            else ""
        | none => ""
      let off := !(P278.topB p || P278.seqTopB p)
      let v := (p.implicitValueLine == some p.line) ||
        (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
      let key := p.simpleKeyAllowed && !v && p.simpleKey.pos.line == p.line
      let step := match scanNextToken s with
        | .ok (some t) => if t.flowLevel != 0 then "passes" else "passes, no flow"
        | .ok none => "ends" | .error e => "refused " ++ P260.kind e
      if last != "" && off then
        out := out ++ [s!"last {last} | {if key then "key saved on its line" else "key not saved or on a value's line"} | {
          if p.indents.any (fun e => e.column == (p.col : Int)) then "an indent at the column" else "no indent at the column"} | bare {
          match scanNextToken_checkBareDocument p with | .ok _ => "ok" | .error _ => "REFUSES"} | step {step} | {colonReadsB r p}"]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- A property, then a break or white space, in front of a flow key at columns 0–3. -/
def propPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["&x\n", "!t\n", "a: b\n&x\n", "a: b\n&x ", "- &x\n", "a: &x\n", "&x !t\n", "a:\n  b: c\n  &x\n", "- a\n- &x\n",
      "--- &x\n", "a: b\n!t\n", "&x\n\n", "a: b\n&x # c\n", "a: b\n&x\t", "? &x\n", "a: b\n!t &x\n", "- a: b\n  &x\n", "a: b\n&x\n&y\n"] do
    for ind in ["", " ", "  ", "   "] do
      for k in ["[c]", "{c: d}", "[c]: d", "{c: d}: e", "[c] : d", "[\n c]: d"] do
        out := out ++ [pre ++ ind ++ k]
  return out

#guard ((propPop.length, (propPop.filter fun r => P869.cls r == 0).length)) ==
  (432, 190)
#guard (rowHist finRows propPop) ==
  [("last property (StayProp) | key not saved or on a value's line | an indent at the column | bare ok | step refused invalidBareDocument | NEITHER",
  0, 6),
  ("last property (StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | NEITHER",
  24, 24),
  ("last property (StayProp) | key saved on its line | no indent at the column | bare ok | step refused invalidBareDocument | NEITHER",
  0, 84),
  ("last property (not StayProp) | key not saved or on a value's line | an indent at the column | bare ok | step passes | NEITHER",
  0, 12),
  ("last property (not StayProp) | key saved on its line | no indent at the column | bare ok | step passes | NEITHER",
  160, 32)]
#guard (rowHist finRows (emptyPop ++ fins ++ parks ++ lefts ++ dirs ++ props)) ==
  [("last node | key not saved or on a value's line | an indent at the column | bare ok | step passes | NEITHER", 0, 200),
  ("last node | key saved on its line | no indent at the column | bare REFUSES | step refused invalidBareDocument | NEITHER",
  0, 1000),
  ("last property (StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | NEITHER",
  20, 20),
  ("last property (not StayProp) | key not saved or on a value's line | an indent at the column | bare ok | step passes | NEITHER",
  0, 40),
  ("last property (not StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | NEITHER",
  373, 187),
  ("last property (not StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | marker",
  30, 90),
  ("last property (not StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | marker and tab",
  10, 30),
  ("last property (not StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | tab",
  20, 60),
  ("last property (not StayProp) | key saved on its line | no indent at the column | bare ok | step passes | NEITHER",
  530, 182)]
#guard (rowHist finRows (parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop)) ==
  [("last node | key not saved or on a value's line | an indent at the column | bare ok | step passes | NEITHER", 0, 245),
  ("last node | key not saved or on a value's line | an indent at the column | bare ok | step refused invalidBareDocument | NEITHER",
  0, 9),
  ("last node | key saved on its line | no indent at the column | bare REFUSES | step refused invalidBareDocument | NEITHER",
  0, 555),
  ("last property (StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | NEITHER",
  2, 4),
  ("last property (not StayProp) | key not saved or on a value's line | an indent at the column | bare ok | step passes | NEITHER",
  0, 25),
  ("last property (not StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | NEITHER",
  88, 42),
  ("last property (not StayProp) | key not saved or on a value's line | no indent at the column | bare ok | step passes | marker",
  20, 61),
  ("last property (not StayProp) | key saved on its line | no indent at the column | bare ok | step passes | NEITHER",
  177, 0)]

/-! ### The sample (item 984) -/

/-- `OpenChecks`, PROVED: both library converses apply once the structural dispatch is read as
declined, which a step into a flow collection gives (`dispatchStructural_preserves_flowLevel`). -/
lemma openChecks (input : String) : OpenChecks input := by
  intro sc p c s1 _ h0 hp hs h1
  have hdn := L4YAML.Proofs.EmitterScannability.scanNextToken_ok_checkDanglingNode hp hs
  have hfv := L4YAML.Proofs.EmitterScannability.scanNextToken_ok_checkFlowValueIndent hp hs
  refine ⟨hdn, L4YAML.Proofs.EmitterScannability.scanNextToken_ok_checkBareDocument hp ?_ hs⟩
  cases h : scanNextToken_dispatchStructural p c with
  | error e =>
    unfold scanNextToken at hs
    simp only [bind, Except.bind, hp, hdn, hfv, h] at hs
    cases hs
  | ok o =>
    cases o with
    | none => rfl
    | some s' =>
      exfalso
      unfold scanNextToken at hs
      simp only [bind, Except.bind, pure, Except.pure, hp, hdn, hfv, h, Except.ok.injEq, Option.some.injEq] at hs
      have := L4YAML.Proofs.ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h
      have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
      subst hs; omega

/-- Behind a node, a landing off a level's column with the key saved on
its line, off a value's line, is refused by the bare-document check. -/
def NodeBare (input : String) : Prop :=
  ∀ sc p c, ScanPrefix input sc → sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) →
    OpenLanding c → NodeLast sc → 0 < sc.offset → OffLevel p →
    (p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) → p.simpleKey.pos.line = p.line →
    scanNextToken_checkBareDocument p ≠ .ok ()

/-- The finished side with the checks, off `NodeBare`: the property half is refused by the dangling
check (`StayProp`'s own `danglingNodePos? sc ≠ none` with the key allowed at the landing). -/
lemma finishedChecked_of_nodeBare {input : String} (hN : NodeBare input) : FinishedChecked input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨⟨_, _, _, _, _, hoffs, hlast⟩, hoff⟩, _⟩, hdn, hbd⟩, s1, hs1, h1⟩ hP hkl
  exfalso
  rcases hlast with hn | ⟨_, hne, _, _⟩
  · exact hN sc0 p c path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hn hoffs hoff hP hkl hbd
  · unfold scanNextToken_checkDanglingNode at hdn
    rw [if_pos hP.1] at hdn
    split at hdn
    · cases hdn
    · exact hne ‹_›

/-! ### Rows for the two helper facts of `NodeBare` (every base landing, every landing character) -/

/-- (base landings off a level with the key allowed, off a sequence level's column; of those: an
indent at the landing's column; behind a node; of those behind a node: the last real token at the
landing does not complete a flow value). -/
def freeTally (rs : List String) : Nat × Nat × Nat × Nat := Id.run do
  let mut a : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
  for r in rs do
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      if s.flowLevel == 0 then
        match scanNextToken_preprocess s with
        | .ok (some (p, _)) =>
          let seqLvl := match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false
          if !(P278.topB p || P278.seqTopB p) && p.simpleKeyAllowed && !seqLvl then
            let node := match s.tokens.back? with
              | some t => t.val.isNodeBody || t.val == .flowSequenceEnd || t.val == .flowMappingEnd | none => false
            let comp := match lastRealTokenVal? p.tokens with | some t => t.completesFlowValue | none => false
            a := (a.1 + 1, a.2.1 + (if p.indents.any (fun e => e.column == (p.col : Int)) then 1 else 0),
              a.2.2.1 + (if node then 1 else 0), a.2.2.2 + (if node && !comp then 1 else 0))
        | _ => pure ()
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => fuel := 0
  return a

#guard freeTally (emptyPop ++ fins ++ parks ++ lefts ++ dirs ++ props ++ propPop) == (19203, 0, 1537, 0)
#guard freeTally (parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop) ==
  (23634, 0, 1078, 0)

/-! ### The sample, continued: `NodeBare` and the finished side -/

/-- Off a level, with the key allowed and off a sequence level's column, no indent sits at the
landing's column. -/
lemma landing_free {input : String} {sc p : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (h0 : sc.flowLevel = 0) (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hoff : OffLevel p) (ha : p.simpleKeyAllowed = true) (hns : ¬ SeqLevelOpen p) :
    (p.indents.any fun e => e.column == (p.col : Int)) = false := by
  have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hp B.base
  have hmono := L4YAML.Proofs.IndentStackMono.preprocess_mono hp B.mono
  have hR := L4YAML.Proofs.IndentReplay.repInv_of_prefix path
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
  have hnic := (L4YAML.Proofs.IndentReplay.RepInv_preprocess sc p c hp (dirInv_of_prefix path).2 hR.2 hR.1).2.2
    (by simp [ScannerState.inFlow, hfl, h0])
  have htop := (L4YAML.Proofs.ColFloor.preprocess_colfloor hp B.cf B.base).floor hnic
  cases hany : (p.indents.any fun e => e.column == (p.col : Int)) with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨e, he, hec⟩ := Array.any_eq_true'.mp hany
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
  have hle := hmono.le_last (p.indents.size - 1) (by omega) i hi (by omega)
  have hback : p.indents.back? = some p.indents[p.indents.size - 1] := by
    simp [Array.back?, Array.getElem?_eq_getElem (show p.indents.size - 1 < p.indents.size by omega)]
  have hcol : p.indents[p.indents.size - 1].column = (p.col : Int) := by
    have := beq_iff_eq.mp hec
    have : p.currentIndent = p.indents[p.indents.size - 1].column := by simp [ScannerState.currentIndent, hback]
    omega
  have hsz : 1 < p.indents.size := by
    rcases Nat.lt_or_ge 1 p.indents.size with h | h
    · exact h
    · have h1 : p.indents.size - 1 = 0 := by omega
      have hb : p.indents[0]? = some p.indents[p.indents.size - 1] := by simp [h1]
      rw [hbase] at hb; rw [← Option.some.inj hb] at hcol; simp at hcol
  obtain ⟨l, hl⟩ : ∃ l, levelsOf p = frameOf p.tokens p.indents[p.indents.size - 1] ++ l := by
    have hd : p.indents.toList = p.indents.toList.dropLast ++ [p.indents[p.indents.size - 1]] := by
      have := (List.dropLast_concat_getLast (l := p.indents.toList) (List.ne_nil_of_length_pos (by simp; omega))).symm
      rw [List.getLast_eq_getElem] at this; simpa using this
    unfold levelsOf
    rw [hd, List.drop_append_of_le_length (by simp; omega), List.reverse_append]
    exact ⟨_, rfl⟩
  unfold frameOf at hl
  split at hl
  · rename_i h; simp at h
    exact hoff.2 ⟨l, by rw [hl]; simp [FrameLevel.ofEntry, hcol, h.1]⟩
  · cases hq : p.indents[p.indents.size - 1].isSequence with
    | true => exact hns ⟨ha, _, hback, hq, hcol⟩
    | false => exact hoff.1 ⟨l, by rw [hl]; simp [FrameLevel.ofEntry, hcol, hq]⟩

/-- `NodeBare`, PROVED: the stack is unmoved (`preprocess_indents_eq_of_no_open_level`), so the last
real token is the park's node. -/
lemma nodeBare (input : String) : NodeBare input := by
  intro sc p c path h0 hp hc ⟨t, hbk, ht⟩ _ hoff hP _ hbd
  have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hfree := landing_free path h0 hp hoff hP.1 hP.2.2
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
  have hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true) := by
    rintro ⟨_, hb⟩
    have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
    rcases L4YAML.Proofs.ScalarProduction.atDocumentBoundary_peek p hb with h | h <;>
      rcases hc with rfl | rfl <;> simp [hpk] at h
  have hind := L4YAML.Proofs.StreamAccum.preprocess_indents_eq_of_no_open_level hp hnb B.base hfree
  have hsz : 0 < sc.tokens.size := by
    rcases Nat.eq_zero_or_pos sc.tokens.size with h | h
    · simp [Array.back?, h] at hbk
    · exact h
  have hbang : sc.tokens[sc.tokens.size - 1]! = t := by
    rw [Array.back?, Array.getElem?_eq_getElem (by omega)] at hbk
    rw [getElem!_pos sc.tokens _ (by omega)]; exact Option.some.inj hbk
  have hreal : L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens :=
    ⟨hsz, by rw [hbang]; rcases ht with h | h | h <;> (intro hq; simp [hq, YamlToken.isNodeBody] at h)⟩
  have hlast := L4YAML.Proofs.StreamAccum.preprocess_lastRealTokenVal_of_indents_eq hind hreal hp
  rw [hreal.lastRealTokenVal] at hlast
  have hcomp : t.val.completesFlowValue = true := by
    rcases ht with h | h | h
    · cases hv : t.val <;> simp_all [YamlToken.isNodeBody, YamlToken.completesFlowValue]
    · rw [h]; rfl
    · rw [h]; rfl
  unfold scanNextToken_checkBareDocument at hbd
  simp [ScannerState.inFlow, hfl, h0, hP.1, hfree, hlast, hbang, hcomp] at hbd

/-- The finished side of `LandingReads`, PROVED on the test tree (not a payment: no census leaf moves). -/
lemma finishedReads (input : String) : FinishedReads input :=
  reads_of_checks (openChecks input) (finishedChecked_of_nodeBare (nodeBare input))

/-! ## Item 985: the four remaining arms of `ParkTokenArms` (rows first) -/

/-- Each step kind in front of an open, a non-open, a tab, a comment, a non-printable, on its line
and on the next. -/
def armPop : List String :=
  ["%YAML 1.2", "%TAG ! x", "%FOO bar", "%YAML 1.2\n---\n%TAG ! x", "...", "a\n...", "---\n...", "a\n...\n...",
   "[a]", "{a: b}", "- [a]", "a: [b]", "[a]: b\n[c]", "-", "- -", "?", "? a\n:", "a:", "a: b\nc:", "- a:", "? -", "- ?",
   "\"a\":", "[a]:", "a:\n -", "- a\n-", "a: |\n x\nb:", "---\n-", "--- -", "? a\n: -", "&x a:", "!t ?"].flatMap fun f =>
  [" [c]", "\t[c]", "[c]", " {c: d}", " [c]: d", "\n[c]", "\n [c]", " x", " # c\n[d]", " \x01", " \uFEFF[c]", "  \t [c]: d",
   " [c] [d]", " [\n c]", "", " "].map fun e => f ++ e

/-- Every base state off column 0 behind a `%`, a `...`, a flow close or a block indicator: the key,
where the landing is and what it reads, `allowDirectives`, whether `ParkTokenArms`' conclusion holds. -/
def restRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let lt := lastTok s
    let arm := if lt == "%YAML" || lt == "%TAG" || (s.directivesPresent && lt != "---") then "%"
      else if lt == "..." then "..." else if lt == "flow close" then "flow close"
      else if lt == "-" || lt == "?" || lt == "explicit :" || lt == "implicit :" then "indicator " ++ lt else ""
    if s.flowLevel == 0 && s.col != 0 && arm != "" then
      let holds := (entryLastB s && !s.allowDirectives) || s.implicitValueLine == some s.line ||
        s.docStartLine == some s.line
      let land := match scanNextToken_preprocess s with
        | .ok (some (p, c)) => if p.line != s.line then "lands on a later line"
            else if c == '[' || c == '{' then "LANDS ON [ OR { ON ITS LINE" else "lands on its line, not an open"
        | .ok none => "ends" | .error e => "preprocess refused " ++ P260.kind e
      out := out ++ [s!"{arm} | key {if s.simpleKeyAllowed then "allowed" else "not allowed"} | {land} | allowDirectives {
        s.allowDirectives} | {if holds then "holds" else "fails"}"]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

#guard ((armPop.length, (armPop.filter fun r => P869.cls r == 0).length)) ==
  (512, 176)
#guard (rowHist restRows armPop) ==
  [("% | key allowed | ends | allowDirectives true | fails", 0, 17),
  ("% | key allowed | lands on a later line | allowDirectives true | fails", 0, 26),
  ("... | key allowed | ends | allowDirectives true | fails", 8, 0),
  ("... | key allowed | lands on a later line | allowDirectives true | fails", 18, 10),
  ("flow close | key not allowed | ends | allowDirectives false | fails", 67, 41),
  ("flow close | key not allowed | ends | allowDirectives false | holds", 23, 0),
  ("flow close | key not allowed | lands on a later line | allowDirectives false | fails", 0, 12),
  ("flow close | key not allowed | lands on a later line | allowDirectives false | holds", 0, 3),
  ("flow close | key not allowed | lands on its line, not an open | allowDirectives false | fails", 18, 34),
  ("flow close | key not allowed | lands on its line, not an open | allowDirectives false | holds", 0, 14),
  ("indicator - | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 33, 32),
  ("indicator - | key allowed | ends | allowDirectives false | holds", 14, 0),
  ("indicator - | key allowed | lands on a later line | allowDirectives false | holds", 3, 15),
  ("indicator - | key allowed | lands on its line, not an open | allowDirectives false | holds", 38, 47),
  ("indicator - | key allowed | preprocess refused trailingContent | allowDirectives false | holds", 0, 3),
  ("indicator ? | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 7, 5),
  ("indicator ? | key allowed | ends | allowDirectives false | holds", 4, 0),
  ("indicator ? | key allowed | lands on a later line | allowDirectives false | holds", 1, 4),
  ("indicator ? | key allowed | lands on its line, not an open | allowDirectives false | holds", 26, 28),
  ("indicator ? | key allowed | preprocess refused trailingContent | allowDirectives false | holds", 0, 1),
  ("indicator explicit : | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 4, 2),
  ("indicator explicit : | key allowed | ends | allowDirectives false | holds", 2, 0),
  ("indicator explicit : | key allowed | lands on a later line | allowDirectives false | holds", 1, 2),
  ("indicator explicit : | key allowed | lands on its line, not an open | allowDirectives false | holds", 9, 10),
  ("indicator implicit : | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 29, 36),
  ("indicator implicit : | key allowed | ends | allowDirectives false | holds", 14, 0),
  ("indicator implicit : | key allowed | lands on a later line | allowDirectives false | holds", 14, 22),
  ("indicator implicit : | key allowed | lands on its line, not an open | allowDirectives false | holds", 33, 46),
  ("indicator implicit : | key allowed | preprocess refused trailingContent | allowDirectives false | holds", 0, 1)]
#guard (rowHist restRows (emptyPop ++ fins ++ parks ++ lefts ++ dirs ++ props ++ propPop ++ parkPop ++ levelPop ++ compacts ++
  pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop)) ==
  [("% | key allowed | lands on a later line | allowDirectives true | fails", 260, 436),
  ("... | key allowed | lands on a later line | allowDirectives true | fails", 226, 158),
  ("flow close | key not allowed | ends | allowDirectives false | fails", 1229, 890),
  ("flow close | key not allowed | ends | allowDirectives false | holds", 249, 0),
  ("flow close | key not allowed | lands on a later line | allowDirectives false | fails", 71, 902),
  ("flow close | key not allowed | lands on a later line | allowDirectives false | holds", 9, 169),
  ("flow close | key not allowed | lands on its line, not an open | allowDirectives false | fails", 2407, 1622),
  ("flow close | key not allowed | lands on its line, not an open | allowDirectives false | holds", 0, 614),
  ("flow close | key not allowed | preprocess refused trailingContent | allowDirectives false | fails", 0, 20),
  ("indicator - | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 414, 425),
  ("indicator - | key allowed | ends | allowDirectives false | holds", 11, 0),
  ("indicator - | key allowed | lands on a later line | allowDirectives false | holds", 30, 91),
  ("indicator - | key allowed | lands on its line, not an open | allowDirectives false | holds", 1401, 3583),
  ("indicator - | key allowed | preprocess refused tabInIndentation | allowDirectives false | holds", 0, 63),
  ("indicator ? | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 100, 157),
  ("indicator ? | key allowed | ends | allowDirectives false | holds", 1, 0),
  ("indicator ? | key allowed | lands on a later line | allowDirectives false | holds", 71, 25),
  ("indicator ? | key allowed | lands on its line, not an open | allowDirectives false | holds", 617, 849),
  ("indicator explicit : | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 39, 11),
  ("indicator explicit : | key allowed | lands on its line, not an open | allowDirectives false | holds", 153, 151),
  ("indicator implicit : | key allowed | LANDS ON [ OR { ON ITS LINE | allowDirectives false | holds", 91, 157),
  ("indicator implicit : | key allowed | ends | allowDirectives false | holds", 462, 4),
  ("indicator implicit : | key allowed | lands on a later line | allowDirectives false | holds", 1272, 1868),
  ("indicator implicit : | key allowed | lands on its line, not an open | allowDirectives false | holds", 2989, 2455),
  ("indicator implicit : | key allowed | preprocess refused trailingContent | allowDirectives false | holds", 0, 15)]

/-! ### `directive_end` at constructed states (it is a fact of every state) -/

/-- Constructed states, not states of a scan: every offset of directive-shaped inputs. -/
def dirStates : List ScannerState :=
  ["%YAML 1.2", "%YAML 1.2 [a]", "%TAG ! x\n", "%TAG ! x {a: b}", "%FOO", "%FOO bar [a]\n", "%FOO bar # c\r\n[a]", "% [a]",
   "%YAML 1.2\t[a]", "%\uFEFF [a]", "%YAML 1.2 \x01", "%%", "a %YAML 1.2 [b]", "%TAG !e! tag:x,2000: [a]", "%YAML"].flatMap fun inp =>
  (List.range (inp.utf8ByteSize + 1)).flatMap fun off => [0, 3].flatMap fun cl =>
  [true, false].flatMap fun ad => [true, false].map fun sy =>
    { input := inp, inputEnd := inp.utf8ByteSize, offset := off, line := 1, col := cl, allowDirectives := ad,
      seenYamlDirective := sy }
/-- (states, directive scans that pass, of those: not parked at a break or the end). -/
def dirTally : Nat × Nat × Nat :=
  dirStates.foldl (fun a s => match scanDirective s with
    | .ok t => (a.1 + 1, a.2.1 + 1, a.2.2 + (match t.peek? with
        | none => 0 | some c => if L4YAML.CharPredicates.isLineBreakBool c then 0 else 1))
    | .error _ => (a.1 + 1, a.2)) (0, 0, 0)
#guard dirTally == (1424, 682, 0)

/-! ### The sample (item 985) -/

/-- A flow step that ends at the base level is a close: the key is not allowed behind it. -/
lemma flow_flag {q sc : ScannerState} {d : Char}
    (h : scanNextToken_dispatchFlowIndicators q d = .ok (some sc)) (h0 : sc.flowLevel = 0) :
    sc.simpleKeyAllowed = false := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       first
        | rfl
        | (exfalso; revert h0; simp [scanFlowSequenceStart, scanFlowMappingStart]; done))
    | (rename_i hq _ v hv; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       have := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hv
       simp at hq; omega)

/-- A block-indicator step's last token is the indicator's. -/
lemma indicator_last {q sc : ScannerState} {d : Char}
    (h : scanNextToken_dispatchBlockIndicators q d = .ok (some sc)) :
    ∃ t, sc.tokens.back? = some t ∧ (t.val = .blockEntry ∨ t.val = .key ∨ t.val = .value) := by
  have hemit : ∀ (u : ScannerState) (v : YamlToken), ∃ t, (u.emit v).tokens.back? = some t ∧ t.val = v := by
    intro u v; refine ⟨?_, ?_, ?_⟩
    rotate_left
    · simp only [ScannerState.emit]; exact Array.back?_push
    · rfl
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h; done)
  all_goals (rename_i v hv; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
  · obtain ⟨t, ht, hv'⟩ := hemit _ .blockEntry
    rw [← L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hv] at ht
    exact ⟨t, ht, .inl hv'⟩
  · obtain ⟨t, ht, hv'⟩ := hemit _ .key
    rw [← L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hv] at ht
    exact ⟨t, ht, .inr (.inl hv')⟩
  · obtain ⟨t, ht, hv'⟩ := L4YAML.Proofs.IndentReplay.scanValue_tokens _ _ hv
    exact ⟨t, by rw [← Array.getLast?_toList, ht]; simp, .inr (.inr hv')⟩

/-- The block-indicator arm: `-`, `?` and an explicit `:` are `EntryLast`; an implicit `:` sets
`implicitValueLine`. -/
lemma indicatorArm {q sc : ScannerState} {d : Char} (h : IndicatorStep q sc d) :
    (EntryLast sc ∧ sc.allowDirectives = false) ∨ sc.implicitValueLine = some sc.line := by
  obtain ⟨-, h⟩ := h
  have had : sc.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h]
    split <;> simp_all
  obtain ⟨t, ht, hv⟩ := indicator_last h
  by_cases hi : sc.implicitValueLine = some sc.line
  · exact .inr hi
  · exact .inl ⟨⟨t, ht, by rcases hv with h | h | h <;> simp [h, hi]⟩, had⟩

/-- The `...` arm: `scanDocumentEnd` leaves only a comment on the marker's line. -/
lemma docEndArm {input : String} {sc p q : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (hd : scanDocumentEnd q = .ok sc) (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hb : OpenLanding c) (hl : p.line = sc.line) (hc : sc.col ≠ 0) : False := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨sp', hws, hh⟩ := sameLineWhites input sc p c sp path hcorr hp hl hc
  exact L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites
    ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix hcorr.end_eq hd).to_surface hcorr) hws hh (by rcases hb with rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl <;> decide) (by rcases hb with rfl | rfl <;> decide)

/-- A directive's scan parks at a break or at the end of input. -/
lemma directive_end {s s' : ScannerState} (hok : scanDirective s = .ok s') :
    s'.peek? = none ∨ ∃ c, s'.peek? = some c ∧ L4YAML.CharPredicates.isLineBreakBool c = true := by
  unfold scanDirective at hok
  split at hok
  · cases hok
  · simp only at hok
    repeat' split at hok
    all_goals first
      | (cases hok; done)
      | (cases hok; exact L4YAML.Proofs.StructureProduction.skipToEndOfLine_at_break_or_eof _)

/-- The `%` arm: no landing on the directive's line. -/
lemma directiveArm {input : String} {sc p q : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (hd : scanDirective q = .ok sc) (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hb : OpenLanding c) (hl : p.line = sc.line) (hc : sc.col ≠ 0) : False := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨sp', hws, hh⟩ := sameLineWhites input sc p c sp path hcorr hp hl hc
  have hpk := directive_end hd
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcorr] at hpk
  cases hws with
  | nil => rw [hh] at hpk; rcases hb with rfl | rfl <;> simp at hpk <;> revert hpk <;> decide
  | cons _ m _ hw _ => cases hw <;> simp at hpk <;> revert hpk <;> decide

/-- `ParkTokenArms`, PROVED: one arm per step kind. -/
lemma parkTokenArms (input : String) : ParkTokenArms input := by
  intro s sc p c path hs hne h0 hp hb hl ha hc
  obtain ⟨q, d, -, hk | hk | hk | hk | hk⟩ := step_kind hs
  · exact (directiveArm (path.step hs) hk.2.2.2 hp hb hl hc).elim
  · rcases hk with ⟨-, rfl⟩ | ⟨-, hk⟩
    · exact (hne q rfl).elim
    · exact (docEndArm (path.step hs) hk hp hb hl hc).elim
  · rw [flow_flag hk.2 h0] at ha; cases ha
  · exact (indicatorArm hk.2).elim .inl (fun h => .inr (.inl h))
  · exact (contentArm path hs hk.2.2.2.2 hp hb hl ha hc).elim

/-- `ParkToken` and the off-level half of `ParkLineReads`, PROVED on the test tree (not a payment:
`ParkLineAt` is open and no census leaf moves). -/
lemma parkLineOff (input : String) : ParkLineOff input :=
  parkLineOff_of_token (parkToken_of_arms (parkTokenArms input))

/-! ## Item 990: `ParkLineAt`, the line-start side, the at-or-left side (rows first, a population built for each) -/

/-- Per base landing on `[` / `{` where one of the three holds — the park at a line's start (off a
level), the landing at or left of the top level (off a level), the park's line at a level's column —
the park's last token, the key, the step, what `ColonReads` reads.  A member is a passing step with
the key saved on its line; a stop is a member that reads neither. -/
def lastRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 && landsOnOpen s then
      let p := P205.prepS s
      let off := !(P278.topB p || P278.seqTopB p)
      let sides := (if s.col == 0 && !s.allowDirectives && off then ["line start"] else []) ++
        (if decide ((p.col : Int) ≤ p.currentIndent) && off then ["at or left"] else []) ++
        (if p.line == s.line && s.col != 0 && !off then ["park's line at a level"] else [])
      let v := (p.implicitValueLine == some p.line) ||
        (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
      let key := p.simpleKeyAllowed && !v && p.simpleKey.pos.line == p.line
      let pass := match scanNextToken s with | .ok (some t) => t.flowLevel != 0 | _ => false
      if !sides.isEmpty then
        out := out ++ [s!"{", ".intercalate sides} | last {lastTokB s} | {
          if key && pass then "MEMBER" else if key then "key saved, step refused" else "key not saved or on a value's line"} | {
          colonReadsB r p}"]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- Built for the line-start side: every park that could stand at column 0 in front of a flow key. -/
def startPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["|\n x\n", ">\n x\n", "a: |\n x\n", "- |\n x\n", "--- |\n x\n", "a: >-\n x\n\n", "- >+\n x\n\n", "a: |2\n   x\n",
      "a:\n  b: |\n   x\n", "- - |\n  x\n", "|\n", ">\n\n", "a: |\n", "a:\n", "-\n", "?\n", "? a\n:\n", "---\n", "--- \n", "&x\n",
      "!t\n", "[a]\n", "\"a\"\n", "a\n", "a\n\n", "a # c\n", "# c\n", "\n", "a: b\n", "- a\n", "---\n# c\n", "a: |\n x\n# c\n",
      "*x\n", "'a\n'\n", "\"a\n\"\n", "a\n b\n", "...\n---\n", "a: |\n x\n...\n---\n"] do
    for ind in ["", " ", "  ", "   "] do
      for k in ["[c]", "{c: d}", "[c]: d", "{c: d}: e", "[c] : d", "[\n c]: d"] do
        out := out ++ [pre ++ ind ++ k]
  return out

/-- Built for the at-or-left side: a flow key dedented to every column under nested levels. -/
def leftPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["a:\n    b: c\n", "a:\n  b:\n    c: d\n", "- a\n", "- - a\n", "-   - a\n", "a:\n- b\n", "a:\n  - b\n", "a:\n  - b: c\n",
      "- a:\n    b: c\n", "- a:\n  - b\n", "? a\n", "?   a\n", "? - a\n", "a:\n    - b\n", "- a: b\n  c:\n      d: e\n", "--- a:\n      b: c\n",
      "a:\n   b:\n      c:\n         d: e\n", "- - - a\n", "a:\n  b: c\n", "-\n  a: b\n", "a:\n  ? b\n", "a:\n  b: |\n   x\n"] do
    for ind in ["", " ", "  ", "   ", "    ", "     ", "      "] do
      for k in ["[c]", "[c]: d", "{c: d}: e", "[c] : d"] do
        out := out ++ [pre ++ ind ++ k]
  return out

/-- Built for `ParkLineAt`, space-only: a park and an open on one line under open levels. -/
def atPop : List String := Id.run do
  let mut out : List String := []
  for pre in ["", "a:\n", "a:\n  b: c\n", "- a\n", "a:\n- b\n", "a:\n  - b\n", "- - a\n", "- a: b\n", "a:\n  b:\n    c: d\n", "? a\n",
      "--- a: b\n", "a:\n    b: c\n", "- a:\n    b: c\n"] do
    for ind in ["", " ", "  ", "    "] do
      for park in ["- ", "-  ", "-   ", "? ", "?   ", ": ", "- - ", "- ? ", "? - ", "--- ", "---   ", "- -   ", "? ? "] do
        for k in ["[c]", "[c]: d", "{c: d}: e", "[c]\n: d"] do
          out := out ++ [pre ++ ind ++ park ++ k]
  return out

/-- Every base state at column 0 with `allowDirectives = false`, off the input's start: its last token. -/
def startParks (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 && s.col == 0 && !s.allowDirectives && s.offset != 0 then out := out ++ ["last " ++ lastTokB s]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

#guard ([startPop, leftPop, atPop].map fun rs => (rs.length, (rs.filter fun r => P869.cls r == 0).length)) ==
  [(912, 492), (616, 166), (2704, 976)]
#guard (rowHist lastRows startPop) ==
  [("at or left | last - | key not saved or on a value's line | NEITHER", 0, 6),
  ("at or left | last scalar | key not saved or on a value's line | NEITHER", 0, 18),
  ("line start | last block scalar | key saved, step refused | NEITHER", 0, 42),
  ("line start, at or left | last block scalar | key not saved or on a value's line | NEITHER", 0, 12)]
#guard (rowHist lastRows leftPop) ==
  [("at or left | last scalar | key not saved or on a value's line | NEITHER", 0, 64)]
#guard (rowHist lastRows atPop) ==
  []
#guard (rowHist lastRows (emptyPop ++ fins ++ parks ++ lefts ++ dirs ++ props ++ propPop ++ parkPop ++ levelPop ++ compacts ++
  pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop ++ armPop)) ==
  [("at or left | last - | key not saved or on a value's line | NEITHER", 0, 90),
  ("at or left | last ? | key not saved or on a value's line | NEITHER", 0, 2),
  ("at or left | last alias | key not saved or on a value's line | NEITHER", 0, 10),
  ("at or left | last anchor | key not saved or on a value's line | NEITHER", 0, 71),
  ("at or left | last flow close | key not saved or on a value's line | NEITHER", 0, 18),
  ("at or left | last implicit : | key not saved or on a value's line | NEITHER", 0, 2),
  ("at or left | last scalar | key not saved or on a value's line | NEITHER", 0, 371),
  ("at or left | last tag | key not saved or on a value's line | NEITHER", 0, 12),
  ("line start | last block scalar | key saved, step refused | NEITHER", 0, 223),
  ("line start, at or left | last block scalar | key not saved or on a value's line | NEITHER", 0, 57)]
#guard (rowHist startParks (startPop ++ leftPop ++ atPop ++ emptyPop ++ fins ++ parks ++ lefts ++ dirs ++ props ++ propPop ++
  parkPop ++ levelPop ++ compacts ++ pinned ++ savedPinned ++ contentPop ++ npPop ++ hashPop ++ aliasPop ++ armPop)) ==
  [("last block scalar", 222, 765)]

/-- Base states at column 0 with `allowDirectives = false` AT the input's start (`StartNode`'s other conjunct). -/
def startAtZero (rs : List String) : Nat := Id.run do
  let mut n := 0
  for r in rs do
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      if s.flowLevel == 0 && s.col == 0 && !s.allowDirectives && s.offset == 0 then n := n + 1
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => fuel := 0
  return n

#guard startAtZero (startPop ++ leftPop ++ atPop ++ emptyPop ++ npPop ++ armPop ++ propPop) == 0

/-! ### The sample (item 990) -/

/-- A base landing stands at or right of the top level. -/
lemma landing_floor {input : String} {sc p : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (h0 : sc.flowLevel = 0) (hp : scanNextToken_preprocess sc = .ok (some (p, c))) :
    p.currentIndent ≤ (p.col : Int) := by
  have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hR := L4YAML.Proofs.IndentReplay.repInv_of_prefix path
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
  exact (L4YAML.Proofs.ColFloor.preprocess_colfloor hp B.cf B.base).floor
    ((L4YAML.Proofs.IndentReplay.RepInv_preprocess sc p c hp (dirInv_of_prefix path).2 hR.2 hR.1).2.2
      (by simp [ScannerState.inFlow, hfl, h0]))

/-- The at-or-left side, PROVED empty: at or left of the top level and at or right of it is at it,
where `landing_free` finds no level. -/
lemma leftReads (input : String) : LeftReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨hle, hoff⟩, _⟩, _⟩ hP _
  exfalso
  have hfree := landing_free path h0 hp hoff hP.1 hP.2.2
  have hfl := landing_floor path h0 hp
  unfold ScannerState.currentIndent at hle hfl
  cases hb : p.indents.back? with
  | none => rw [hb] at hle; simp at hle; omega
  | some e =>
    rw [hb] at hle hfl
    have hm : e ∈ p.indents := Array.mem_of_back? hb
    have : (p.indents.any fun e => e.column == (p.col : Int)) = true :=
      Array.any_eq_true'.mpr ⟨e, hm, by simp at hle hfl ⊢; omega⟩
    rw [hfree] at this; cases this

/-- `ParkLineAt`, PROVED: behind `-`, `?` or an explicit `:` the top level is left of the cursor
(`AtIndent`, `Behind`), so a landing on that line is at no level's column. -/
lemma parkLineAt (input : String) : ParkLineAt input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨a, b, h₁, h₂, hws, hc⟩, hat⟩, _⟩, s1, hs1, h1⟩ hP hkl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hl := line_of_whites h₁ h₂ hin hws
  rcases parkToken_of_arms (parkTokenArms input) sc0 p c path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hl hP.1
    (by rw [← h₁.col_eq]; exact hc) with ⟨⟨t, hbk, ht⟩, -⟩ | hv | hd
  · exfalso
    have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
    have hbi : L4YAML.Proofs.StepFacts.blockInd t.val = true := by
      rcases ht with h | h | ⟨h, -⟩ <;> rw [h] <;> rfl
    have hwd : L4YAML.Proofs.StepFacts.indicator t.val = some 1 := by
      rcases ht with h | h | ⟨h, -⟩ <;> rw [h] <;> rfl
    obtain ⟨-, hti, -⟩ := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0 t hbk hbi
    obtain ⟨-, -, hcol⟩ := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 t hbk 1 hwd
    have hge := L4YAML.Proofs.Serialization.TraceOf.ContentTransports.preprocess_col_ge_of_line_eq hp hl
    have hci := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le hp B.mono B.base
    have hw : ∀ l ks, levelsOf p = l :: ks → (l.width : Int) = p.currentIndent := fun l ks h =>
      levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base hp B.base)
        (L4YAML.Proofs.IndentStackMono.preprocess_mono hp B.mono) h
    apply hat
    refine ⟨fun ⟨ks, h⟩ => ?_, fun ⟨ks, h⟩ => ?_⟩ <;> (have := hw _ _ h; simp at this; omega)
  · have hv' : p.implicitValueLine = some p.line := by
      rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine sc0 p c hp, hl]; exact hv
    exact absurd ⟨hv', hP.1⟩ hP.2.1
  · left
    unfold ScannerState.markerOnLine
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc0 p c hp, hl, hd]; simp

/-- The white side, PROVED on the test tree. -/
lemma whiteReads (input : String) : WhiteReads input :=
  whiteReads_of_parkLine (parkLine_of_split (parkLineOff input) (parkLineAt input))

/-- A base state of a scan at column 0 with
`allowDirectives = false` is behind a node, past the input's start. -/
def StartNode (input : String) : Prop :=
  ∀ sc, ScanPrefix input sc → sc.flowLevel = 0 → sc.col = 0 → sc.allowDirectives = false →
    NodeLast sc ∧ 0 < sc.offset

/-- The line-start side off `StartNode`: behind a node it is the finished side's refusal. -/
lemma startReads_of_node {input : String} (hN : StartNode input) : StartReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨sp, hcorr, hc0, had⟩, hoff⟩, _⟩, s1, hs1, h1⟩ hP hkl
  obtain ⟨hn, ho⟩ := hN sc0 path h0 (by rw [← hcorr.col_eq]; exact hc0) had
  exact (nodeBare input sc0 p c path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hn ho hoff hP hkl
    (openChecks input sc0 p c s1 path h0 hp hs1 h1).2).elim

/-- `StartNode`, PROVED, one arm per step kind: only a block scalar parks at column 0 with
`allowDirectives = false`. -/
lemma startNode (input : String) : StartNode input := by
  intro sc path h0 hc had
  cases path with
  | seed =>
    have : (StreamBridge.scanSeed input).allowDirectives = true := by
      delta StreamBridge.scanSeed; split
      · exact (L4YAML.Proofs.ScannerAllowDirectives.advance_preserves_allowDirectives _).trans rfl
      · rfl
    rw [this] at had; cases had
  | step hprev hs =>
    have hoff : 0 < sc.offset :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ sc hs)
    obtain ⟨q, d, hq, hk | hk | hk | hk | hk⟩ := step_kind hs
    · rw [(L4YAML.Proofs.DirectiveRuns.scanDirective_fields q sc hk.2.2.2).2.2,
        L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hk.2.2.2] at had; cases had
    · rcases hk with ⟨-, rfl⟩ | ⟨-, hk⟩
      · obtain ⟨ends, ds, htk, -, hds⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens q
        have := (L4YAML.Proofs.StepFacts.offset_behind_indicator (hprev.step hs) htk
          (wd := 3) (by rw [hds]; rfl)).2.2
        omega
      · rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hk] at had; simp at had
    · have hpk' := (adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)
      have hk2 := hk.2
      unfold scanNextToken_dispatchFlowIndicators at hk2
      simp only [bind, Except.bind, pure, Except.pure] at hk2
      repeat' split at hk2
      all_goals first
        | (cases hk2; done)
        | (simp only [Except.ok.injEq, Option.some.injEq] at hk2; subst hk2
           first
            | (exfalso; revert h0; simp [scanFlowSequenceStart, scanFlowMappingStart]; done)
            | (have := (L4YAML.Proofs.StaleCursorFloor.scanFlowSequenceEnd_cursor (s := adOf q)
                (by rw [hpk']; simp_all)).2; omega)
            | (have := (L4YAML.Proofs.StaleCursorFloor.scanFlowMappingEnd_cursor (s := adOf q)
                (by rw [hpk']; simp_all)).2; omega))
        | (rename_i hq' _ v hv; simp only [Except.ok.injEq, Option.some.injEq] at hk2; subst hk2
           have := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hv
           simp at hq'; omega)
    · have := L4YAML.Proofs.LineOpenGuard.dispatchBlockIndicators_col_pos
        ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hk.2.2
      omega
    · obtain ⟨-, hnd, hd⟩ := hk.2.2
      change (adOf q).col = 0 → atDocumentBoundary (adOf q) = false at hnd
      change scanNextToken_dispatchContent (adOf q) d = .ok sc at hd
      have hpk' := (adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)
      have hfl := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hd
      by_cases hpr : d = '&' ∨ d = '!'
      · have := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hpr hpk' hd; omega
      · rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_col_pos_or_armed
          (by simp [ScannerState.inFlow]; omega) (fun h => hpr (.inl h)) (fun h => hpr (.inr h)) hpk' hnd hd
          with ⟨hbs, -⟩ | h
        · obtain ⟨str, sty, htk⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchContent_blockScalar_tokens
            hd (fun h => hpr (.inl h)) (by rcases hbs with rfl | rfl <;> decide) (fun h => hpr (.inr h)) hbs
          exact ⟨⟨_, by rw [htk]; exact Array.back?_push, .inl rfl⟩, hoff⟩
        · omega

/-- The line-start side, PROVED on the test tree. -/
lemma startReads (input : String) : StartReads input := startReads_of_node (startNode input)

/-- **`SavedOnLine`, PROVED on the test tree** off its consumer and four producers.  Not a payment:
`closeKeyRest` still asks `UnsavedOnLine`, and nothing here is in the library. -/
lemma savedOnLine (input : String) : SavedOnLine input :=
  savedOnLine_of_reads (colonRefused input) (whiteReads input) (finishedReads input) (startReads input)
    (leftReads input)

/-! ### `closeKeyRest` by build (item 990's skeleton; outside the sample's lines) -/

/-- **`closeKeyRest` by build**: `SideCloseKeyRest` off `CloseLine`, `SavedOnLine` and a third
hypothesis, `UnsavedOnLine` (the opens that did not save their key).  Route compiles; not a payment. -/
lemma closeKeyRest_of {input : String} (C : CloseLine input) (S : SavedOnLine input)
    (U : UnsavedOnLine input) : SideCloseKeyRest input :=
  sides_of_goals C (savedOff_of_line S) (unsavedOff_of_line U)

/-- With `CloseLine` (item 960) and `SavedOnLine` proved on the test tree, one hypothesis is left. -/
lemma closeKeyRest_of_unsaved {input : String} (U : UnsavedOnLine input) : SideCloseKeyRest input :=
  closeKeyRest_of (closeLine input) (savedOnLine input) U

/-! ## Item 992: `UnsavedOnLine` (rows first, on the statement's own text) -/

/-- Per base open that did not save its key off a value's line (`UnsavedOnLine`'s `P`), followed to
its base close: whether the walk owes it (a mirror of `Owed`), which disjunct of `PropOpenOwed` the
two states read, the park's last token, and what stands behind the close.  A MEMBER has the old key
possible on the landing's line and a `:` on that line that the block-indicator dispatch TAKES
(`IndicatorStep`): the conclusion fails there. -/
def unsavedRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut cur : Option (String × ScannerState) := none
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let nb := P287.nextFlag s b t
      if s.flowLevel == 0 && t.flowLevel != 0 then
        let p := P205.prepS s
        cur := if !p.simpleKeyAllowed && p.implicitValueLine != some p.line then
          some (s!"{if nb then "owed" else "not owed"} | {
            if decide (s.line < p.line) then "open on a later line" else if s.col == 0 then "park at column 0"
            else if p.offset == s.offset then "open right behind the park"
            else if s.simpleKey.pos.line != p.line then "key saved on another line" else "no PropOpenOwed disjunct"} | last {
            lastTokB s}", p) else none
      if s.flowLevel != 0 && t.flowLevel == 0 then
        match cur with
        | some (lab, p) =>
          let behind := match scanNextToken_preprocess t with
            | .ok (some (q, ':')) =>
              if !(p.simpleKey.possible && p.simpleKey.pos.line == p.line) then "the open's key not possible on its line"
              else if q.simpleKey != t.simpleKey || !q.simpleKey.possible then "the `:` saves or loses the key"
              else if q.line != p.line then "the `:` on a later line"
              else if !(match q.explicitKeyLine with
                  | some l => l == q.line || (q.simpleKey.pos.offset != q.offset && q.simpleKey.pos.line != l) | none => true) then
                "a `?` pending on another line"
              else (match scanNextToken_dispatchBlockIndicators (P146.ad q) ':', scanNextToken t with
                | .ok (some _), .ok (some _) => "MEMBER: the `:` PASSES"
                | .ok none, .ok (some _) => "the block dispatch declines the `:`, the step passes"
                | _, .error e => "the `:` refused " ++ P260.kind e
                | _, _ => "ends")
            | .ok (some _) => "no `:` next" | .ok none => "ends" | .error e => "preprocess refused " ++ P260.kind e
          out := out ++ [lab ++ " | " ++ behind]
          cur := none
        | none => pure ()
      b := nb
      s := t
    | _ => fuel := 0
  return out

/-- Built for the unsaved opens: a property run, a scalar, an alias or a flow close in front of a flow
key on its line, adjacent, behind a tab, across a line; after `-`, `?`, an explicit `:`, `---`, and
inside a compact mapping. -/
def unsavedPop : List String := Id.run do
  let mut out : List String := []
  for ctx in ["", "- ", "? ", "? a\n: ", "--- ", "- - ", "a:\n  - ", "- a: b\n  ", "- &x b: &y\n  ", "a:\n  - &x !t b: &y\n  ",
      "? &x a\n: ", "- ? ", "a: b\n", "--- |\n x\n"] do
    for park in ["&x ", "!t ", "&x !t ", "!t &x ", "&x", "!t", "&x\t", "&x  ", "&x\n", "&x\n  ", "!u\n !v ", "*x ", "\"a\" ", "'a' ",
        "[a] ", "{a: b} ", "[a]", "a ", "&x &y ", "!t !u "] do
      for k in ["[c]", "{c: d}", "[c]: d", "{c: d}: e", "[c] : d", "[\n c]: d", "[c]\n: d", "[c]:\n  d", "[[c]]: d"] do
        out := out ++ [ctx ++ park ++ k]
  return out

#eval (unsavedPop.length, (unsavedPop.filter fun r => P869.cls r == 0).length)
#eval rowHist unsavedRows unsavedPop
#eval rowHist unsavedRows P960.unsaved
#eval rowHist unsavedRows P960.pop
#eval rowHist unsavedRows P960.markers
#eval rowHist unsavedRows (propPop ++ npPop ++ hashPop ++ aliasPop ++ armPop ++ contentPop ++ props ++ pinned ++ savedPinned)

end Tests.AdversarialInstantiation.SavedOnLineRows
