module

public import Tests.AdversarialInstantiation.CloseKeyLineRows
public meta import Tests.AdversarialInstantiation.CloseKeyLineRows

/-!
# `SavedOnLine`'s rows

Every base close of a flow key whose open saved its own key, off a value's line and a sequence level's
column (`CloseKeySide.SavedOnLine`'s opens), by the open's class, by whether the close and the next landing
stand on the open's line, and by what the mirror reads of the `:` there.  A search on Boolean mirrors,
not a proof.  The proof the rows priced (`savedOnLine`, `closeKeyRest_of_unsaved`) moved to
`L4YAML.Proofs.Serialization.TraceOf.CloseKeySide` (item 1058); only rows are left here.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.SavedOnLineRows
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.CloseKeySide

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







/-! ## The four open facts, each split at the landing (skeletons; nothing proved)

The `:` of `SavedOnLine` is refused by one of two reads at the landing: the `---` marker on its line
(`scanValueValidate`, `contentOnDocumentStartLine`) or a tab in the white run in front of the saved
key (`scanValueIndentTabCheck`, `tabInIndentation`).  `ColonRefused` is the consumer, shared by the
four; `LandingReads R` is the producer for the side `R`: an owed open by `R` that saved its key on
its own line reads one of the two, or does not exist. -/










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










/-! ### `closeKeyRest` by build (item 990's skeleton; outside the sample's lines) -/



end Tests.AdversarialInstantiation.SavedOnLineRows
