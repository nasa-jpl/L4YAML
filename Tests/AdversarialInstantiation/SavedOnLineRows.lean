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

end Tests.AdversarialInstantiation.SavedOnLineRows
