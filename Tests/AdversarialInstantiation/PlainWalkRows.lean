module

public import Tests.AdversarialInstantiation.NodeWalkRows
public meta import Tests.AdversarialInstantiation.NodeWalkRows

/-!
# Item 970 — the `here × plain` leaf's bare reading: rows

Rows only, no statement is proved and nothing is paid.  Item 953 found `ReadStop`'s first conjunct false for `plain`
at 12,105 of 39,577 member steps of the three-word sweep.  `causeRow` splits those steps by cause; `tailRow` reads
the statement that asks the stop only of a reading that goes on to the document's end (route A):

    ∀ n m₀ m e, n₀ s ≤ n → TFlowNode n .flowOut q m₀ e → SSLComments m₀ m → SForbiddenFree q m₀ →
      (∃ fin ev, TSeq (Tails i s (levelsOf s)) Rest m fin ev ∧ fin.chars = []) → GOpt SSeparateInLine m₀ (surf i s')

with `q := skipSep (surf i s)` and `n₀ s := if (levelsOf s).isEmpty then 0 else topWidth s + 1`.  Searches over the
grammar's mirror, none proved against its `Prop`; `SForbiddenFree` is read by `marker`, a three-character test, and a
universal over an indentation is taken up to the input's length.  The directed population is pinned; the sweeps are
read by `lake -d suite exe plainwalksweep` only, by hand, twice.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P970
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front directed)

/-- a line of `cs` starts with `---` or `...`: the twin's reading of `SForbiddenFree`, weaker than its text -/
def marker (cs : List Char) (atLineStart : Bool) : Bool := Id.run do
  let mut ls := atLineStart
  let mut l := cs
  for _ in [0:cs.length] do
    if ls && (l.take 3 == ['.', '.', '.'] || l.take 3 == ['-', '-', '-']) then return true
    ls := l.head? == some '\n'
    l := l.tail
  return false

/-- the text between two positions of one input, the first in front -/
def gap (a b : SurfPos) : List Char := a.chars.take (a.chars.length - b.chars.length)

/-- the bare `plain` member steps from a state on the cursor twin, and the readings of a flow node with comments
behind that do not stop where the scanner does, by cause: `[steps, none, trailing blanks, through a document marker,
short of a continuation line, blanks and short, past a later entry]` -/
def causeRow (rows : List String) : List Nat := Id.run do
  let mut t := Array.replicate 7 0
  for i in rows do
    if !(traces i).isEmpty then
      for (s, s') in (steps i).1 do
        if front s == 0 && P868B.cursorB i s && armOf s == some Arm.plain then
          let q := skipSep (surf i s)
          let e := surf i s'
          let bad := (List.range (i.length + 2)).flatMap fun n => ((tFlowNode n .flowOut q).map (·.1)).filter fun m =>
            m != e && !(sSLComments m).isEmpty
          let short := bad.filter fun m => m.chars.length > e.chars.length
          let blank := short.any fun m => !(gap m e).contains '\n'
          let multi := short.any fun m => (gap m e).contains '\n'
          let long := bad.filter fun m => m.chars.length ≤ e.chars.length
          let k := if bad.isEmpty then 1 else if blank && multi then 5 else if blank then 2 else if multi then 4
            else if long.any fun m => marker (gap e m) (e.col == 0) then 3 else 6
          t := (t.modify 0 (· + 1)).modify k (· + 1)
  return t.toList

/-- route A at the `plain` steps outside flow from a state on the cursor twin; rows: members with no property in
front, members behind one, non-members likewise; columns: `[steps, no reading reaches the end, the statement false,
false with the exact stop, false without the marker test, false without n₀ ≤ n, false with the follow in place of
the tail]` -/
def tailRow (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 4 (Array.replicate 7 0)
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if front s < 2 && P868B.cursorB i s && armOf s == some Arm.plain then
        let q := skipSep (surf i s)
        let e := surf i s'
        let n0 := if (levelsOf s).isEmpty then 0 else topWidth s + 1
        let rd := (List.range (i.length + 2)).flatMap fun n => (tFlowNode n .flowOut q).flatMap fun (m₀, _) =>
          (sSLComments m₀).map fun m => (n, m₀, m)
        let ends := ((rd.map (·.2.2)).eraseDups).filter fun m =>
          (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any fun (fin, _) => fin.chars.isEmpty
        let free := fun (m : SurfPos) => !marker (gap q m) (q.col == 0)
        let bl := fun (m : SurfPos) => (gopt sSepInLine m).contains e
        let ok := fun (x : Nat × SurfPos × SurfPos) => ends.contains x.2.2 && free x.2.1 && x.1 ≥ n0
        let fs := [true, !(rd.any ok), !(rd.all fun x => !ok x || bl x.2.1), !(rd.all fun x => !ok x || x.2.1 == e),
          !(rd.all fun x => !(ends.contains x.2.2 && x.1 ≥ n0) || bl x.2.1),
          !(rd.all fun x => !(ends.contains x.2.2 && free x.2.1) || bl x.2.1),
          !(rd.all fun x => !(decide (BStopAt x.1 (skipSep x.2.2)) && free x.2.1 && x.1 ≥ n0) || bl x.2.1)]
        t := t.modify (front s + (if mem then 0 else 2)) fun r => r.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
  return t.toList.map (·.toList)

/-- directed: the five causes' smallest inputs, multi-line plain scalars, comments, blank lines, behind `...` and
`---`, a block key and value, a sequence entry, one and two properties over one to three lines, flow -/
def extra : List String := ["a\na", "a\n---", "a ", "a\n- ", "? a\n? ", "a\n b\n c", "a\n\n b", "- a\n  b\n- c",
  "k: a\n  b\nj: c", "a # c\n", "a\n# c\nb", "a\n...\n", "--- a\n b\n---\nc", "a\n \nb", "- a\n\n  b", "k:\n  a\n  b",
  "? a\n  b\n: c", "a b\nc: d", "&x a\n b", "&x !t a\nb", "&x\n!t a\n b", "&x\n!t\na\nb", "- &x a\n  b", "[a\n b]",
  "[a\nb, c]", "{a\n b: c}", "[? a\n b]", "{? a\nb : c}"]

def pinned : List String := (extra ++ (directed.filter (·.1 == Arm.plain)).flatMap (·.2.2)).eraseDups

/-- the directed population: every cause is reached, and route A is false at no step; non-members: no step -/
def expectedCause : List Nat := [40, 18, 3, 3, 14, 1, 1]
def expectedTail : List (List Nat) :=
  [[40, 6, 0, 4, 4, 2, 15], [8, 1, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]]
#guard causeRow pinned == expectedCause
#guard tailRow pinned == expectedTail

end Tests.AdversarialInstantiation.P970
