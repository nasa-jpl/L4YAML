module

public import Tests.AdversarialInstantiation.ScalarReadRows
public meta import Tests.AdversarialInstantiation.ScalarReadRows
public import Tests.Guards.Proofs.ScalarReadPrice

/-!
# Item 1006 — the scanner's scalar indentation against the park's node, and `BarRead`, rowed before the skeleton

Rows only.  Each state of a scan outside flow whose separations end at `|` or `>` is filed by its park and by whether a
property stands in front, on and off the cursor relation, whether or not the scanner takes the step.  The grammar is read
by the search `P868B` / `Tests.TraceEnum`, not proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1006
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.TraceOf (skipSep blockScalarStop)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.PreprocessIndentStable (minContentIndentOf)
open L4YAML.Tests.Guards.ScalarReadPrice (nodeN)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1005 (parks)
open Tests.TraceEnum (T sSLComments tBlockNode lift talt)

/-- The head with the park's production behind a property read as a block node or comments, no compact collection. -/
def head977 (i : String) (s : ScannerState) : T :=
  if (propsOf s).isEmpty || !(parkOf s == .value || parkOf s == .blockEntry || parkOf s == .key) then P868B.blockHead i s
  else
    let n := topWidth s + 1
    let node := talt (tBlockNode n (if parkOf s == .blockEntry then .blockIn else .blockOut)) (lift sSLComments)
    -- the text differs from `blockHead` in this alternative alone, so the readings it adds and drops are the node's
    fun a =>
      let old := P868B.node i s a
      let new := node a
      ((P868B.blockHead i s a).filter fun r => new.contains r || !old.contains r) ++ new

def names : List String :=
  ["states", "on twin", "bar readings", "bar readings not at stop(nodeN)", "separation readings", "separation readings completed",
   "completed readings", "BarRead false", "cut≠levels on twin", "cut≠levels off twin", "bar readings with q.col<topWidth",
   "steps on twin", "indent≠nodeN on twin", "steps off twin", "indent≠nodeN off twin", "surf p≠skipSep (steps)",
   "stop(indent)≠surf s' (steps)", "ScalarRead false", "stop(nodeN+1) differs (steps on twin)",
   "stop(nodeN-1) differs (steps on twin, nodeN>0)", "BarRead false, 977", "completed readings differ, 977",
   "on twin, no step", "levels at a document park", "surf col < topWidth+1 at an indicator park",
   "indent≠nodeN though cut=levels, finished out", "IndentBar false",
   "FinishedBar false", "BareCut/PropCut false", "PropBar false", "SurfBar false", "PropCut false, 977", "PropBar false, 977"]

/-- The counters `names` of one state. -/
def row (i : String) (s : ScannerState) : List Nat :=
  let a := surf i s
  let q := skipSep a
  let ls := levelsOf s
  let n := nodeN s
  let cut := cutLevels q.col ls
  let b2n := fun (b : Bool) => b.toNat
  let completes := fun (st : ScannerState) (ls : List _) (b : SurfPos) =>
    (Tests.TraceEnum.tseq (P868B.tails i st ls) P868B.rest b).any fun (fin, _) => fin.chars.isEmpty
  let barAt := fun (b : SurfPos) => (blockScalarStop n q).any fun p => (sSLComments p).contains b
  let ends := fun (h : T) => ((h a).map (·.1)).eraseDups
  let old := ends (P868B.blockHead i s)
  let bars := old.filter fun b => skipSep b != q
  let seps := old.filter fun b => skipSep b == q
  let full := old.filter (completes s ls)
  let full' := (ends (head977 i s)).filter (completes s ls)
  let bad := fun (l : List SurfPos) => (l.filter fun b => !(barAt b && cut == ls)).length
  let bare := (propsOf s).isEmpty
  let bars' := (ends (head977 i s)).filter fun b => skipSep b != q
  let cutBad := fun (l : List SurfPos) => (l.filter fun b => barAt b && cut != ls).length
  let propBad := fun (l : List SurfPos) => (l.filter fun b => !barAt b || parkOf s == .finished || parkOf s == .other).length
  let pre := match scanNextToken_preprocess s with | .ok (some (p, _)) => some p | _ => none
  let on := !full.isEmpty
  let step := match scanNextToken s, scanNextToken_preprocess s with
    | .ok (some s'), .ok (some (p, _)) => some (s', p)
    | _, _ => none
  let doc := [Park.streamStart, .documentStart, .documentEnd, .directive].contains (parkOf s)
  let ind := [Park.value, .blockEntry, .key].contains (parkOf s)
  let at' := fun (f : ScannerState → ScannerState → Bool) => b2n (step.any fun (s', p) => f s' p)
  let offI := fun (_ p : ScannerState) => minContentIndentOf p != n
  let blank := fun (s' : ScannerState) => (charBefore i s'.offset).any fun c => c == ' ' || c == '\t'
  [1, b2n on, bars.length, (bars.filter (!barAt ·)).length, seps.length, (seps.filter (completes s ls)).length,
   full.length, bad full, b2n (on && cut != ls), b2n (!on && cut != ls),
   (bars.filter fun _ => q.col < topWidth s).length,
   at' fun _ _ => on, at' fun s' p => on && offI s' p, at' fun _ _ => !on, at' fun s' p => !on && offI s' p,
   at' fun _ p => surf i p != q, at' fun s' p => blockScalarStop (minContentIndentOf p) q != some (surf i s'),
   at' fun s' _ => on && !((P868B.done (blank s') (surf i s')).any fun (b, _) => completes s cut b),
   at' fun _ _ => on && blockScalarStop (n + 1) q != blockScalarStop n q,
   at' fun _ _ => on && n > 0 && blockScalarStop (n - 1) q != blockScalarStop n q,
   bad full', b2n (full.any (!full'.contains ·) || full'.any (!full.contains ·)),
   b2n (on && step.isNone), b2n (doc && !ls.isEmpty), b2n (ind && a.col < topWidth s + 1),
   at' fun s' p => cut == ls && parkOf s != .finished && offI s' p,
   at' fun s' p => cut == ls && parkOf s != .finished && parkOf s != .other && offI s' p,
   if bare && parkOf s == .finished then bars.length else 0, cutBad bars, if bare then 0 else propBad bars,
   b2n (pre.any fun p => surf i p != q), if bare then 0 else cutBad bars', if bare then 0 else propBad bars']

/-- a state of a scan outside flow whose separations end at `|` or `>` -/
def atBar (i : String) (s : ScannerState) : Bool :=
  s.flowLevel == 0 && ((skipSep (surf i s)).chars.head?.any fun c => c == '|' || c == '>')

/-- Per park, property and membership (cell `4 * park + 2 * property + member`): `row` summed over the states of the
scan, the one it stops at included. -/
def table (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (List Nat) := Array.replicate 36 (names.map fun _ => 0)
  for i in rows do
    let (st, last) := steps i
    let bars := (st.map (·.1) ++ [last]).filter (atBar i)
    if !bars.isEmpty then
      let mem := (!(Tests.TraceEnum.traces i).isEmpty).toNat
      for s in bars do
        let c := 4 * parks.idxOf (parkOf s) + 2 * (!(propsOf s).isEmpty).toNat + mem
        t := t.modify c (·.zipWith (· + ·) (row i s))
  return t.toList

/-- the inputs with a state where one of the counters `ks` is not 0 -/
def witness (rows : List String) (ks : List Nat) (n : Nat := 5) : List String :=
  (rows.filter fun i =>
    let (st, last) := steps i
    (st.map (·.1) ++ [last]).any fun s => atBar i s && ks.any fun k => (row i s).getD k 0 != 0).take n

/-- Directed at a property in front: every park, one and two properties on one line and over lines, a second property left
of the levels, header forms, bodies at and around the node's indentation, what follows. -/
def directedProp : List String :=
  ["", "--- ", "---\n", "a\n...\n", "%FOO\n---\n", "- ", "? ", "k: ", "k:\n", "k:\n  ", "- - ", "- - - ", "? a\n: ", "- k: ", "k:\n- ", "? - ",
   "k:\n  j:\n    ", "- - a\n  - ", "k: v\n"].flatMap fun f =>
    ["&x ", "!t ", "&x !t ", "&x\n", "&x\n ", "&x\n  ", "&x\n    ", "&x\n!t ", "&x\n  !t ", "&x # c\n   ", "&x\t"].flatMap fun p =>
      ["|", ">-", "|1", ">2+", "| # c"].flatMap fun h =>
        ["", "\n", "\na\n", "\n a\n", "\n  a\n", "\n   a\n b\n", "\n\n    a\n"].flatMap fun b =>
          ["", "- c\n", "k: c\n", "  - c\n", "...\n", "# c\n"].map fun t => f ++ p ++ h ++ b ++ t

/-- Directed at a dedent in front of the scalar and at a body between two nodes' indentations. -/
def directedDedent : List String :=
  ["- ", "- - ", "- - - ", "k:\n  j:\n    ", "k:\n  - ", "? - ", "- k:\n    j: ", "k:\n  j: ", "? k:\n    j: "].flatMap fun f =>
    ["", "\n", "\n ", "\n  ", "\n   ", "\n    ", "\n     ", "a\n", "a\n ", "a\n  ", "# c\n ", "\t"].flatMap fun g =>
      ["|", ">", "|1", "|-"].flatMap fun h =>
        ["", "\n", "\na", "\n a", "\n  a", "\n   a", "\n    a", "\n     a"].flatMap fun b =>
          ["", "\n", "\n- c", "\nk: c", "\n  - c", "\n  k: c"].map fun t => f ++ g ++ h ++ b ++ t

end Tests.AdversarialInstantiation.P1006
