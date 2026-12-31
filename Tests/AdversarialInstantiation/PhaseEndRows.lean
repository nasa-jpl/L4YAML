module

public import Tests.AdversarialInstantiation.PhaseFinalRows
public meta import Tests.AdversarialInstantiation.PhaseFinalRows

/-!
# Item 1065 — the loop's end checks against the two readings at the last state, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1065
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation.P1037 Tests.AdversarialInstantiation.P1039 Tests.AdversarialInstantiation.P1059
open Tests.AdversarialInstantiation.P1060 Tests.AdversarialInstantiation.P1062 Tests.AdversarialInstantiation.P1064

/-- the first end check of `scanLoop` that refuses a state: 0 none, 1 the flow level, 2 the directive flag, 3 the
dangling node, 4 the flow value's indent -/
def endCheck (s : ScannerState) : Nat :=
  if s.flowLevel > 0 then 1 else if s.directivesPresent then 2 else
  match scanLoop_checkDanglingNode s with
  | .error _ => 3
  | .ok _ => match scanLoop_checkFlowValueIndent s with
    | .error _ => 4
    | .ok _ => 0
/-- the states the token step answers `none` at, refused inputs included: (states, by `disjN` then by `endCheck`,
flow level 0 and no dangling node with the dropped reading not open) -/
def atEnd (l : List String) : Nat × List (List Nat) × Nat := l.foldl (fun (n, t, x) i =>
  let s := (P930.steps i).2
  match scanNextToken s with
  | .ok none =>
    (n + 1, t.modify (disjN s) (·.modify (endCheck s) (· + 1)),
      x + (s.flowLevel == 0 && (danglingNodePos? s).isNone && disjN s % 2 == 0).toNat)
  | _ => (n, t, x)) (0, List.replicate 4 [0, 0, 0, 0, 0], 0)
/-- the states a step leaves, of the inputs `f` keeps: (states, the saved key's reading alone, of those no dangling
node, the dropped reading not open, of those no dangling node) -/
def atMid (f : String → Bool) (l : List String) : Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  if !f i then acc else
  (P930.steps i).1.foldl (fun (n, a, b, c, d) (s, _) =>
    let g := (danglingNodePos? s).isNone
    (n + 1, a + (disjN s == 2).toNat, b + (disjN s == 2 && g).toNat, c + (disjN s % 2 == 0).toNat,
      d + (disjN s % 2 == 0 && g).toNat)) acc) (0, 0, 0, 0, 0)
/-- every prefix of an input -/
def cuts (i : String) : List String := (List.range (i.length + 1)).map fun k => String.ofList (i.toList.take k)

def rowEnd : Bool :=
  atEnd ins3 == (2894, [[0, 6, 0, 4, 0], [553, 491, 0, 5, 0], [0, 0, 0, 15, 0], [1560, 247, 0, 13, 0]], 0) &&
  atEnd piecesC4 == (9896, [[0, 26, 0, 14, 0], [1127, 2807, 0, 36, 2], [0, 0, 0, 51, 0], [4496, 1258, 0, 75, 4]], 0) &&
  atEnd insD == (1067, [[0, 0, 0, 0, 0], [304, 0, 197, 0, 0], [0, 0, 0, 0, 0], [566, 0, 0, 0, 0]], 0)
def rowMid : Bool :=
  atMid P1062.checked ins3 == (3661, 2, 0, 2, 0) && atMid P1062.checked piecesC4 == (10367, 2, 0, 2, 0) &&
  atMid P1062.checked insD == (1372, 0, 0, 0, 0) && atMid (fun _ => true) ins3 == (7742, 2, 0, 2, 0) &&
  atMid (fun _ => true) piecesC4 == (41684, 10, 0, 10, 0) && atMid (fun _ => true) insD == (5715, 0, 0, 0, 0)
def rowCut : Bool :=
  atEnd (["&a x: 1\n*a : 2", "&a \n&a : ", "!t \n!t : ", "&a x: &a y\nz: *a\n"].flatMap cuts) ==
    (46, [[0, 0, 0, 0, 0], [25, 0, 0, 0, 0], [0, 0, 0, 8, 0], [13, 0, 0, 0, 0]], 0)

/-- the rows A to C; collected behind the chain's last link in `PhaseEndRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1065 A at the states the token step answers `none` at, refused inputs included, the saved key's reading alone occurs at 15, 51 and 0 and the dangling-node check refuses each; neither reading at 10, 40 and 0, refused by the flow level or the dangling node; flow level 0 and no dangling node with the dropped reading not open: 0 of 2,894, 9,896 and 1,067" rowEnd
  check state "P1065 B at the states a step leaves the dropped reading is not open only where the saved key's alone is (2, 2, 0 in checked scans; 2, 10, 0 of 7,742, 41,684 and 5,715 with refused inputs), and `danglingNodePos?` names a node at each" rowMid
  check state "P1065 C the 46 prefixes of item 1062 row J's four inputs: the saved key's reading alone at 8 last states, each refused by the dangling-node check; the other 38 have the dropped reading and pass every check" rowCut

end Tests.AdversarialInstantiation.P1065
