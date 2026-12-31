module

public import Tests.AdversarialInstantiation.PhaseEndRows
public meta import Tests.AdversarialInstantiation.PhaseEndRows

/-!
# Item 1066 — the dangling node at the preprocessed states, and the stack of saved keys, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1066
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1037 Tests.AdversarialInstantiation.P1039
open Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1060 Tests.AdversarialInstantiation.P1062
open Tests.AdversarialInstantiation.P1064 Tests.AdversarialInstantiation.P1065

/-- a state's class: `disjN` (0 neither, 1 dropped, 2 saved key's, 3 both), plus 4 when a dangling node is named -/
def cls (s : ScannerState) : Nat := disjN s + 4 * (danglingNodePos? s).isSome.toNat
/-- item 1065's carried statement fails: the dropped reading is not open, nor the saved key's with a node named -/
def bad (s : ScannerState) : Bool := cls s == 0 || cls s == 2 || cls s == 4
/-- of the inputs `f` keeps: [states a step joins (both ends), failing, of those not the input's last state,
preprocessed states, failing, preprocessed last states, failing] -/
def atAll (f : String → Bool) (l : List String) : List Nat := l.foldl (fun acc i =>
  if !f i then acc else
  let (st, z) := P930.steps i
  let acc := st.foldl (fun a (s, s') =>
    let a := a.modify 0 (· + 2) |>.modify 1 (· + (bad s).toNat + (bad s').toNat) |>.modify 2 (· + (bad s).toNat)
    match scanNextToken_preprocess s with
    | .ok (some (p, _)) => a.modify 3 (· + 1) |>.modify 4 (· + (bad p).toNat)
    | _ => a) acc
  match scanNextToken_preprocess z with
  | .ok (some (p, _)) => acc.modify 5 (· + 1) |>.modify 6 (· + (bad p).toNat)
  | _ => acc) [0, 0, 0, 0, 0, 0, 0]
/-- per arm and half, the steps of the inputs `f` keeps by `cls` before and after, those `keep` selects -/
def tableD (f : String → Bool) (keep : Nat → Nat → Bool) (l : List String) :
    List (String × List ((Nat × Nat) × Nat)) := Id.run do
  let mut m : Std.HashMap String (Std.HashMap (Nat × Nat) Nat) := {}
  for i in l do
    if f i then
      for (s, s') in (P930.steps i).1 do
        match scanNextToken_preprocess s with
        | .ok (some (p, _)) =>
          for (k, x, y) in [("pre " ++ arm s', cls s, cls p), ("arm " ++ arm s', cls p, cls s')] do
            if keep x y then
              let h := m.getD k {}
              m := m.insert k (h.insert (x, y) (h.getD (x, y) 0 + 1))
        | _ => pure ()
  return (m.toList.map fun (k, h) => (k, h.toList.mergeSort
    (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)))).mergeSort (fun a b => a.1 ≤ b.1)
/-- a step with the saved key's reading alone on a side, or one that moves the dangling node -/
def moved (x y : Nat) : Bool := x % 4 == 2 || y % 4 == 2 || x / 4 != y / 4
/-- whether the input scans, and the arm and class behind each step -/
def trace (i : String) : Bool × List (String × Nat) :=
  ((scan i).isOk, (P930.steps i).1.map fun (_, s') => (arm s', cls s'))

/-- the array with each listed pair read as its tokens, the other placeholders dropped -/
def readSet (ts : Array PT) (ks : List (Nat × List YamlToken)) : Array PT := Id.run do
  let mut out : Array PT := #[]
  for h : j in [0:ts.size] do
    match ks.find? (·.1 == j) with
    | some (_, xs) => out := out ++ xs.toArray.map fun x => { ts[j] with val := x }
    | none => if ts[j].val != .placeholder then out := out.push ts[j]
  return out
/-- the saved keys a reading may use: the possible entries of `simpleKeyStack`, outermost first, then the state's;
(index, tokens, whether a block mapping opens) -/
def keysOf (s : ScannerState) : List (Nat × List YamlToken × Bool) :=
  ((s.simpleKeyStack.toList ++ [s.simpleKey]).zipIdx.filter (·.1.possible)).map fun (k, lvl) =>
    let b := lvl == 0 && (k.pos.col : Int) > s.currentIndent
    (k.tokenIndex, (if b then [.blockMappingStart, .key] else [.key]), b)
def subsets {α} : List α → List (List α)
  | [] => [[]]
  | a :: l => (subsets l).flatMap fun r => [r, a :: r]
/-- the sets of saved keys whose reading is open with the state's frames -/
def openSets (s : ScannerState) : List (List Nat) := (subsets (keysOf s)).filterMap fun ks =>
  if framesOk s (phaseN (readSet s.tokens (ks.map fun (k, xs, _) => (k, xs)))) (ks.any (·.2.2))
  then some (ks.map (·.1)) else none
/-- of the inputs `f` keeps: [states and preprocessed states, no set open, of those not the input's last state,
stack size not the flow level, flow level 0 and the dropped reading not open and no node named, `bad`] -/
def atSets (f : String → Bool) (l : List String) : List Nat := l.foldl (fun acc i =>
  if !f i then acc else
  let (st, z) := P930.steps i
  let one (last : Bool) (a : List Nat) (s : ScannerState) : List Nat :=
    let o := openSets s
    a.modify 0 (· + 1) |>.modify 1 (· + o.isEmpty.toNat) |>.modify 2 (· + (o.isEmpty && !last).toNat)
      |>.modify 3 (· + (s.simpleKeyStack.size != s.flowLevel).toNat)
      |>.modify 4 (· + (s.flowLevel == 0 && !o.contains [] && (danglingNodePos? s).isNone).toNat)
      |>.modify 5 (· + (bad s).toNat)
  let pre (last : Bool) (a : List Nat) (s : ScannerState) : List Nat := match scanNextToken_preprocess s with
    | .ok (some (p, _)) => one last a p
    | _ => a
  let acc := st.foldl (fun a (s, _) => pre false (one false a s) s) acc
  pre true (one true acc z) z) [0, 0, 0, 0, 0, 0]
/-- flow collections in a key's place behind a property run on an earlier line -/
def keyFlows : List String :=
  let ps := [" [", "]", " {", "}", "a", ", ", ": ", "&b ", "\"x\""]
  let bodies := ps.map (fun a => [a]) ++ ps.flatMap (fun a => ps.map fun b => [a, b]) ++
    ps.flatMap fun a => ps.flatMap fun b => ps.map fun c => [a, b, c]
  ["&a \n&a", "!t \n!t", ": \n&a", "- &a \n  &a"].flatMap fun p => bodies.flatMap fun b =>
    ["", ": b", ": b\n"].map fun z => p ++ String.join b ++ z

def all (_ : String) : Bool := true
def scans (i : String) : Bool := (scan i).isOk

/-- Row A: item 1065's carried statement on the three sweeps; it fails only at last states of refused inputs. -/
def rowA : Bool :=
  atAll checked ins3 == [7322, 0, 0, 3661, 0, 0, 0] && atAll checked piecesC4 == [20734, 0, 0, 10367, 0, 0, 0] &&
  atAll checked insD == [2744, 0, 0, 1372, 0, 0, 0] &&
  atAll all ins3 == [15484, 10, 0, 7742, 0, 3807, 0] && atAll all piecesC4 == [83368, 40, 0, 41684, 0, 21028, 0] &&
  atAll all insD == [11430, 0, 0, 5715, 0, 1734, 0]
/-- Row B: on the checked scans of the sweeps, the steps with the saved key's reading alone on a side or moving
the dangling node, by arm and half. -/
def rowB : Bool := tableD checked moved sweeps ==
  [("arm !", [((3, 6), 1), ((3, 7), 2)]), ("arm &", [((3, 6), 1), ((3, 7), 2)]), ("arm *", [((3, 6), 1)]),
   ("arm :", [((6, 1), 4), ((7, 1), 7)]), ("arm scalar", [((3, 6), 1), ((3, 7), 3)]), ("pre :", [((6, 6), 4)])]
/-- Row C: the carried statement is false in scans that succeed: a flow collection in a key's place behind the
saved key's reading alone has neither reading open until it closes. -/
def rowC : Bool :=
  trace "&a \n&a [a]: b" == (true, [("&", 3), ("&", 6), ("[", 0), ("scalar", 0), ("]", 6), (":", 1), ("scalar", 1)]) &&
  trace "!t \n!t {a: b}: c" == (true, [("!", 3), ("!", 6), ("{", 0), ("scalar", 0), (":", 0), ("scalar", 0),
    ("}", 6), (":", 1), ("scalar", 1)]) &&
  trace "&a \n&a \"x\": b" == (true, [("&", 3), ("&", 6), ("scalar", 6), (":", 1), ("scalar", 1)]) &&
  keyFlows.length == 9828 && (keyFlows.filter scans).length == 540 &&
  atAll scans keyFlows == [5736, 424, 212, 2868, 212, 0, 0] &&
  tableD scans moved keyFlows ==
    [("arm !", [((3, 6), 126)]), ("arm &", [((3, 6), 276), ((3, 7), 138), ((6, 6), 18)]),
     ("arm :", [((6, 1), 500), ((7, 1), 40)]), ("arm [", [((6, 0), 55), ((7, 0), 19)]), ("arm ]", [((0, 6), 74)]),
     ("arm scalar", [((6, 6), 180), ((7, 6), 60)]), ("arm {", [((6, 0), 55), ((7, 0), 19)]),
     ("arm }", [((0, 6), 74)]), ("pre &", [((6, 6), 18)]), ("pre :", [((6, 6), 500)]), ("pre [", [((6, 6), 55)]),
     ("pre scalar", [((6, 6), 180)]), ("pre {", [((6, 6), 55)])]
/-- Row D: some set of the saved keys, the stack's included, reads open with the state's frames. -/
def rowD : Bool :=
  atSets checked ins3 == [9435, 0, 0, 0, 0, 0] && atSets checked piecesC4 == [26357, 0, 0, 0, 0, 0] &&
  atSets checked insD == [3318, 0, 0, 0, 0, 0] &&
  atSets all ins3 == [25992, 6, 0, 0, 0, 10] && atSets all insD == [15965, 0, 0, 0, 0, 0] &&
  atSets scans keyFlows == [6276, 0, 0, 0, 0, 424] && atSets all keyFlows == [80797, 0, 0, 0, 0, 13992]

/-- the rows; collected behind the chain's last link in `PhaseDanglingRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1066 row A: the dropped reading is open, or the saved key's is and a dangling node is named, at every state and preprocessed state of the sweeps' checked scans; on refused inputs it fails only at last states (10, 40, 0)" rowA
  check state "P1066 row B: in the sweeps' checked scans the saved key's reading is left alone only by `!`, `&`, `*` and a scalar (once each, a node named behind) and left only by `:` (4)" rowB
  check state "P1066 row C: that statement is false in scans that succeed: behind the saved key's reading alone a `[` or `{` in the key's place leaves neither reading open until it closes (424 of 5,736 states over 540 scans), and a scalar keeps it" rowC
  check state "P1066 row D: some set of the saved keys, `simpleKeyStack` included, reads open with the state's frames at every state and preprocessed state (0 of 9,435, 26,357, 3,318 and 6,276; refused inputs: 6 of 25,992, all last, 0 of 15,965 and 80,797)" rowD

end Tests.AdversarialInstantiation.P1066
