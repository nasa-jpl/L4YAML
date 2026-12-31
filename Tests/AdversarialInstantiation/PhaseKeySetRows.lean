module

public import Tests.AdversarialInstantiation.PhaseDanglingRows
public meta import Tests.AdversarialInstantiation.PhaseDanglingRows

/-!
# Item 1067 — the saved keys a reading uses, as a function of the scanner state, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1067
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1060
open Tests.AdversarialInstantiation.P1062 Tests.AdversarialInstantiation.P1064 Tests.AdversarialInstantiation.P1065
open Tests.AdversarialInstantiation.P1066

/-- index of the outermost unmatched flow opening -/
def outerOpen (ts : Array PT) : Option Nat :=
  ((List.range ts.size).foldl (fun (st : List Nat) j => match (ts[j]?.map (·.val) : Option YamlToken) with
    | some .flowSequenceStart | some .flowMappingStart => j :: st
    | some .flowSequenceEnd | some .flowMappingEnd => st.drop 1
    | _ => st) []).getLast?
/-- the state at flow level 0: itself, or cut at the outermost unmatched flow opening, `sub` put in its place -/
def cut (sub : Option YamlToken) (s : ScannerState) : ScannerState :=
  if s.flowLevel == 0 then s else match outerOpen s.tokens with
  | some j => { s with flowLevel := 0, tokens := match sub with
      | some x => (s.tokens.extract 0 j).push { s.tokens[j]! with val := x }
      | none => s.tokens.extract 0 j }
  | none => { s with flowLevel := 0 }
/-- a node is named at flow level 0, the open flow collection read as one node -/
def named (s : ScannerState) : Bool := (danglingNodePos? (cut (some (.alias "x")) s)).isSome
/-- the saved key of flow level 0 (the stack's outermost entry, or `simpleKey`), when possible -/
def key0 (s : ScannerState) : Option SimpleKeyState :=
  ((s.simpleKeyStack.toList ++ [s.simpleKey]).head?).filter (·.possible)
/-- the keys taken: the saved key of flow level 0, when a node is named there and no sequence is open at its
column.  `v = 1` is the first function read (the cut without the node, sequences not excluded). -/
def pick (v : Nat) (s : ScannerState) : List (Nat × List YamlToken × Bool) := match key0 s with
  | none => []
  | some k =>
    let nm := if v == 1 then (danglingNodePos? (cut none s)).isSome else named s
    if !nm || (v != 1 && s.indents.any fun e => e.isSequence && e.column == (k.pos.col : Int)) then [] else
    let b := (k.pos.col : Int) > s.currentIndent
    [(k.tokenIndex, (if b then [.blockMappingStart, .key] else [.key]), b)]
def pickOpen (v : Nat) (s : ScannerState) : Bool :=
  let ks := pick v s
  framesOk s (phaseN (readSet s.tokens (ks.map fun (k, xs, _) => (k, xs)))) (ks.any (·.2.2))
/-- a node is named at flow level 0 and no key is taken -/
def doomed (s : ScannerState) : Bool := named s && (pick 2 s).isEmpty
/-- 0 no key taken, 1 `simpleKey` taken, 2 the stack's entry taken, 3 doomed -/
def cls (s : ScannerState) : Nat :=
  if doomed s then 3 else if (pick 2 s).isEmpty then 0 else if s.flowLevel == 0 then 1 else 2
def inter (l : List (List Nat)) : List Nat := match l with
  | [] => []
  | a :: r => a.filter fun x => r.all (·.contains x)
/-- every state of an input, a preprocessed state behind the state it comes from; whether it is the last -/
def states (i : String) : List (ScannerState × Bool) :=
  let (st, z) := P930.steps i
  let pre (s : ScannerState) (b : Bool) := match scanNextToken_preprocess s with
    | .ok (some (p, _)) => [(s, b), (p, b)]
    | _ => [(s, b)]
  st.flatMap (fun (s, _) => pre s false) ++ pre z true
/-- of the inputs `f` keeps: [states, with 0, 1, 2, more open sets, some set open and their intersection not,
more than one open by `cls` 0, 1, 2, the set taken not the least open] -/
def atCount (f : String → Bool) (l : List String) : List Nat := l.foldl (fun acc i =>
  if !f i then acc else (states i).foldl (fun a (s, _) =>
    let o := openSets s
    let a := a.modify 0 (· + 1) |>.modify (min o.length 3 + 1) (· + 1)
      |>.modify 5 (· + (!o.isEmpty && !o.contains (inter o)).toNat)
      |>.modify 9 (· + (!o.isEmpty && (pick 2 s).map (·.1) != inter o).toNat)
    if o.length > 1 && cls s < 3 then a.modify (6 + cls s) (· + 1) else a) acc) (List.replicate 10 0)
/-- of the inputs `f` keeps: [states, doomed, not doomed and the reading taken not open, doomed and it open,
doomed and not the last, the first function's reading not open, of those not the last] -/
def atInv (f : String → Bool) (l : List String) : List Nat := l.foldl (fun acc i =>
  if !f i then acc else (states i).foldl (fun a (s, last) =>
    let d := doomed s
    a.modify 0 (· + 1) |>.modify 1 (· + d.toNat) |>.modify 2 (· + (!d && !pickOpen 2 s).toNat)
      |>.modify 3 (· + (d && pickOpen 2 s).toNat) |>.modify 4 (· + (d && !last).toNat)
      |>.modify 5 (· + (!pickOpen 1 s).toNat) |>.modify 6 (· + (!pickOpen 1 s && !last).toNat)) acc)
  (List.replicate 7 0)
/-- the last states: [inputs, doomed, of those refused, flow level 0 with no node named, of those with the
dropped reading open] -/
def atLast (l : List String) : List Nat := l.foldl (fun a i =>
  let z := (P930.steps i).2
  let e := z.flowLevel == 0 && (danglingNodePos? z).isNone
  a.modify 0 (· + 1) |>.modify 1 (· + (doomed z).toNat) |>.modify 2 (· + (doomed z && !scans i).toNat)
    |>.modify 3 (· + e.toNat) |>.modify 4 (· + (e && framesOk z (phaseN (real z.tokens)) false).toNat))
  (List.replicate 5 0)
/-- per arm and half, the steps of the inputs `f` keeps by `cls` before and after, those `keep` selects -/
def table (f : String → Bool) (keep : Nat → Nat → Bool) (l : List String) :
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
/-- whether the input scans, and behind each step the arm, `cls`, and whether the first function's reading is open -/
def trace (i : String) : Bool × List (String × Nat × Bool) :=
  (scans i, (P930.steps i).1.map fun (_, s') => (arm s', cls s', pickOpen 1 s'))
/-- flow collections, scalars and properties in a key's place behind eight block prefixes -/
def wide : List String :=
  let ps := [" [", "]", " {", "}", "a", ", ", ": ", "&b ", "\"x\""]
  let bodies := ps.map (fun a => [a]) ++ ps.flatMap (fun a => ps.map fun b => [a, b]) ++
    ps.flatMap fun a => ps.flatMap fun b => ps.map fun c => [a, b, c]
  [": ---\n", "? ---\n", "- x\n", "x: y\n", "- \n", "", "x:\n  ", "- &a\n  "].flatMap fun p =>
    bodies.flatMap fun b => ["", ": b", ": b\n"].map fun z => p ++ String.join b ++ z
/-- entries, nested keys and line breaks inside a flow collection in a key's place -/
def hand : List String := [": ---\n[a]: b", "&a \n&a [a, b]: c", "&a \n&a {a: b, c: d}: e", "&a \n&a [[a]: b, c]: d",
  "!t \n!t [a,\n b]: c", ": ---\n{a: b, c}: d\n", "x: y\n&a [a, &b b]: c\n", "&a \n&a [a, b]", "- x\n&b [a, b]: c"]
/-- the fourth standing sweep: item 1066's key flows, `wide` and `hand` -/
def insK : List String := keyFlows ++ wide ++ hand

abbrev ck : String → Bool := P1062.checked

/-- Row A: how many sets of saved keys are open, on checked scans. -/
def rowA : Bool :=
  atCount ck ins3 == [9435, 0, 3533, 5597, 305, 0, 5900, 2, 0, 2] &&
  atCount ck piecesC4 == [26357, 0, 9260, 16332, 765, 0, 17085, 12, 0, 12] &&
  atCount ck insD == [3318, 0, 1760, 1558, 0, 0, 1558, 0, 0, 0] &&
  atCount ck insK == [26675, 0, 14457, 11915, 303, 0, 11643, 276, 299, 276]
/-- Row B: doomed, or the reading the function takes is open with the state's frames. -/
def rowB : Bool :=
  atInv ck ins3 == [9435, 0, 0, 0, 0, 0, 0] && atInv ck piecesC4 == [26357, 0, 0, 0, 0, 0, 0] &&
  atInv ck insD == [3318, 0, 0, 0, 0, 0, 0] && atInv ck insK == [26675, 0, 0, 0, 0, 16, 16] &&
  atInv all ins3 == [25992, 14, 0, 8, 0, 15, 0] && atInv all piecesC4 == [135353, 182, 0, 160, 48, 118, 16] &&
  atInv all insD == [15965, 0, 0, 0, 0, 0, 0] && atInv all insK == [220853, 2798, 0, 1393, 706, 2814, 722] &&
  atLast ins3 == [6701, 14, 14, 5518, 5518] && atLast piecesC4 == [30957, 113, 113, 22244, 22244] &&
  atLast insD == [2801, 0, 0, 2801, 2801] && atLast insK == [29493, 1159, 1159, 15902, 15902] &&
  trace ": ---\n[a]: b" == (true, [(":", 0, true), ("scalar", 0, true), ("[", 2, false), ("scalar", 2, false),
    ("]", 1, true), (":", 0, true), ("scalar", 0, true)]) &&
  ["- ---\n&a ", "- ---\nx", "- ---\n[", "- ...\n&a ", "- ...\nx", "- ...\n["].all (fun i =>
    let z := (P930.steps i).2
    (openSets z).isEmpty && doomed z && !scans i) &&
  trace "- \n[]" == (false, [("-", 0, true), ("[", 3, true), ("]", 0, true)]) &&
  trace "- x\n&b [a, b]: c" == (false, [("-", 0, true), ("scalar", 0, true), ("&", 3, false), ("[", 3, false),
    ("scalar", 3, false), (",", 3, false), ("scalar", 3, false), ("]", 3, false)])
/-- Row C: the function's transitions by arm. -/
def rowC : Bool :=
  table ck (fun x y => x != y) (sweeps ++ insK) ==
    [("arm !", [((0, 1), 129)]), ("arm &", [((0, 1), 549)]), ("arm *", [((0, 1), 1)]), ("arm :", [((1, 0), 1177)]),
     ("arm [", [((0, 2), 1), ((1, 2), 85)]), ("arm ]", [((2, 1), 86)]), ("arm scalar", [((0, 1), 496)]),
     ("arm {", [((0, 2), 1), ((1, 2), 83)]), ("arm }", [((2, 1), 84)])] &&
  table all (fun x y => x != y && (x == 3 || y == 3)) (sweeps ++ insK) ==
    [("arm !", [((0, 3), 24)]), ("arm &", [((0, 3), 574)]), ("arm [", [((0, 3), 27)]), ("arm ]", [((3, 0), 1)]),
     ("arm scalar", [((0, 3), 639)]), ("arm {", [((0, 3), 24)]), ("arm }", [((3, 0), 1)])] &&
  table ck (fun x y => x == y && x != 0) (sweeps ++ insK) ==
    [("arm &", [((1, 1), 18), ((2, 2), 17)]), ("arm ,", [((2, 2), 5)]), ("arm :", [((2, 2), 20)]),
     ("arm [", [((2, 2), 1)]), ("arm ]", [((2, 2), 1)]), ("arm scalar", [((1, 1), 328), ((2, 2), 47)]),
     ("pre &", [((1, 1), 18), ((2, 2), 17)]), ("pre ,", [((2, 2), 5)]), ("pre :", [((1, 1), 1177), ((2, 2), 20)]),
     ("pre [", [((1, 1), 85), ((2, 2), 1)]), ("pre ]", [((2, 2), 87)]), ("pre scalar", [((1, 1), 328), ((2, 2), 47)]),
     ("pre {", [((1, 1), 83)]), ("pre }", [((2, 2), 84)])]
/-- Row D: the fourth sweep, and the rows of items 1062 (F), 1065 (B) and 1066 (A) on it. -/
def rowD : Bool :=
  insK.length == 29493 && (insK.filter scans).length == 2817 && (insK.filter ck).length == 2817 &&
  atPre insK == (11929, [261, 2089, 1542, 8037]) &&
  atMid ck insK == (11929, 1542, 0, 1803, 261) && atMid all insK == (83974, 4908, 0, 10066, 5061) &&
  P1066.atAll ck insK == [23858, 522, 261, 11929, 261, 0, 0] &&
  P1066.atAll all insK == [167948, 14136, 5158, 83974, 5158, 23412, 2295]

/-- the rows; collected behind the chain's last link in `PhaseKeySetRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1067 row A: on checked scans some set of saved keys is open at every state, more than one at 5,902, 17,097, 1,558 and 12,218 of 9,435, 26,357, 3,318 and 26,675; the open sets always have a least one, and the set the function takes is not it at 2, 12, 0 and 276" rowA
  check state "P1067 row B: a state is doomed (a node named at flow level 0, no key taken) or the reading the function takes is open with the state's frames: 0 exceptions at 398,163 states and preprocessed states, refused inputs included; no checked scan holds a doomed state; every doomed last state is refused; the first function read is refuted by `: ---\\n[a]: b`" rowB
  check state "P1067 row C: by arm the class moves only so in checked scans: `!` `&` `*` scalar take the key, `:` at flow level 0 uses it, `[` `{` move it to the stack, `]` `}` move it back; `,` and `:` in flow and every preprocessing keep it" rowC
  check state "P1067 row D: the fourth sweep (29,493 inputs, 2,817 checked scans): item 1062's two-reading disjunction fails at 261 of 11,929 preprocessed states and item 1066's carried statement at 522 of 23,858 step ends" rowD

end Tests.AdversarialInstantiation.P1067
