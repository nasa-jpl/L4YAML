module

public import Tests.AdversarialInstantiation.PhaseAppendRows
public meta import Tests.AdversarialInstantiation.PhaseAppendRows

/-!
# Item 1064 — the last state of a scan and the closing of an open array, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1064
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation.P1037 Tests.AdversarialInstantiation.P1039 Tests.AdversarialInstantiation.P1059
open Tests.AdversarialInstantiation.P1060 Tests.AdversarialInstantiation.P1062

/-- item 1062's `disj` under the phase without the uniqueness test -/
def disjN (s : ScannerState) : Nat :=
  (framesOk s (phaseN (real s.tokens)) false).toNat +
    2 * (s.simpleKey.possible && framesOk s (phaseN (stateReading s)) (bms s)).toNat
/-- the last states of the scans `f` keeps: (scans, by `disjN`, flow frames not empty, final array not closed,
final array not the dropped array with a `blockEnd` per block frame and the stream's end) -/
def atLast (f : String → Bool) (l : List String) : Nat × List Nat × Nat × Nat × Nat :=
  l.foldl (fun (n, c, ff, nc, ne) i => match scan i with
    | .error _ => (n, c, ff, nc, ne)
    | .ok raw => if !f i then (n, c, ff, nc, ne) else
      let s := (P930.steps i).2
      let p := phaseN (real s.tokens)
      let fin := real s.tokens ++
        (List.replicate (blockFrames p).length { s.tokens.back! with val := YamlToken.blockEnd }).toArray
      (n + 1, c.modify (disjN s) (· + 1), ff + (!(flowFrames p).isEmpty).toNat, nc + (!closedN (real raw)).toNat,
        ne + ((fin.map (·.val)).push .streamEnd != (real raw).map (·.val)).toNat)) (0, [0, 0, 0, 0], 0, 0, 0)
def isDir (t : Option YamlToken) : Bool := match t with
  | some (.tagDirective ..) => true
  | some (.versionDirective ..) => true
  | _ => false
/-- arrays open with no flow frame: (arrays, not closed by a `blockEnd` per block frame and the stream's end, of
those ending in a directive, the others) -/
def atArr (ws : List (List YamlToken)) : Nat × Nat × Nat × List (List Nat) := ws.foldl (fun (n, b, d, w) x =>
  let ts := (x.map pt).toArray
  if x.contains .streamEnd then (n, b, d, w) else
  match phaseN ts with
  | .opn sp => if !(flowFrames (.opn sp)).isEmpty then (n, b, d, w) else
    let fin := (ts ++ (List.replicate (blockFrames (.opn sp)).length (pt .blockEnd)).toArray).push (pt .streamEnd)
    if closedN fin then (n + 1, b, d, w) else
    (n + 1, b + 1, d + (isDir x.getLast?).toNat, if isDir x.getLast? then w else w ++ [x.map (·.ctorIdx)])
  | _ => (n, b, d, w)) (0, 0, 0, [])
/-- `atArr` on the arrays the restated closing speaks of, non-empty and not ending in a directive: (arrays, not
closed) -/
def atArrNE (ws : List (List YamlToken)) : Nat × Nat :=
  let (n, b, _, _) := atArr (ws.filter fun x => !x.isEmpty && !isDir x.getLast?)
  (n, b)
def alphaF : List YamlToken := alphaR ++ [tA, .versionDirective 1 2, .documentEnd, .alias "a", .blockSequenceStart,
  .blockEntry, .flowMappingEnd, .tag "!" "t"]
def wordsF : Nat → List (List YamlToken)
  | 0 => [[]]
  | n + 1 => (wordsF n).flatMap fun w => alphaF.map (· :: w)
/-- states of every input, refused ones included: (states, last token a directive, of those the scanner's flag
off, flag on with the last token no directive) -/
def tieD (l : List String) : Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  (states i).foldl (fun (n, a, b, c) s =>
    let d := isDir ((real s.tokens).back?.map (·.val))
    (n + 1, a + d.toNat, b + (d && !s.directivesPresent).toNat, c + (!d && s.directivesPresent).toNat)) acc)
  (0, 0, 0, 0)

def rowLast : Bool :=
  atLast checked ins3 == (2113, [0, 553, 0, 1560], 0, 0, 0) &&
  atLast checked piecesC4 == (5623, [0, 1127, 0, 4496], 0, 0, 0) &&
  atLast checked insD == (574, [0, 228, 0, 346], 0, 0, 0) &&
  atLast (fun _ => true) insD == (870, [0, 304, 0, 566], 0, 0, 0)
def rowArr : Bool :=
  atArr ((List.range 6).flatMap wordsU) == (1495, 1081, 1080, [[]]) &&
  atArr (((List.range 5).flatMap wordsF).map fun w => YamlToken.streamStart :: w) == (3335, 896, 896, [])
def rowArrNE : Bool :=
  atArrNE ((List.range 6).flatMap wordsU) == (414, 0) &&
  atArrNE (((List.range 5).flatMap wordsF).map fun w => YamlToken.streamStart :: w) == (2439, 0)
def rowDir : Bool :=
  tieD ins3 == (14443, 0, 0, 0) && tieD piecesC4 == (72641, 0, 0, 0) && tieD insD == (8516, 2269, 0, 0)

/-- the rows A to D; collected behind the chain's last link in `PhaseFinalRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1064 A at the last state of every checked scan the dropped reading is open with the state's frames, the flow frames are empty, and the scan's array is that reading with a `blockEnd` per block frame and the stream's end, closed: 0 exceptions at 2,113, 5,623 and 574 scans, and at all 870 scans of the directive sweep" rowLast
  check state "P1064 B an array open with no flow frame closes with a `blockEnd` per block frame and the stream's end unless it ends in a directive: 1,081 of 1,495 over nine kinds do not (1,080 end in a directive, the other is the empty array), 896 of 3,335 over nineteen behind the stream's start (all end in a directive)" rowArr
  check state "P1064 C the last token of a state is a directive only with the scanner's directive flag set: 0 of 2,269 such states of the directive sweep have it off (none on the other two lists, 14,443 and 72,641 states, refused inputs included)" rowDir
  check state "P1064 D restated for a non-empty array that does not end in a directive, the closing of row B has no exception: 0 of 414 over nine kinds, 0 of 2,439 over nineteen behind the stream's start" rowArrNE

end Tests.AdversarialInstantiation.P1064
