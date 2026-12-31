module

public import Tests.AdversarialInstantiation.PhaseStepRows
public meta import Tests.AdversarialInstantiation.PhaseStepRows

/-!
# Item 1062 — the append on the array and `Open` with the frames, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.

`checkI` is item 1059's `checkP` with each symbol of an open spine carrying the position it is read from; row A
checks that forgetting the positions gives `checkP`'s phase.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1062
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation.P1037 Tests.AdversarialInstantiation.P1039 Tests.AdversarialInstantiation.P1059
open Tests.AdversarialInstantiation.P1060

inductive ResI where
  | done (j : Nat)
  | opn (spine : List (Sym × Nat))
  | fail
  deriving Inhabited

/-- read the token at `p`, or leave the reading open -/
def rdI (ts : Array PT) (p : Nat) (k : Option YamlToken → ResI) : ResI := if p < ts.size then k (tok ts p) else .opn []
def bndI (r : ResI) (k : Nat → ResI) : ResI := match r with | .done j => k j | r => r
def iteI (b : Bool) (r : ResI) : ResI := if b then r else .fail

def checkI (ts : Array PT) : Nat → Sym → Nat → ResI
  | 0, _, _ => .fail
  | f + 1, s, i =>
    let r : ResI := match s with
    | .stream st => rdI ts i fun t => match t with
      | some .streamEnd => .done i
      | some .documentEnd => checkI ts f (.stream .afterDocumentEnd) (i + 1)
      | some t => iteI (st.validNextToken t) <| bndI (checkI ts f .document i) fun m =>
          iteI (i < m) <| rdI ts m fun tm =>
            if isDocEnd tm then checkI ts f (.stream .afterDocumentEnd) (m + 1) else checkI ts f (.stream .afterDocument) m
      | none => .fail
    | .document => bndI (checkI ts f .directives i) fun d =>
        iteI (decide (DirectiveHandlesUnique ts i d)) <| rdI ts d fun td =>
          if isDocStart td then rdI ts (d + 1) fun _ => iteI (docStartLineOk ts d) (checkI ts f .node (d + 1))
          else iteI (d == i) (checkI ts f .node d)
    | .directives => rdI ts i fun t => if isDirective t then checkI ts f .directives (i + 1) else .done i
    | .node => rdI ts i fun t => match t with
      | some (.alias _) => .done (i + 1)
      | _ => bndI (checkI ts f .props i) fun m => rdI ts m fun _ =>
          iteI (propsLineOk ts i m) (checkI ts f (.content (isSeqEntryAt ts i)) m)
    | .props => rdI ts i fun t =>
        if isAnchor t then rdI ts (i + 1) fun u => if isTag u then .done (i + 2) else iteI (!isProp u) (.done (i + 1))
        else if isTag t then rdI ts (i + 1) fun u => if isAnchor u then .done (i + 2) else iteI (!isProp u) (.done (i + 1))
        else .done i
    | .content se => rdI ts i fun t => match t with
      | some (.scalar ..) => .done (i + 1)
      | some .blockSequenceStart => checkI ts f .blockSeq i
      | some .blockMappingStart => checkI ts f .blockMap i
      | some .blockEntry => if se then .done i else checkI ts f .seqEntries i
      | some .flowSequenceStart => checkI ts f .flowSeq i
      | some .flowMappingStart => checkI ts f .flowMap i
      | t => iteI (emptyFollower t) (.done i)
    | .blockSeq => rdI ts i fun t => match t with
      | some .blockSequenceStart => bndI (checkI ts f .seqEntries (i + 1)) fun k => rdI ts k fun tk =>
          match tk with | some .blockEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .seqEntries => rdI ts i fun t =>
        if isBlockEntry t then bndI (checkI ts f .node (i + 1)) fun m => checkI ts f .seqEntries m else .done i
    | .blockMap => rdI ts i fun t => match t with
      | some .blockMappingStart => bndI (checkI ts f .mapEntries (i + 1)) fun k => rdI ts k fun tk =>
          match tk with | some .blockEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .mapEntries => rdI ts i fun t =>
        if isKey t then bndI (checkI ts f .keyEntry i) fun m => checkI ts f .mapEntries m
        else if isValue t then bndI (checkI ts f .node (i + 1)) fun m => checkI ts f .mapEntries m
        else .done i
    | .keyEntry => rdI ts i fun t => match t with
      | some .key => bndI (checkI ts f .node (i + 1)) fun m =>
          checkI ts f (.entryValue (keyHasContentAt ts (i + 1)) (lineAt ts i) (colAt ts i)) m
      | _ => .fail
    | .entryValue khc kl kc => rdI ts i fun t =>
        if isValue t then rdI ts (i + 1) fun u => rdI ts (if isProp u then i + 2 else i + 1) fun _ =>
          iteI (valuePropsOk ts i kc && keyLineOk ts (i + 1) khc kl) (checkI ts f .node (i + 1))
        else if isKey t then rdI ts (i + 1) fun u => if isValue u then checkI ts f .node (i + 2) else .done i
        else .done i
    | .flowSeq => rdI ts i fun t => match t with
      | some .flowSequenceStart => bndI (checkI ts f (.flowSeqItems true) (i + 1)) fun k => rdI ts k fun tk =>
          match tk with | some .flowSequenceEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .flowSeqItems first => rdI ts i fun t =>
        if isFlowSeqEnd t then .done i
        else match flowSep ts first i with
          | none => .fail
          | some q => rdI ts q fun tq =>
            if isKey tq then bndI (checkI ts f .singlePair q) fun m => checkI ts f (.flowSeqItems false) m
            else if isFlowSeqEnd tq then iteI (!first) (.done q)
            else bndI (checkI ts f .node q) fun m => checkI ts f (.flowSeqItems false) m
    | .singlePair => rdI ts i fun t => match t with
      | some .key => bndI (checkI ts f .node (i + 1)) fun r => rdI ts r fun tr =>
          if isValue tr then checkI ts f .node (r + 1) else .done r
      | _ => .fail
    | .flowMap => rdI ts i fun t => match t with
      | some .flowMappingStart => bndI (checkI ts f (.flowMapEntries true) (i + 1)) fun k => rdI ts k fun tk =>
          match tk with | some .flowMappingEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .flowMapEntries first => rdI ts i fun t =>
        if isFlowMapEnd t then .done i
        else match flowSep ts first i with
          | none => .fail
          | some q => rdI ts q fun tq =>
            if isFlowMapEnd tq then iteI (!first) (.done q)
            else bndI (checkI ts f .node (if isKey tq then q + 1 else q)) fun r =>
              bndI (checkI ts f .flowMapValue r) fun m => checkI ts f (.flowMapEntries false) m
    | .flowMapValue => rdI ts i fun t =>
        if isKey t then rdI ts (i + 1) fun u => if isValue u then checkI ts f .node (i + 2) else .done (i + 1)
        else if isValue t then checkI ts f .node (i + 1) else .done i
    match r with
    | .opn sp => .opn ((s, i) :: sp)
    | r => r

/-- the indexed phase of an array -/
def phaseI (ts : Array PT) : ResI :=
  if ts.size == 0 then .opn [] else
  match tok ts 0 with
  | some .streamStart => checkI ts (8 * ts.size + 8) (.stream .initial) 1
  | _ => .fail


def forget : ResI → Res
  | .done j => .done j
  | .opn sp => .opn (sp.map (·.1))
  | .fail => .fail
def keyOf (r : Res) : String := match r with
  | .done j => "d" ++ toString j
  | r => resKey r
/-- prefixes of scans: (prefixes, forgetting the positions not `phase`) -/
def agree (l : List String) : Nat × Nat := l.foldl (fun acc i => match scanFiltered i with
  | .ok ts => (List.range (ts.size + 1)).foldl (fun (n, bad) k =>
      let a := ts.extract 0 k
      (n + 1, bad + (keyOf (forget (phaseI a)) != keyOf (phase a)).toNat)) acc
  | .error _ => acc) (0, 0)

/-- the appends at an open prefix of a scan, keyed by each frame's symbol with its first `t` tokens and by the
appended token: (appends, keys, appends whose result differs from the first with their key) -/
def frameAppend (t : Nat) (l : List String) : Nat × Nat × Nat := Id.run do
  let mut m : Std.HashMap String String := {}
  let mut n := 0
  let mut bad := 0
  for i in l do
    match scanFiltered i with
    | .ok ts =>
      for k in [1:ts.size] do
        match phaseI (ts.extract 0 k) with
        | .opn sp =>
          let kk := toString (repr (sp.map fun (s, j) => (s, ts.extract j (min (j + t) k)))) ++ "|" ++ toString (repr ts[k]!)
          let r := resKey (forget (phaseI (ts.extract 0 (k + 1))))
          n := n + 1
          match m[kk]? with
          | some r' => if r' != r then bad := bad + 1
          | none => m := m.insert kk r
        | _ => pure ()
    | .error _ => pure ()
  return (n, m.size, bad)

/-- the same keyed by the last `w` tokens, with the spine or without -/
def winAppend (useSpine : Bool) (w : Nat) (l : List String) : Nat × Nat × Nat := Id.run do
  let mut m : Std.HashMap String String := {}
  let mut n := 0
  let mut bad := 0
  for i in l do
    match scanFiltered i with
    | .ok ts =>
      for k in [1:ts.size] do
        match phase (ts.extract 0 k) with
        | .opn sp =>
          let kk := (if useSpine then toString (repr sp) else "") ++ "|" ++ toString (repr (ts.extract (k - w) (k + 1)))
          let r := resKey (phase (ts.extract 0 (k + 1)))
          n := n + 1
          match m[kk]? with
          | some r' => if r' != r then bad := bad + 1
          | none => m := m.insert kk r
        | _ => pure ()
    | .error _ => pure ()
  return (n, m.size, bad)

/-- the state's reading: the pair at `simpleKey.tokenIndex` when a key is possible, as the fields fix it -/
def bms (s : ScannerState) : Bool := s.simpleKey.possible && !s.inFlow && (s.simpleKey.pos.col : Int) > s.currentIndent
def stateReading (s : ScannerState) : Array PT :=
  if !s.simpleKey.possible then real s.tokens else
  readAt s.tokens s.simpleKey.tokenIndex (if bms s then [.blockMappingStart, .key] else [.key])
/-- open, flow frames `flowReplay`, block frames `indents` less its base (and one mapping frame when `extra`) -/
def framesOk (s : ScannerState) (p : Res) (extra : Bool) : Bool :=
  (p matches .opn _) && flowFrames p == L4YAML.Proofs.FlowReplay.flowReplay s.tokens &&
    blockFrames p == (s.indents.toList.drop 1).map (·.isSequence) ++ (if extra then [false] else [])
def checked (i : String) : Bool := match scanFiltered i with
  | .ok ts => chk ts
  | .error _ => false
/-- at the states of scans passing the state check: (states, state's reading not open, of those open when dropped,
state's reading open with frames off, state's reading with frames, dropped with frames, both, neither) -/
def atReading (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  if !checked i then acc else
  (states i).foldl (fun (n, no, nd, fo, a, b, c, d) s =>
    let p := phase (stateReading s)
    let op := p matches .opn _
    let x := s.simpleKey.possible && framesOk s p (bms s)
    let y := framesOk s (phase (real s.tokens)) false
    (n + 1, no + (!op).toNat, nd + (!op && y).toNat, fo + (op && !framesOk s p (bms s)).toNat,
      a + x.toNat, b + y.toNat, c + (x && y).toNat, d + (!x && !y).toNat)) acc) (0, 0, 0, 0, 0, 0, 0, 0)
/-- overwriting steps: (steps, the pair not the one at the left state's `simpleKey.tokenIndex`) -/
def atPair (l : List String) : Nat × Nat := l.foldl (fun acc i =>
  (P930.steps i).1.foldl (fun (ow, np) (s, s') => match pairOf s s' with
    | none => (ow, np)
    | some k => (ow + 1, np + (!(s.simpleKey.possible && s.simpleKey.tokenIndex == k)).toNat)) acc) (0, 0)
/-- a state of the input whose state's reading is not open -/
def staleAt (i : String) : Bool := checked i && (states i).any fun s => !((phase (stateReading s)) matches .opn _)

/-- which reading is open with the state's frames: 0 neither, 1 dropped only, 2 saved key only, 3 both -/
def disj (s : ScannerState) : Nat :=
  (framesOk s (phase (real s.tokens)) false).toNat +
    2 * (s.simpleKey.possible && framesOk s (phase (stateReading s)) (bms s)).toNat
/-- the preprocessed states of checked scans, by `disj` -/
def atPre (l : List String) : Nat × List Nat := l.foldl (fun acc i =>
  if !checked i then acc else
  (P930.steps i).1.foldl (fun (n, c) (s, _) => match scanNextToken_preprocess s with
    | .ok (some (p, _)) => (n + 1, c.modify (disj p) (· + 1))
    | _ => (n, c)) acc) (0, [0, 0, 0, 0])
/-- the arm of a step, by the last token behind it -/
def arm (s' : ScannerState) : String := match ((real s'.tokens).back?.map (·.val) : Option YamlToken) with
  | some (.scalar ..) => "scalar"
  | some (.anchor _) => "&" | some (.alias _) => "*" | some (.tag ..) => "!"
  | some .value => ":" | some .key => "?" | some .blockEntry => "-"
  | some .flowSequenceStart => "[" | some .flowSequenceEnd => "]" | some .flowMappingStart => "{"
  | some .flowMappingEnd => "}" | some .flowEntry => "," | some .documentStart => "---" | some .documentEnd => "..."
  | some (.tagDirective ..) => "%" | some (.versionDirective ..) => "%"
  | _ => "other"
def sk (s : ScannerState) : Bool × Nat := (s.simpleKey.possible, if s.simpleKey.possible then s.simpleKey.tokenIndex else 0)
/-- per arm and half (`pre`: state to preprocessed, `arm`: preprocessed to next), the steps by `disj` before and
after -/
def table (l : List String) : List (String × List ((Nat × Nat) × Nat)) := Id.run do
  let mut m : Std.HashMap String (Std.HashMap (Nat × Nat) Nat) := {}
  for i in l do
    if checked i then
      for (s, s') in (P930.steps i).1 do
        match scanNextToken_preprocess s with
        | .ok (some (p, _)) =>
          for (k, x, y) in [("pre " ++ arm s', disj s, disj p), ("arm " ++ arm s', disj p, disj s')] do
            let h := m.getD k {}
            m := m.insert k (h.insert (x, y) (h.getD (x, y) 0 + 1))
        | _ => pure ()
  return (m.toList.map fun (k, h) => (k, h.toList.mergeSort
    (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)))).mergeSort (fun a b => a.1 ≤ b.1)
/-- per arm and half: (half-steps, saved reading flips with the saved key's fields unchanged, dropped reading
lost, dropped reading gained), the rows with a flip only -/
def untied (l : List String) : List (String × Nat × Nat × Nat × Nat) := Id.run do
  let mut m : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  for i in l do
    if checked i then
      for (s, s') in (P930.steps i).1 do
        match scanNextToken_preprocess s with
        | .ok (some (p, _)) =>
          for (k, x, y) in [("pre " ++ arm s', s, p), ("arm " ++ arm s', p, s')] do
            let (dx, dy) := (disj x, disj y)
            let (n, u, dl, dg) := m.getD k (0, 0, 0, 0)
            m := m.insert k (n + 1, u + (dx / 2 != dy / 2 && sk x == sk y).toNat,
              dl + (dx % 2 == 1 && dy % 2 == 0).toNat, dg + (dx % 2 == 0 && dy % 2 == 1).toNat)
        | _ => pure ()
  return (m.toList.filter fun (_, _, u, dl, dg) => u + dl + dg > 0).mergeSort (fun a b => a.1 ≤ b.1)
/-- a `:` here would use the saved key: it survives `scanValueClearKey` and `scanValueValidate` accepts -/
def usable (p : ScannerState) : Bool :=
  let k := scanValueClearKey p
  k.simpleKey.possible && (match scanValueValidate k with | .ok _ => true | .error _ => false)
/-- preprocessed states: (states, key possible with its reading not open, usable with its reading not open; in
front of `:`: states, usable, usable with its reading not open, not usable with the dropped reading not open) -/
def tie (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  if !checked i then acc else
  (P930.steps i).1.foldl (fun (n, a, b, c, u, d, e) (s, s') => match scanNextToken_preprocess s with
    | .ok (some (p, _)) =>
      let sv := disj p / 2 == 1
      let v := arm s' == ":"
      (n + 1, a + (p.simpleKey.possible && !sv).toNat, b + (usable p && !sv).toNat, c + v.toNat,
        u + (v && usable p).toNat, d + (v && usable p && !sv).toNat, e + (v && !usable p && disj p % 2 == 0).toNat)
    | _ => (n, a, b, c, u, d, e)) acc) (0, 0, 0, 0, 0, 0, 0)
/-- a preprocessed state of the input with the key possible and its reading not open -/
def tieAt (i : String) : Bool := checked i && (P930.steps i).1.any fun (s, _) => match scanNextToken_preprocess s with
  | .ok (some (p, _)) => p.simpleKey.possible && disj p / 2 == 0
  | _ => false
def refusedScan (i : String) : Bool := match scanFiltered i with
  | .error (.nestedMappingOnLine ..) => true
  | _ => false
def sweeps : List String := ins3 ++ piecesC4 ++ insD

def rowAgree : Bool := agree ins3 == (12367, 0) && agree insD == (4877, 0)
def rowFrame : Bool :=
  (List.range 3).map (fun t => frameAppend t ins3) == [(8141, 1952, 12), (8141, 3053, 0), (8141, 3535, 0)] &&
  (List.range 3).map (fun t => frameAppend t insD) == [(3103, 1095, 33), (3103, 1587, 0), (3103, 1735, 0)] &&
  [1, 2].map (fun t => frameAppend t piecesC4) == [(23815, 7869, 1), (23815, 9705, 0)]
def rowWin : Bool :=
  (List.range 5).map (fun w => (winAppend true w ins3).2.2) == [12, 3, 3, 1, 0] &&
  (List.range 5).map (fun w => (winAppend false w ins3).2.2) == [1367, 622, 347, 194, 84] &&
  winAppend true 3 piecesC4 == (23815, 11309, 29)
def rowReading : Bool :=
  atReading ins3 == (5774, 328, 328, 0, 2169, 5772, 2167, 0) &&
  atReading piecesC4 == (15990, 1090, 1090, 0, 6394, 15988, 6392, 0) &&
  atReading insD == (1946, 163, 163, 0, 512, 1946, 512, 0) && staleAt "- " && staleAt "- x"
def rowPair : Bool := atPair ins3 == (285, 0) && atPair piecesC4 == (1485, 0)
def rowPre : Bool :=
  atPre ins3 == (3661, [0, 144, 2, 3515]) && atPre piecesC4 == (10367, [0, 333, 2, 10032]) &&
  atPre insD == (1372, [0, 326, 0, 1046])
def expectedTable : List (String × List ((Nat × Nat) × Nat)) :=
  [("arm !", [((1, 1), 59), ((3, 2), 1), ((3, 3), 1013)]), ("arm %", [((1, 1), 46), ((3, 1), 117)]), ("arm &", [((1, 1), 78), ((3, 2), 1), ((3, 3), 1356)]), ("arm *", [((1, 1), 16), ((3, 2), 1), ((3, 3), 32)]), ("arm ,", [((1, 1), 11), ((3, 1), 22)]), ("arm -", [((1, 1), 33), ((3, 1), 1088), ((3, 3), 203)]), ("arm ---", [((1, 1), 206), ((3, 1), 339)]), ("arm ...", [((1, 1), 92), ((3, 1), 359)]), ("arm :", [((1, 1), 2), ((2, 1), 4), ((3, 1), 1797)]), ("arm ?", [((3, 1), 1374)]), ("arm [", [((1, 1), 5), ((3, 1), 270)]), ("arm ]", [((1, 3), 49), ((3, 1), 5), ((3, 3), 221)]), ("arm scalar", [((1, 1), 141), ((3, 2), 1), ((3, 3), 5944)]), ("arm {", [((1, 1), 4), ((3, 1), 253)]), ("arm }", [((1, 1), 1), ((1, 3), 60), ((3, 1), 3), ((3, 3), 193)]), ("pre !", [((1, 1), 59), ((1, 3), 884), ((3, 3), 130)]), ("pre %", [((1, 1), 46), ((1, 3), 117)]), ("pre &", [((1, 1), 78), ((1, 3), 1227), ((3, 3), 130)]), ("pre *", [((1, 1), 16), ((1, 3), 33)]), ("pre ,", [((1, 1), 11), ((3, 3), 22)]), ("pre -", [((1, 1), 17), ((1, 3), 1232), ((3, 1), 16), ((3, 3), 59)]), ("pre ---", [((1, 1), 118), ((1, 3), 332), ((3, 1), 88), ((3, 3), 7)]), ("pre ...", [((1, 1), 1), ((1, 3), 352), ((3, 1), 91), ((3, 3), 7)]), ("pre :", [((1, 1), 2), ((1, 3), 909), ((2, 2), 4), ((3, 3), 888)]), ("pre ?", [((1, 3), 1310), ((3, 3), 64)]), ("pre [", [((1, 1), 5), ((1, 3), 222), ((3, 3), 48)]), ("pre ]", [((1, 1), 49), ((1, 3), 132), ((3, 3), 94)]), ("pre scalar", [((1, 1), 141), ((1, 3), 5029), ((3, 3), 916)]), ("pre {", [((1, 1), 4), ((1, 3), 208), ((3, 3), 45)]), ("pre }", [((1, 1), 61), ((1, 3), 132), ((3, 3), 64)])]
def rowTable : Bool :=
  table sweeps == expectedTable &&
  untied sweeps == [("arm !", 1073, 0, 1, 0), ("arm %", 163, 117, 0, 0), ("arm &", 1435, 0, 1, 0), ("arm *", 49, 0, 1, 0),
    ("arm -", 1324, 1088, 0, 0), ("arm :", 1803, 0, 0, 4), ("arm scalar", 6086, 0, 1, 0)]
def rowTie : Bool :=
  tie ins3 == (3661, 141, 12, 479, 471, 0, 0) && tie piecesC4 == (10367, 287, 0, 1324, 1303, 0, 0) &&
  tie insD == (1372, 326, 326, 0, 0, 0, 0) && tieAt "&a : x" && refusedScan "&a : x: y" && tieAt "x\n---\n"

/-- the rows A to H; collected behind the chain's last link in `PhaseAppendRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1062 A the indexed phase, its positions forgotten, is the phase at every prefix of every scan: 0 of 12,367 and 0 of 4,877 differ" rowAgree
  check state "P1062 B the append keyed by each frame's symbol with its first tokens and by the appended token: with one token per frame 0 of 8,141, 0 of 3,103 and 1 of 23,815 appends differ from the first with their key; with two, 0 on the three lists" rowFrame
  check state "P1062 C the append keyed by the spine and the last tokens: 12, 3, 3, 1, 0 of 8,141 differ at windows 0 to 4 (29 of 23,815 at window 3); without the spine 1,367 to 84" rowWin
  check state "P1062 D the reading fixed by the state's saved key is not open at 328 of 5,774, 1,090 of 15,990 and 163 of 1,946 states of checked scans (witnesses `- `, `- x`), each open when dropped; where open its frames are the state's; no state has neither that reading nor the dropped one open with the state's frames" rowReading
  check state "P1062 E at the 285 and 1,485 overwriting steps the pair overwritten is the one at the left state's saved key index" rowPair
  check state "P1062 F at the preprocessed states of checked scans one of the two readings is open with the state's frames: 0 of 3,661, 10,367 and 1,372 have neither; the saved key's alone at 2, 2 and 0, the dropped alone at 144, 333 and 326" rowPre
  check state "P1062 G which reading is open before and after each half of each step, per arm (15 arms, 15,400 steps): the saved key's reading is lost with the saved key's fields unchanged at 1,088 `-` arms and 117 `%` arms and nowhere else; the dropped reading is lost at 4 arms (`!`, `&`, `*`, a scalar) and regained at 4 `:` arms" rowTable
  check state "P1062 H the saved key's fields do not fix its reading: at 141, 287 and 326 preprocessed states the key is possible and its reading not open (witness `&a : x`, where the scanner refuses `&a : x: y`); in front of a `:` a key that survives the clearing and the validation has its reading open (0 of 471 and 1,303) and without one the dropped reading is open (0 exceptions)" rowTie

end Tests.AdversarialInstantiation.P1062
