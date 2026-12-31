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

/-- the rows A to E; collected behind the chain's last link in `PhaseAppendRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1062 A the indexed phase, its positions forgotten, is the phase at every prefix of every scan: 0 of 12,367 and 0 of 4,877 differ" rowAgree
  check state "P1062 B the append keyed by each frame's symbol with its first tokens and by the appended token: with one token per frame 0 of 8,141, 0 of 3,103 and 1 of 23,815 appends differ from the first with their key; with two, 0 on the three lists" rowFrame
  check state "P1062 C the append keyed by the spine and the last tokens: 12, 3, 3, 1, 0 of 8,141 differ at windows 0 to 4 (29 of 23,815 at window 3); without the spine 1,367 to 84" rowWin
  check state "P1062 D the reading fixed by the state's saved key is not open at 328 of 5,774, 1,090 of 15,990 and 163 of 1,946 states of checked scans (witnesses `- `, `- x`), each open when dropped; where open its frames are the state's; no state has neither that reading nor the dropped one open with the state's frames" rowReading
  check state "P1062 E at the 285 and 1,485 overwriting steps the pair overwritten is the one at the left state's saved key index" rowPair

end Tests.AdversarialInstantiation.P1062
