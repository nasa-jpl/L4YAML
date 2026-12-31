module

public import Tests.AdversarialInstantiation.AliasRows
public import Tests.AdversarialInstantiation.AliasRest
public import L4YAML.Proofs.Scanner.FlowReplay
public import L4YAML.Proofs.Scanner.IndentReplay
public meta import Tests.AdversarialInstantiation.AliasRows

/-!
# Item 1059 — `Phase` as a Boolean mirror: the prefix reading of `TokenGrammar.check`, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.

`checkP` is `TokenGrammar.check` made three-valued: *done* at a position inside the array, *open* with the spine
(the symbols being read when the reading ran off the array or needed a token the array does not hold, outermost
first), or *fail*.  The *phase* of an array is the answer for `.stream .initial` behind `streamStart`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1059
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation.P1037 Tests.AdversarialInstantiation.P1039

inductive Res where
  | done (j : Nat)
  | opn (spine : List Sym)
  | fail
  deriving Inhabited

abbrev PT := Positioned YamlToken

/-- read the token at `p`, or leave the reading open -/
def rd (ts : Array PT) (p : Nat) (k : Option YamlToken → Res) : Res := if p < ts.size then k (tok ts p) else .opn []
def bnd (r : Res) (k : Nat → Res) : Res := match r with | .done j => k j | r => r
def ite' (b : Bool) (r : Res) : Res := if b then r else .fail

def checkP (ts : Array PT) : Nat → Sym → Nat → Res
  | 0, _, _ => .fail
  | f + 1, s, i =>
    let r : Res := match s with
    | .stream st => rd ts i fun t => match t with
      | some .streamEnd => .done i
      | some .documentEnd => checkP ts f (.stream .afterDocumentEnd) (i + 1)
      | some t => ite' (st.validNextToken t) <| bnd (checkP ts f .document i) fun m =>
          ite' (i < m) <| rd ts m fun tm =>
            if isDocEnd tm then checkP ts f (.stream .afterDocumentEnd) (m + 1) else checkP ts f (.stream .afterDocument) m
      | none => .fail
    | .document => bnd (checkP ts f .directives i) fun d =>
        ite' (decide (DirectiveHandlesUnique ts i d)) <| rd ts d fun td =>
          if isDocStart td then rd ts (d + 1) fun _ => ite' (docStartLineOk ts d) (checkP ts f .node (d + 1))
          else ite' (d == i) (checkP ts f .node d)
    | .directives => rd ts i fun t => if isDirective t then checkP ts f .directives (i + 1) else .done i
    | .node => rd ts i fun t => match t with
      | some (.alias _) => .done (i + 1)
      | _ => bnd (checkP ts f .props i) fun m => rd ts m fun _ =>
          ite' (propsLineOk ts i m) (checkP ts f (.content (isSeqEntryAt ts i)) m)
    | .props => rd ts i fun t =>
        if isAnchor t then rd ts (i + 1) fun u => if isTag u then .done (i + 2) else ite' (!isProp u) (.done (i + 1))
        else if isTag t then rd ts (i + 1) fun u => if isAnchor u then .done (i + 2) else ite' (!isProp u) (.done (i + 1))
        else .done i
    | .content se => rd ts i fun t => match t with
      | some (.scalar ..) => .done (i + 1)
      | some .blockSequenceStart => checkP ts f .blockSeq i
      | some .blockMappingStart => checkP ts f .blockMap i
      | some .blockEntry => if se then .done i else checkP ts f .seqEntries i
      | some .flowSequenceStart => checkP ts f .flowSeq i
      | some .flowMappingStart => checkP ts f .flowMap i
      | t => ite' (emptyFollower t) (.done i)
    | .blockSeq => rd ts i fun t => match t with
      | some .blockSequenceStart => bnd (checkP ts f .seqEntries (i + 1)) fun k => rd ts k fun tk =>
          match tk with | some .blockEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .seqEntries => rd ts i fun t =>
        if isBlockEntry t then bnd (checkP ts f .node (i + 1)) fun m => checkP ts f .seqEntries m else .done i
    | .blockMap => rd ts i fun t => match t with
      | some .blockMappingStart => bnd (checkP ts f .mapEntries (i + 1)) fun k => rd ts k fun tk =>
          match tk with | some .blockEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .mapEntries => rd ts i fun t =>
        if isKey t then bnd (checkP ts f .keyEntry i) fun m => checkP ts f .mapEntries m
        else if isValue t then bnd (checkP ts f .node (i + 1)) fun m => checkP ts f .mapEntries m
        else .done i
    | .keyEntry => rd ts i fun t => match t with
      | some .key => bnd (checkP ts f .node (i + 1)) fun m =>
          checkP ts f (.entryValue (keyHasContentAt ts (i + 1)) (lineAt ts i) (colAt ts i)) m
      | _ => .fail
    | .entryValue khc kl kc => rd ts i fun t =>
        if isValue t then rd ts (i + 1) fun u => rd ts (if isProp u then i + 2 else i + 1) fun _ =>
          ite' (valuePropsOk ts i kc && keyLineOk ts (i + 1) khc kl) (checkP ts f .node (i + 1))
        else if isKey t then rd ts (i + 1) fun u => if isValue u then checkP ts f .node (i + 2) else .done i
        else .done i
    | .flowSeq => rd ts i fun t => match t with
      | some .flowSequenceStart => bnd (checkP ts f (.flowSeqItems true) (i + 1)) fun k => rd ts k fun tk =>
          match tk with | some .flowSequenceEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .flowSeqItems first => rd ts i fun t =>
        if isFlowSeqEnd t then .done i
        else match flowSep ts first i with
          | none => .fail
          | some q => rd ts q fun tq =>
            if isKey tq then bnd (checkP ts f .singlePair q) fun m => checkP ts f (.flowSeqItems false) m
            else if isFlowSeqEnd tq then ite' (!first) (.done q)
            else bnd (checkP ts f .node q) fun m => checkP ts f (.flowSeqItems false) m
    | .singlePair => rd ts i fun t => match t with
      | some .key => bnd (checkP ts f .node (i + 1)) fun r => rd ts r fun tr =>
          if isValue tr then checkP ts f .node (r + 1) else .done r
      | _ => .fail
    | .flowMap => rd ts i fun t => match t with
      | some .flowMappingStart => bnd (checkP ts f (.flowMapEntries true) (i + 1)) fun k => rd ts k fun tk =>
          match tk with | some .flowMappingEnd => .done (k + 1) | _ => .fail
      | _ => .fail
    | .flowMapEntries first => rd ts i fun t =>
        if isFlowMapEnd t then .done i
        else match flowSep ts first i with
          | none => .fail
          | some q => rd ts q fun tq =>
            if isFlowMapEnd tq then ite' (!first) (.done q)
            else bnd (checkP ts f .node (if isKey tq then q + 1 else q)) fun r =>
              bnd (checkP ts f .flowMapValue r) fun m => checkP ts f (.flowMapEntries false) m
    | .flowMapValue => rd ts i fun t =>
        if isKey t then rd ts (i + 1) fun u => if isValue u then checkP ts f .node (i + 2) else .done (i + 1)
        else if isValue t then checkP ts f .node (i + 1) else .done i
    match r with
    | .opn sp => .opn (s :: sp)
    | r => r

/-- the phase of an array -/
def phase (ts : Array PT) : Res :=
  if ts.size == 0 then .opn [] else
  match tok ts 0 with
  | some .streamStart => checkP ts (8 * ts.size + 8) (.stream .initial) 1
  | _ => .fail

def isFail : Res → Bool | .fail => true | _ => false
def closed (ts : Array PT) : Bool := match phase ts with | .done j => j + 1 == ts.size | _ => false
def flowFrames : Res → List Bool
  | .opn sp => sp.filterMap fun s => match s with | .flowSeq => some true | .flowMap => some false | _ => none
  | _ => []
def blockFrames : Res → List Bool
  | .opn sp => sp.filterMap fun s => match s with | .blockSeq => some true | .blockMap => some false | _ => none
  | _ => []
def real (ts : Array PT) : Array PT := ts.filter fun t => t.val != .placeholder

/-- on whole arrays: (arrays, `checkTokenGrammar`, `closed` differing from it, arrays with the grammar and a
failing proper prefix, proper prefixes read) -/
def whole (l : List (Array PT)) : Nat × Nat × Nat × Nat × Nat := l.foldl (fun (n, g, d, pf, pr) ts =>
  let c := checkTokenGrammar ts
  let bad := c && (List.range ts.size).any fun k => isFail (phase (ts.extract 0 k))
  (n + 1, g + c.toNat, d + (closed ts != c).toNat, pf + bad.toNat, pr + (if c then ts.size else 0))) (0, 0, 0, 0, 0)

/-- the scan states of an input: every state the loop passes, the last included -/
def states (i : String) : List ScannerState := let (st, last) := P930.steps i; st.map (·.1) ++ [last]

/-- at the scan states: (states, phase open, done, fail, flow frames off `flowReplay`, block frames off the
replay's kinds, block frames off `indents` less its base) -/
def atStates (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  (states i).foldl (fun (n, o, d, f, ff, bf, bi) s =>
    let ts := real s.tokens
    let p := phase ts
    let op := p matches .opn _
    (n + 1, o + op.toNat, d + (p matches .done _ : Bool).toNat, f + (isFail p).toNat,
      ff + (op && flowFrames p != L4YAML.Proofs.FlowReplay.flowReplay s.tokens).toNat,
      bf + (op && blockFrames p != (L4YAML.Proofs.IndentReplay.replay s.tokens).map (·.2)).toNat,
      bi + (op && blockFrames p != (s.indents.toList.drop 1).map (·.isSequence)).toNat)) acc) (0, 0, 0, 0, 0, 0, 0)

/-- the first inputs with a state of the given defect (0 fail, 1 flow, 2 block) -/
def wit (k : Nat) (l : List String) : List String := (l.filter fun i => (states i).any fun s =>
  let p := phase (real s.tokens)
  match k with
  | 0 => isFail p
  | 1 => (p matches .opn _) && flowFrames p != L4YAML.Proofs.FlowReplay.flowReplay s.tokens
  | _ => (p matches .opn _) && blockFrames p != (L4YAML.Proofs.IndentReplay.replay s.tokens).map (·.2)).take 8

/-- the steps: (steps, overwriting an earlier slot, of them not emitting `value` last, appending steps whose old
array is not a prefix of the new one, overwriting steps where the old phase was done / open / fail, overwriting
steps whose new phase is fail) -/
def atSteps (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  (P930.steps i).1.foldl (fun (n, ow, nv, np, od, oo, of', nf) (s, s') =>
    let over := (List.range s.tokens.size).any fun k => (s.tokens[k]?.map (·.val)) != (s'.tokens[k]?.map (·.val))
    let a := real s.tokens
    let b := real s'.tokens
    let pre := (b.extract 0 a.size).map (·.val) == a.map (·.val)
    let p := phase a
    (n + 1, ow + over.toNat, nv + (over && (b.back?.map (·.val)) != some .value).toNat, np + (!over && !pre).toNat,
      od + (over && (p matches .done _ : Bool)).toNat, oo + (over && (p matches .opn _ : Bool)).toNat, of' + (over && isFail p).toNat,
      nf + (over && isFail (phase b)).toNat)) acc) (0, 0, 0, 0, 0, 0, 0, 0)

/-- the readings of a state's array: placeholders dropped; or the last reserved pair read as the key it may become
(`key`, or `blockMappingStart` `key`), the other placeholders dropped -/
def variants (ts : Array PT) : List (Array PT) :=
  match ((List.range ts.size).reverse.find? fun k => (ts[k]?.map (·.val)) == some .placeholder && (ts[k + 1]?.map (·.val)) == some .placeholder) with
  | none => [real ts]
  | some k =>
    let at' (xs : List YamlToken) : Array PT := real (ts.extract 0 k) ++ (xs.toArray.map fun x => { ts[k]! with val := x }) ++ real (ts.extract (k + 2) ts.size)
    [real ts, at' [.key], at' [.blockMappingStart, .key]]

/-- fail states by the scan's end: (states failing with placeholders dropped in inputs that scan, in inputs the
scanner refuses; states failing under every reading, in inputs that scan, in inputs refused) -/
def failSplit (l : List String) : Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  let ok := (scanFiltered i) matches .ok _
  (states i).foldl (fun (a, b, c, d) s =>
    let f := isFail (phase (real s.tokens))
    let g := f && (variants s.tokens).all fun v => isFail (phase v)
    if ok then (a + f.toNat, b, c + g.toNat, d) else (a, b + f.toNat, c, d + g.toNat)) acc) (0, 0, 0, 0)
def witAll (ok : Bool) (l : List String) : List String := (l.filter fun i => ((scanFiltered i) matches .ok _) == ok && (states i).any fun s =>
  (variants s.tokens).all fun v => isFail (phase v)).take 10

def piecesC : List String := ["a", ": ", "- ", "? ", "\n", "  ", "[", "]", "{", "}", ", ", "&a ", "!t "]
def scansOf (l : List String) : List (Array PT) := l.filterMap fun i => match scanFiltered i with | .ok ts => some ts | .error _ => none

def ins3 : List String := sweep piecesA 3 ++ sweep piecesB 3 ++ sweep piecesC 3 ++ classes.flatMap (·.2)
def rowWhole : Bool := whole (arrays2.map ptsOf) == (54241, 1412, 0, 0, 8161)
def rowScans : Bool := whole (scansOf ins3) == (2113, 2113, 0, 0, 10254)
def rowStates : Bool := atStates ins3 == (14443, 14416, 0, 27, 0, 0, 0)
def rowSteps : Bool := atSteps ins3 == (7742, 285, 0, 0, 0, 283, 2, 0)
def rowFail : Bool := failSplit ins3 == (2, 25, 0, 6)
/-- compiled witnesses: a scan state whose array fails with the placeholders dropped and not with the reserved
pair read as a key, in an input that scans; a state failing under every reading, in an input the scanner refuses -/
def rowWitness : Bool :=
  (scanFiltered "&a x: 1\n*a : 2\n") matches .ok _ &&
  ((states "&a x: 1\n*a : 2\n").any fun s => isFail (phase (real s.tokens)) && !(variants s.tokens).all fun v => isFail (phase v)) &&
  !((scanFiltered "- a\na") matches .ok _) &&
  ((states "- a\na").any fun s => (variants s.tokens).all fun v => isFail (phase v))

/-- the rows A to F; collected behind the chain's last link in `PhaseRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1059 A on whole arrays the phase is done at the last position exactly when `checkTokenGrammar` holds, and no proper prefix of a grammatical array fails (54,241 arrays, 8,161 prefixes)" rowWhole
  check state "P1059 B every scan of the sweeps has `checkTokenGrammar` and a phase done at its end; none of its 10,254 proper prefixes fails" rowScans
  check state "P1059 C at 14,443 scan states: no phase is done, 27 fail with the placeholders dropped; flow frames are `flowReplay`, block frames the indentation replay and `indents` less its base (0 exceptions)" rowStates
  check state "P1059 D of 7,742 steps 285 overwrite an earlier slot, each emitting `value` last; a step that overwrites none only appends; no overwriting step ends in a failing phase" rowSteps
  check state "P1059 E the failing states: 2 in inputs that scan, 0 of them under every reading of the reserved pair; 25 in inputs the scanner refuses, 6 under every reading" rowFail
  check state "P1059 F the two witnesses, compiled: `&a x: 1⏎*a : 2` (repaired by reading the reserved pair as a key) and `- a⏎a` (refused by the scanner, failing under every reading)" rowWitness

end Tests.AdversarialInstantiation.P1059
