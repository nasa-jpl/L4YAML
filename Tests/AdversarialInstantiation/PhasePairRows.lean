module

public import Tests.AdversarialInstantiation.PhaseOuterRows
public meta import Tests.AdversarialInstantiation.PhaseOuterRows

/-!
# Item 1081 — the opening's index as a function of the state, and the two scanner facts under it, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1081
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1060
open Tests.AdversarialInstantiation.P1062 Tests.AdversarialInstantiation.P1064 Tests.AdversarialInstantiation.P1065
open Tests.AdversarialInstantiation.P1066 Tests.AdversarialInstantiation.P1071 Tests.AdversarialInstantiation.P1080

/-- the token index of the outermost flow opening, read off the state: behind the outermost stack entry's pair -/
def outerIdx (s : ScannerState) : Option Nat :=
  if s.flowLevel == 0 then none else s.simpleKeyStack[0]?.map (behind s.tokens)
/-- the state at flow level 0: itself, or cut at `outerIdx`, an alias put in the opening's place -/
def cutS (s : ScannerState) : ScannerState := match outerIdx s with
  | some j => { s with flowLevel := 0, tokens := (s.tokens.extract 0 j).push { s.tokens[j]! with val := .alias "x" } }
  | none => { s with flowLevel := 0 }
def namedS (s : ScannerState) : Bool := (danglingNodePos? (cutS s)).isSome
/-- item 1071's function through `outerIdx` -/
def pickS (s : ScannerState) : List (Nat × List YamlToken × Bool) := match key0 s with
  | none => []
  | some k =>
    if !namedS s || (s.indents.any fun e => e.isSequence && e.column == (k.pos.col : Int)) then [] else
    let b := (k.pos.col : Int) > s.currentIndent
    [(k.tokenIndex, (if b then [.blockMappingStart, .key] else [.key]), b)]
def pickOpenS (s : ScannerState) : Bool :=
  let ks := pickS s
  framesOk s (phaseN (readSet s.tokens (ks.map fun (k, xs, _) => (k, xs)))) (ks.any (·.2.2))
def doomedS (s : ScannerState) : Bool := namedS s && (pickS s).isEmpty
/-- [states, `namedS`, `pickS` or `doomedS` not item 1071's, neither doomed nor the reading taken open] -/
def agree (l : List String) : List Nat := l.foldl (fun acc i =>
  (P1071.states i).foldl (fun a (s, _) =>
    a.modify 0 (· + 1) |>.modify 1 (· + (namedS s != named s).toNat)
      |>.modify 2 (· + (pickS s != pick 2 s || doomedS s != doomed s).toNat)
      |>.modify 3 (· + (!doomedS s && !pickOpenS s).toNat)) acc) (List.replicate 4 0)
def ph (ts : Array PT) (x : Nat) : Bool := match (ts[x]?.map (·.val) : Option YamlToken) with
  | some .placeholder => true | _ => false
/-- a possible saved key without the two placeholders at its `tokenIndex` -/
def pairBad (ts : Array PT) (k : SimpleKeyState) : Bool :=
  k.possible && !(ph ts k.tokenIndex && ph ts (k.tokenIndex + 1))
def propsFrom (ts : Array PT) (a b : Nat) : Bool :=
  (List.range (b - a)).all fun d => (ts[a + d]?.map (·.val.isNodeProperty)).getD false
/-- [states, `simpleKey` possible, its pair bad, possible stack entries, pair bad, inside a flow collection, the
tokens from the outermost entry's pair to the opening not at most two properties] -/
def facts (l : List String) : List Nat := l.foldl (fun acc i =>
  (P1071.states i).foldl (fun a (s, _) =>
    let a := a.modify 0 (· + 1) |>.modify 1 (· + s.simpleKey.possible.toNat)
      |>.modify 2 (· + (pairBad s.tokens s.simpleKey).toNat)
      |>.modify 3 (· + (s.simpleKeyStack.toList.filter (·.possible)).length)
      |>.modify 4 (· + (s.simpleKeyStack.toList.filter (pairBad s.tokens)).length)
    if s.flowLevel == 0 then a else
    match outerOpen s.tokens, s.simpleKeyStack[0]? with
    | some j, some e => a.modify 5 (· + 1) |>.modify 6 (· + (!(decide (e.tokenIndex + 2 ≤ j) &&
        decide (j ≤ e.tokenIndex + 4) && propsFrom s.tokens (e.tokenIndex + 2) j)).toNat)
    | _, _ => a.modify 5 (· + 1) |>.modify 6 (· + 1)) acc) (List.replicate 7 0)
/-- the steps by what they do to the saved keys, per arm; `p` is the preprocessed state -/
def events (l : List String) : List (String × Nat) := Id.run do
  let mut m : Std.HashMap String Nat := {}
  let bump (m : Std.HashMap String Nat) (k : String) := m.insert k (m.getD k 0 + 1)
  for i in l do
    for (s, s') in (P930.steps i).1 do
      match scanNextToken_preprocess s with
      | .ok (some (p, _)) =>
        let wr (x y : ScannerState) :=
          y.simpleKey.possible && (!x.simpleKey.possible || x.simpleKey.tokenIndex != y.simpleKey.tokenIndex)
        let k := p.simpleKey
        let pr := k.possible && propsFrom p.tokens (k.tokenIndex + 2) p.tokens.size
        if wr s p then m := bump m s!"save pre, at the end {p.simpleKey.tokenIndex + 2 == p.tokens.size}"
        if wr p s' then m := bump m s!"save arm {arm s'}, restored {some s'.simpleKey == p.simpleKeyStack.back?}"
        if p.flowLevel == 0 && s'.flowLevel > 0 then m := bump m (s!"open {arm s'}, props only {pr}, pushed " ++
          s!"{s'.simpleKeyStack[0]? == some k}, {p.tokens.size - k.tokenIndex - 2}")
        if p.flowLevel == 0 && s'.flowLevel == 0 && k.possible && s'.simpleKey == k then
          m := bump m (s!"keep {arm s'}, props only {pr}, behind " ++
            s!"{propsFrom s'.tokens (k.tokenIndex + 2) s'.tokens.size}")
        if s.flowLevel > 0 then
          let j := (outerOpen s.tokens).getD 0
          let same (x y : ScannerState) := y.flowLevel > 0 && y.simpleKeyStack[0]? == x.simpleKeyStack[0]? &&
            (y.tokens.extract 0 (j + 1)).map (·.val) == (x.tokens.extract 0 (j + 1)).map (·.val)
          m := bump m s!"in flow pre, kept {same s p}"
          if s'.flowLevel > 0 then m := bump m s!"in flow arm, kept {same p s'}"
      | _ => pure ()
  return m.toList.mergeSort (fun a b => a.1 ≤ b.1)

/-- Row A: through `outerIdx` the function is item 1071's, and "doomed, or the reading taken is open" holds. -/
def rowA : Bool :=
  P1081.agree ins3 == [25992, 0, 0, 0] && P1081.agree piecesC4 == [135353, 0, 0, 0] &&
  P1081.agree insD == [15965, 0, 0, 0] && P1081.agree insK == [220853, 0, 0, 0]
/-- Row B: the pair at every possible saved key; at most two properties from the pair to the opening. -/
def rowB : Bool :=
  facts ins3 == [25992, 15580, 0, 3861, 0, 3536, 0] && facts piecesC4 == [135353, 81914, 0, 34259, 0, 29523, 0] &&
  facts insD == [15965, 11230, 0, 0, 0, 0, 0] && facts insK == [220853, 163445, 0, 34160, 0, 27756, 0]
/-- Row C: which half of a step writes the pair, and which arms add a token behind it. -/
def rowC : Bool := events (ins3 ++ piecesC4 ++ insD ++ insK) ==
  [("in flow arm, kept true", 17364), ("in flow pre, kept true", 18398),
   ("keep !, props only true, behind true", 9671), ("keep %, props only true, behind false", 2269),
   ("keep &, props only true, behind true", 22484), ("keep *, props only true, behind false", 24),
   ("keep -, props only true, behind false", 13834), ("keep scalar, props only true, behind false", 26908),
   ("open [, props only true, pushed true, 0", 5756), ("open [, props only true, pushed true, 1", 2552),
   ("open [, props only true, pushed true, 2", 50), ("open {, props only true, pushed true, 0", 5717),
   ("open {, props only true, pushed true, 1", 2559), ("open {, props only true, pushed true, 2", 50),
   ("save arm ], restored true", 660), ("save arm }, restored true", 633), ("save pre, at the end true", 118949)]

/-- the rows; collected behind the chain's last link in `PhasePairRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1081 row A: item 1071's function read through `outerIdx` (the opening's index off `simpleKeyStack[0]`) is the same function at all 398,163 states, and `doomed or the reading taken is open` has 0 exceptions" rowA
  check state "P1081 row B: the two tokens at the `tokenIndex` of each of 272,169 possible `simpleKey`s and 72,280 possible stack entries are placeholders, and from the outermost entry's pair to the opening stand at most two properties at all 60,815 states inside a flow collection: 0 exceptions" rowB
  check state "P1081 row C: a pair is written only by the preprocessing, at the array's end (118,949); `]` and `}` restore the stack's entry (1,293); `[` and `{` at flow level 0 push a possible key with properties only behind its pair (16,684); inside a flow collection no half of a step moves the outermost entry or the array up to the opening (35,762)" rowC

end Tests.AdversarialInstantiation.P1081
