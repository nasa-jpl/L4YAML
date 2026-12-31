module

public import Tests.AdversarialInstantiation.PhaseKeySetRows
public meta import Tests.AdversarialInstantiation.PhaseKeySetRows

/-!
# Item 1080 — the index item 1071's function reads back, against the scanner state, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1080
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1060
open Tests.AdversarialInstantiation.P1062 Tests.AdversarialInstantiation.P1064 Tests.AdversarialInstantiation.P1065
open Tests.AdversarialInstantiation.P1066
open Tests.AdversarialInstantiation.P1071

/-- behind a saved key's two reserved tokens, the first index whose token is not a property (at most `n` read) -/
def behind (ts : Array PT) (k : SimpleKeyState) (n : Nat := 2) : Nat :=
  (List.range n).foldl (fun j _ => if (ts[j]?.map (·.val.isNodeProperty)).getD false then j + 1 else j)
    (k.tokenIndex + 2)
/-- at the states inside a flow collection, the outermost unmatched opening `j` against the outermost stack entry
`e`: [states, stack's size not the flow level, inside a flow collection, no opening or no entry, `e` possible,
`j ≠ e.tokenIndex`, `j ≠ behind e`, the two tokens at `e.tokenIndex` not both placeholders, `j - e.tokenIndex` is
2, 3, 4, nested, nested and `j = behind` of the innermost entry, `j = behind simpleKey`] -/
def rb (f : String → Bool) (l : List String) : List Nat := l.foldl (fun acc i =>
  if !f i then acc else (P1071.states i).foldl (fun a (s, _) =>
    let a := a.modify 0 (· + 1) |>.modify 1 (· + (s.simpleKeyStack.size != s.flowLevel).toNat)
    if s.flowLevel == 0 then a else
    let a := a.modify 2 (· + 1)
    match outerOpen s.tokens, s.simpleKeyStack[0]? with
    | some j, some e =>
      let ph (x : Nat) := match (s.tokens[x]?.map (·.val) : Option YamlToken) with
        | some .placeholder => true | _ => false
      let a := a.modify 4 (· + e.possible.toNat) |>.modify 5 (· + (j != e.tokenIndex).toNat)
        |>.modify 6 (· + (j != behind s.tokens e).toNat)
        |>.modify 7 (· + (!(ph e.tokenIndex && ph (e.tokenIndex + 1))).toNat)
        |>.modify 11 (· + (decide (s.simpleKeyStack.size > 1)).toNat)
        |>.modify 12 (· + (decide (s.simpleKeyStack.size > 1) &&
            s.simpleKeyStack.back?.map (behind s.tokens ·) == some j).toNat)
        |>.modify 13 (· + (j == behind s.tokens s.simpleKey).toNat)
      if j - e.tokenIndex - 2 < 3 then a.modify (8 + (j - e.tokenIndex - 2)) (· + 1) else a
    | _, _ => a.modify 3 (· + 1)) acc) (List.replicate 14 0)
/-- [states, doomed, doomed in inputs that scan, last states of scans, of them doomed] -/
def dm (l : List String) : List Nat := l.foldl (fun acc i =>
  let sc := scans i
  (P1071.states i).foldl (fun a (s, last) =>
    a.modify 0 (· + 1) |>.modify 1 (· + (doomed s).toNat) |>.modify 2 (· + (doomed s && sc).toNat)
      |>.modify 3 (· + (last && sc).toNat) |>.modify 4 (· + (last && sc && doomed s).toNat)) acc)
    (List.replicate 5 0)

/-- Row A: no field holds the index, and it is `behind` of the outermost stack entry. -/
def rowA : Bool :=
  rb ck ins3 == [9435, 0, 506, 0, 506, 506, 0, 0, 446, 60, 0, 56, 0, 0] &&
  rb all ins3 == [25992, 0, 3536, 0, 3536, 3536, 0, 0, 3218, 314, 4, 320, 0, 0] &&
  rb ck piecesC4 == [26357, 0, 1436, 0, 1436, 1436, 0, 0, 1248, 180, 8, 40, 0, 0] &&
  rb all piecesC4 == [135353, 0, 29523, 0, 29523, 29523, 0, 0, 26119, 3248, 156, 4500, 0, 0] &&
  rb ck insD == [3318, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] &&
  rb all insD == [15965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] &&
  rb ck insK == [26675, 0, 1026, 0, 1026, 1026, 0, 0, 496, 530, 0, 4, 0, 0] &&
  rb all insK == [220853, 0, 27756, 0, 27756, 27756, 0, 0, 11654, 16058, 44, 5740, 0, 0]
/-- Row B: doomed states are of inputs that do not scan; no scan ends doomed. -/
def rowB : Bool :=
  dm ins3 == [25992, 14, 0, 2113, 0] && dm piecesC4 == [135353, 182, 0, 5623, 0] &&
  dm insD == [15965, 0, 0, 870, 0] && dm insK == [220853, 2798, 0, 2817, 0]

/-- the rows; collected behind the chain's last link in `PhaseOuterRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1080 row A: inside a flow collection the outermost unmatched opening is at no saved key's `tokenIndex` (60,815 of 60,815 states differ) and is the first token that is not a property behind the two placeholders at the outermost stack entry's `tokenIndex`: 0 exceptions; the innermost entry and `simpleKey` give it at 0 states" rowA
  check state "P1080 row B: of 2,994 doomed states none is of an input that scans, and none of the 11,423 last states of scans is doomed" rowB

end Tests.AdversarialInstantiation.P1080
