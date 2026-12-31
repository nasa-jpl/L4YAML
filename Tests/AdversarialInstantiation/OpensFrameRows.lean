module

public import Tests.AdversarialInstantiation.OwedStartPrice
public meta import Tests.AdversarialInstantiation.OwedStartPrice

/-!
# Item 1060 — rows for the frames of `Opens`, the walk, and the candidate `KeyIn`

Rows only, on every state of every input, members or not.  `sameB` is the twin of `OpensCarrier.Same` and `keyInB`
of `OpensCarrier.KeyIn`, searches not proved against their `Prop`s; `closeN`, `walk` and `realFrom` are copies of
`OpensCarrier`'s (a legacy file, which a `module` cannot import); a step's arm is `OwedStepSplit.armOf`.  The
sweeps are read by `lake -d suite exe startrestsweep frame|walk|twinopen POP`.
-/

@[expose] public section

open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.PositionalStepFacts (PT)

namespace Tests.AdversarialInstantiation.P1060
open P1040 (closeMembers closeOthers behindMembers behindOthers closeTop)
open P930 (steps)

def closeN : Nat → ScannerState → ScannerState
  | 0, s => s
  | k + 1, s => closeN k (closeTop s)

/-- The depth behind a run of real tokens, last first; none once an opener of the run is unmatched. -/
def walk : List PT → Nat → Option Nat
  | [], d => some d
  | t :: r, d => match t.val with
    | .flowSequenceEnd | .flowMappingEnd => walk r (d + 1)
    | .flowSequenceStart | .flowMappingStart => if d ≤ 1 then none else walk r (d - 1)
    | _ => walk r d

/-- The real tokens from slot `j` on, last first. -/
def realFrom (s : ScannerState) (j : Nat) : List PT := ((s.tokens.toList.drop j).filter isReal).reverse

/-- The twin of `KeyIn`: the walk from the live key's slot at depth 1, and from each stacked key's at its depth. -/
def keyInB (s : ScannerState) : Bool :=
  (!s.simpleKey.possible || (walk (realFrom s s.simpleKey.tokenIndex) 1).isSome) &&
  (s.simpleKeyStack.toList.reverse.zipIdx.all fun (k, j) => !k.possible || (walk (realFrom s k.tokenIndex) (j + 2)).isSome)

/-- The twin of `Same`: the tokens in front of the node, the node, the flow, and a node pending on both. -/
def sameB (a b : ScannerState) : Bool :=
  let ca := cutAt a.tokens.toList (target a); let cb := cutAt b.tokens.toList (target b)
  ca == cb && ((a.tokens.toList.drop ca.length).find? isReal) == ((b.tokens.toList.drop cb.length).find? isReal) &&
  a.flowLevel == b.flowLevel && a.flowStack == b.flowStack && decide (Pending a) && decide (Pending b)

/-- 0 an opener, 1 a closer, 2 any other step. -/
def cls (s : ScannerState) : Option Nat := (armOf s).map fun a =>
  if a == .seqStart || a == .mapStart then 0 else if a == .seqEnd || a == .mapEnd then 1 else 2

/-- states, `keyInB` false; opener, closer, other steps; the frame violated at each of the three -/
def frameRow (rows : List String) : List Nat := Id.run do
  let mut n := Array.replicate 8 0
  for i in rows do
    for (s, s') in (steps i).1 do
      n := (n.modify 0 (· + 1)).modify 1 (· + (!keyInB s).toNat)
      if let some k := cls s then
        let z := s.flowStack.size; let z' := s'.flowStack.size
        let bad := if k == 0 then z' != z + 1 || (List.range z).any fun j => !sameB (closeN (j + 1) s) (closeN (j + 2) s')
          else if k == 1 then z' + 1 != z || !sameB (closeN 1 s) s' ||
            (List.range z').any fun j => !sameB (closeN (j + 2) s) (closeN (j + 1) s')
          else z' != z || (List.range z).any fun j => !sameB (closeN (j + 1) s) (closeN (j + 1) s')
        n := (n.modify (2 + k) (· + 1)).modify (5 + k) (· + bad.toNat)
  return n.toList

/-- `target_closed` false, over every `k` up to the stack's size plus one. -/
def tcBad (s : ScannerState) : Nat := ((List.range (s.flowStack.size + 2)).filter fun k =>
  target (closeN (k + 1) s) != ((afterNode (realToks s) (k + 1)).dropWhile (·.val.isNodeProperty)).length).length

/-- `afterNode_walk` false at depth `d`, over every split of the state's real tokens. -/
def awBad (s : ScannerState) (d : Nat) : Nat := let R := realToks s
  ((List.range (R.length + 1)).filter fun n => match walk (R.take n) d with
    | some d' => afterNode R d != afterNode (R.drop n) d'
    | none => false).length

/-- states, `target_closed` false, `afterNode_walk` false at `d = 0, 1, 2, 3` -/
def walkRow (rows : List String) : List Nat := Id.run do
  let mut n := Array.replicate 6 0
  for i in rows do
    for (s, _) in (steps i).1 do
      n := ((((n.modify 0 (· + 1)).modify 1 (· + tcBad s)).modify 2 (· + awBad s 0)).modify 3 (· + awBad s 1)).modify 4 (· + awBad s 2)
      n := n.modify 5 (· + awBad s 3)
  return n.toList

/-- inputs that are no members, their opener steps, those from a state on `Owed`'s twin -/
def twinOpenRow (rows : List String) : List Nat := Id.run do
  let mut n := Array.replicate 3 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty then
      n := n.modify 0 (· + 1)
      for (s, _) in (steps i).1 do
        if cls s == some 0 then n := (n.modify 1 (· + 1)).modify 2 (· + (P868B.owedB i s).toNat)
  return n.toList

/-- Item 1040's directed rows, and nested collections with keys, properties, a closer too many, none. -/
def directed : List String := closeMembers ++ closeOthers ++ behindMembers ++ behindOthers ++
  ["[a: b, {c}, [d]: e]\n", "[ [a]: b ]\n", "{a: [b], ? c : {d: e}}\n", "[a\n", "{a: [b}\n", "[a]]\n", "&x [a]: b\n",
   "[&x [a]: b, c]\n", "[[[[a]]]]: b\n"]

/-! **F HELD** (predicted 0 before the reading): on 310 states of the 52 directed inputs `keyInB` is false at 0; at
51 opener, 41 closer and 218 other steps the frame is violated at 0. -/
#guard frameRow directed == [310, 0, 51, 41, 218, 0, 0, 0]

/-! **W**: `afterNode_walk` as first stated, for every depth, is REFUTED at `d = 0`: a single plain token `t` in
front walks to depth 0, and `afterNode ([t] ++ X) 0 = X`, not `afterNode X 0`.  With `0 < d` it is false at 0. -/
def plainTok : PT := { pos := default, val := .scalar "a" .plain, endPos := default }
#guard walk [plainTok] 0 == some 0 &&
  (afterNode ([plainTok] ++ [plainTok, plainTok]) 0).length == 2 && (afterNode [plainTok, plainTok] 0).length == 1
#guard (walkRow directed).take 2 == [310, 0] && (walkRow directed)[2]! > 0 && (walkRow directed).drop 3 == [0, 0, 0]

end Tests.AdversarialInstantiation.P1060
