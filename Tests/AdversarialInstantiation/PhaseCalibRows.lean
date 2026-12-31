module

public import Tests.AdversarialInstantiation.Level0Rows
public meta import Tests.AdversarialInstantiation.Level0Rows

/-!
# Item 1084 — the frames, the prefix and the fuel of the phase, rows

Rows only; the statements read here are proved in `Tests/Guards/Proofs/FramesOfOpen.lean`.  Capstone:
`parse_iff_grammar`, leaves `shape.27`, `shape.30`, `shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1084
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1062
open Tests.AdversarialInstantiation.P1082

def blockStep (st : List Bool) : YamlToken → List Bool
  | .blockSequenceStart => st ++ [true] | .blockMappingStart => st ++ [false] | .blockEnd => st.dropLast | _ => st
/-- the flow stack and the block stack behind one token -/
def stepF (st : List Bool × List Bool) (t : YamlToken) : List Bool × List Bool :=
  (L4YAML.Proofs.FlowReplay.flowStep st.1 t, blockStep st.2 t)
/-- the two stacks behind the tokens of `[i, j)` -/
def seg (ts : Array PT) (i j : Nat) (st : List Bool × List Bool) : List Bool × List Bool :=
  (ts.extract i j).foldl (fun st t => stepF st t.val) st
def framesS (sp : List Sym) : List Bool × List Bool := (flowFrames (.opn sp), blockFrames (.opn sp))
/-- a symbol that reads its own opening token -/
def isColl : Sym → Bool | .blockSeq | .blockMap | .flowSeq | .flowMap => true | _ => false
/-- the rank of a symbol among the calls at one position -/
def rank : Sym → Nat
  | .stream _ => 7 | .document => 6 | .flowSeqItems true => 6 | .flowMapEntries true => 6 | .node => 5
  | .content _ => 4 | .blockSeq | .blockMap | .flowSeq | .flowMap => 3 | .seqEntries => 2 | .mapEntries => 2
  | .keyEntry => 1 | .singlePair => 1 | .flowMapValue => 1 | _ => 0
/-- the fuel that is enough at a symbol and a position -/
def enough (ts : Array PT) (s : Sym) (i : Nat) : Nat := 8 * (ts.size - i) + rank s + 1

def syms : List Sym := [.stream .initial, .stream .afterDocument, .stream .afterDocumentEnd, .document, .directives,
  .node, .props, .content true, .content false, .seqEntries, .blockSeq, .blockMap, .mapEntries, .keyEntry,
  .entryValue true 0 0, .entryValue false 0 0, .flowSeq, .flowSeqItems true, .flowSeqItems false, .singlePair, .flowMap,
  .flowMapEntries true, .flowMapEntries false, .flowMapValue]
/-- the distinct arrays of the states of the inputs, refused or not: the tokens less the placeholders, the reading
taken, and the tokens of a scan -/
def arrays (l : List String) : Array (Array PT) := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for i in l do
    let fin := match scanFiltered i with | .ok ts => [ts] | _ => []
    for a in fin ++ (halves i).flatMap fun (_, _, y) => [real y.tokens, rdg y] do
      let id := toString (repr a)
      if !seen.contains id then
        seen := seen.insert id
        out := out.push a
  return out
def sameRes : Res → Res → Bool
  | .done a, .done b => a == b | .opn a, .opn b => framesS a == framesS b && a.length == b.length | .fail, .fail => true
  | _, _ => false
/-- at every symbol and position of every array: [arrays, answers not failed, the frames statement fails with the
proviso, without it, the fuel `enough` differs from a larger one, half of it differs] -/
def atSyms (as : Array (Array PT)) : List Nat := as.foldl (fun c ts =>
  (List.range (ts.size + 1)).foldl (fun c i => syms.foldl (fun c s =>
    let big := 8 * ts.size + 40
    let r := checkN ts big s i
    let ok : Bool := match r with
      | .done j => i ≤ j && j ≤ ts.size && [([], []), ([true], [false]), ([false, true], [true, true])].all fun st =>
          seg ts i j st == st
      | .opn sp => [([], []), ([true], [false])].all fun st =>
          seg ts i ts.size st == (st.1 ++ (framesS sp).1, st.2 ++ (framesS sp).2)
      | .fail => true
    c.modify 1 (· + (!(r matches .fail)).toNat)
      |>.modify 2 (· + (!ok && (!isColl s || i < ts.size)).toNat) |>.modify 3 (· + (!ok).toNat)
      |>.modify 4 (· + (!sameRes r (checkN ts (enough ts s i) s i)).toNat)
      |>.modify 5 (· + (!sameRes r (checkN ts (enough ts s i / 2) s i)).toNat)) c) c) (as.size :: List.replicate 5 0)
/-- the prefixes: [arrays not failed, prefixes read, not open under the restated bound, done arrays, done arrays
not open as their own prefix, failed arrays, failed arrays with a prefix not open] -/
def prefixes (as : Array (Array PT)) : List Nat := as.foldl (fun c ts =>
  let opn (k : Nat) : Bool := phaseN (ts.extract 0 k) matches .opn _
  match phaseN ts with
  | .opn _ => c.modify 0 (· + 1) |>.modify 1 (· + ts.size + 1)
      |>.modify 2 (· + ((List.range (ts.size + 1)).filter (!opn ·)).length)
  | .done j => c.modify 0 (· + 1) |>.modify 1 (· + j + 1) |>.modify 2 (· + ((List.range (j + 1)).filter (!opn ·)).length)
      |>.modify 3 (· + 1) |>.modify 4 (· + (!opn ts.size).toNat)
  | .fail => c.modify 5 (· + 1) |>.modify 6 (· + ((List.range (ts.size + 1)).any (!opn ·)).toNat))
  (List.replicate 7 0)

def sweeps4 : List (List String) := [ins3, P1060.piecesC4, P1060.insD, P1071.insK]
/-- Row A: the frames statement and the fuel at every symbol and position. -/
def rowA : Bool := sweeps4.map (fun l => atSyms (arrays l)) ==
  [[3856, 291387, 0, 15424, 0, 23136], [12733, 1033447, 0, 50932, 0, 76398], [1937, 143758, 0, 7748, 0, 11622],
   [10781, 1342127, 0, 43124, 0, 64686]]
/-- Row B: the prefixes of an array not failed, and the two controls. -/
def rowB : Bool := sweeps4.map (fun l => prefixes (arrays l)) ==
  [[3831, 18722, 0, 1599, 1599, 25, 25], [12646, 66937, 0, 4682, 4682, 87, 87], [1937, 9116, 0, 870, 870, 0, 0],
   [8403, 76228, 0, 2005, 2005, 2378, 2378]]

/-- the rows; collected by `PhaseCalibRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  Tests.check state "P1084 row A: at every symbol and position of 29,307 arrays (four sweeps, every state, refused inputs included) 2,810,719 answers are not failed; the frames statement fails at 0 with a collection symbol inside the array (117,228 without that proviso); the fuel `enough` differs from a larger one at 0, half of it at 175,842" rowA
  Tests.check state "P1084 row B: of 26,817 arrays not failed 171,003 prefixes are read under the restated bound, 0 not open; the 9,156 done arrays are not open as their own prefix (item 1082's statement is false there); the 2,490 failed arrays have a prefix not open" rowB

end Tests.AdversarialInstantiation.P1084
