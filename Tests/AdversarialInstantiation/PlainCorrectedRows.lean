module

public import Tests.AdversarialInstantiation.PlainKeySharedRows
public meta import Tests.AdversarialInstantiation.PlainKeySharedRows

/-! Item 1019: rows of the two corrected key-side statements of `Tests/Guards/Proofs/PlainSidesCorrected.lean`, of the
scanner facts `KeyStop` lacks, and of the sweeps' states against `stepN` from `scanSeed`.  The grammar's side of each
row is a search over the grammar's mirror, tied to no `Prop`; not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1019R
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf scanSeed)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation.P1015R (ends)
open Tests.AdversarialInstantiation

def cols : Nat := 14
def groups : Nat := 5

/-- the conclusion `KeySaved` and `KeySavedE` share, on the constants' own projections; tied to `KeySaved` in
`PlainCorrectedTie.lean` -/
def savedB (i : String) (s s' : ScannerState) : Bool := keyOk s' && s'.simpleKey.pos.col == (skipSep (surf i s)).col

/-- rows `[node, first key, next key, other, off the twin]`, members then non-members: the bare `plain` steps outside
flow (item 1015's rows).  Columns: 0 steps; 1 an implicit key at the content character ends at a `:`; 2 one with a
blank, a break or the end behind it (`KeySavedE`, `KeyStop` and the first fact asked); 3 `KeySaved` as first stated
false; 4 `KeySavedE` false; 5 `KeyStop` false; 6 first fact false: such a key is read and the scanner's line moved from the preprocessed state's;
7 second fact false: an in-line entry of a `blockKey` plain leaves the scanner's stop; 8 the same entry in
`flowOut`; 9 a continuation line of a `flowOut` plain at the floor's indentation or deeper leaves the scanner's
stop; 10 the scanner's line moved from the state's in front of preprocessing; 11 an in-line entry leaves the end of the
one-line `blockKey` plain whose blanks reach the scanner's stop; 12 column 9 where the line behind the stop's break
does not start with `---` or `...`; 13 where column 11 is asked (the stop is a one-line `blockKey` plain's end
plus blanks). -/
def stepRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate (2 * groups) (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if front s == 0 && s.flowLevel == 0 && (propsOf s).isEmpty && armOf s == some Arm.plain then
        let q := skipSep (surf i s)
        let e := surf i s'
        let keys := ((tImplicitKey q).map (·.1)).filter fun u => u.chars.head? == some ':'
        let keysE := keys.filter fun u => ends (u.chars.drop 1)
        let saved := savedB i s s'
        let pl := match scanNextToken_preprocess s with | .ok (some (p, _)) => p.line | _ => s.line
        let n0 := if (levelsOf s).isEmpty then 0 else topWidth s + 1
        let line := (List.range (i.length + 1)).any fun n => n0 ≤ n &&
          !(gseq (gstar sWhite) (gseq sBreak (gseq (sFold n) (sPlainChar .flowOut))) e).isEmpty
        let mark := ((gseq (gstar sWhite) sBreak) e).any fun b =>
          b.chars.take 3 == ['-', '-', '-'] || b.chars.take 3 == ['.', '.', '.']
        let fs := [true, !keys.isEmpty, !keysE.isEmpty, !keys.isEmpty && !saved, !keysE.isEmpty && !saved,
          keysE.any fun u => !(gopt sSepInLine e).contains u,
          !keysE.isEmpty && s'.line != pl,
          !(sInLineEntry .blockKey e).isEmpty, !(sInLineEntry .flowOut e).isEmpty,
          line,
          s'.line != s.line,
          (sPlainOneLine .blockKey q).any fun g => (gstar sWhite g).contains e && !(sInLineEntry .blockKey g).isEmpty,
          line && !mark,
          (sPlainOneLine .blockKey q).any fun g => (gstar sWhite g).contains e]
        let r := (if P868B.cursorB i s then P1009B.side i s else 4) + (if mem then 0 else groups)
        t := t.modify r fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        for (b, k) in fs.zip (List.range cols) do
          if b && k ≥ 1 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- a state as text: `ScannerState` has no `BEq` -/
def show_ (s : ScannerState) : String := toString (repr s)

/-- rows members then non-members.  Columns: 0 inputs; 1 states of `steps` (each step's state in front, and the last
state); 2 one that is not `stepN k (scanSeed i)` at its index `k`; 3 the first state is not `scanSeed i`; 4 states
with no step behind (the last of each input); 5 one of those where `scanNextToken` errs (a rejected input's);
6 one of those that is not `stepN` at its index. -/
def prefixRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate 7 0)
  let mut w : Array String := Array.replicate 7 ""
  for i in rows do
    let mem := !(traces i).isEmpty
    let (ps, last) := steps i
    let sts := ps.map (·.1) ++ [last]
    let bad := ((sts.zip (List.range sts.length)).filter fun (s, k) => show_ s != show_ (stepN k (scanSeed i))).length
    let errs := match scanNextToken last with | .error _ => 1 | _ => 0
    let fs := [1, sts.length, bad, if (sts.head?.map show_) == some (show_ (scanSeed i)) then 0 else 1, 1, errs,
      if show_ last == show_ (stepN ps.length (scanSeed i)) then 0 else 1]
    t := t.modify (if mem then 0 else 1) fun c => c.zipWith (· + ·) fs.toArray
    for (b, k) in fs.zip (List.range 7) do
      if b != 0 && k ≥ 1 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

def main (args : List String) : IO Unit := do
  let pop := P1015R.popOf (args.getD 2 "0").toNat! (args.getD 1 "new")
  let isP := args.head? == some "prefix"
  let (n, c) := if isP then (2, 7) else (2 * groups, cols)
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => if isP then prefixRow x else stepRow x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate n (List.replicate c 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate c "")
  IO.println s!"corrected {args} {pop.length}"
  let names := if isP then [""] else ["node", "first key", "next key", "other", "off the twin"]
  for (x, k) in r.zip (List.range n) do
    IO.println s!"  {if k < n / 2 then "member" else "non-member"} {names.getD (k % (n / 2)) ""}: {x}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1019R
