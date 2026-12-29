module

public import Tests.AdversarialInstantiation.PlainCorrectedRows
public meta import Tests.AdversarialInstantiation.PlainCorrectedRows

/-! Item 1020: rows of the statement that the states of `P930.steps` are scan prefixes, read before it is proved.
Every column evaluates `P930.steps`, `scanNextToken`, `stepN` and `scanSeed` themselves.  `ScanPrefix` is a `Prop`
with no decision procedure: its column is the twin "the state is `stepN k (scanSeed i)`", which gives `ScanPrefix` by
`stepN_seed_prefix`, with the equality read through `P1019R.show_` (`ScannerState` has no `BEq`), which no lemma ties
to `=`.  Not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1020R
open L4YAML L4YAML.Scanner Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)
open L4YAML.Tests.Guards.OwedStepSplit (stepN)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1019R (show_)
open Tests.AdversarialInstantiation

def cols : Nat := 10

/-- rows members then non-members.  Columns: 0 inputs; 1 pairs of `(steps i).1`; 2 a pair `p` where
`scanNextToken p.1` is not `.ok (some p.2)`; 3 a pair whose `p.1` is not `stepN k (scanSeed i)` at its index `k`;
4 a last state `(steps i).2` that is not `stepN` at the number of pairs; 5 inputs with no pair; 6 a last state where
`scanNextToken` errs (a rejected input's); 7 one where it reads `.ok none` (the scan's end); 8 one where a step still
follows (the loop's budget ran out); 9 a pair whose `p.2` is not the next pair's `p.1`, or the last state. -/
def row (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    let (ps, last) := steps i
    let ix := ps.zip (List.range ps.length)
    let noStep := (ps.filter fun p => match scanNextToken p.1 with
      | .ok (some t) => show_ t != show_ p.2
      | _ => true).length
    let offN := (ix.filter fun (p, k) => show_ p.1 != show_ (stepN k (scanSeed i))).length
    let nexts := (ps.drop 1).map (·.1) ++ [last]
    let chain := ((ps.zip nexts).filter fun (p, n) => show_ p.2 != show_ n).length
    let (e, n, f) := match scanNextToken last with
      | .error _ => (1, 0, 0) | .ok none => (0, 1, 0) | .ok (some _) => (0, 0, 1)
    let fs := [1, ps.length, noStep, offN, if show_ last == show_ (stepN ps.length (scanSeed i)) then 0 else 1,
      if ps.isEmpty then 1 else 0, e, n, f, chain]
    t := t.modify (if mem then 0 else 1) fun c => c.zipWith (· + ·) fs.toArray
    for (b, k) in fs.zip (List.range cols) do
      if b != 0 && k ≥ 2 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

def main (args : List String) : IO Unit := do
  let pop := P1015R.popOf (args.getD 1 "0").toNat! (args.getD 0 "new")
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => row x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 2 (List.replicate cols 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate cols "")
  IO.println s!"stepsprefix {args} {pop.length}"
  IO.println s!"  member: {r.getD 0 []}"
  IO.println s!"  non-member: {r.getD 1 []}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1020R
