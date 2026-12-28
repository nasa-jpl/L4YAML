module

public import Tests.AdversarialInstantiation.PlainWalkRows
public meta import Tests.AdversarialInstantiation.PlainWalkRows

/-! Item 1009 (a): the bare `plain` steps at which no reading `(n, m₀, m)` of a flow node with comments is completed
by the tail, by how the cursor relation reads the plain there.  A search over the grammar's mirror; not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1009
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation

def parkIx (s : ScannerState) : Nat :=
  match parkOf s with
  | .streamStart => 0 | .documentStart => 1 | .documentEnd => 2 | .directive => 3 | .value => 4
  | .blockEntry => 5 | .key => 6 | .finished => 7 | .other => 8

def cols : Nat := 13

/-- rows `[members, non-members]` of the bare `plain` steps from a state on the cursor twin; columns: 0 steps;
1 a tail-completing reading exists; 2 of them, a cursor reading ends at one (`Land`'s node side); 3 none exists;
then of column 3: 4 every cursor reading has the plain as the first key of a mapping the head opens (`KeyAt`);
5 every one stops in front of the plain, which the tails read; 6 both kinds occur; 7 no cursor reading of either
kind; 8 one of either kind and another of neither; 9 a cursor reading ends at a node reading; 10 no flow node with
comments is read at all; 11 no `:` behind the scanner's stop and blanks; 12 no cursor reading.  Then columns 4 to 7
by park, and the shortest input of each column. -/
def classRow (rows : List String) : List (List Nat) × List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate cols 0)
  let mut p : Array (Array Nat) := Array.replicate 9 (Array.replicate 4 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if front s == 0 && P868B.cursorB i s && armOf s == some Arm.plain then
        let q := skipSep (surf i s)
        let e := surf i s'
        let done := fun (m : SurfPos) =>
          (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any fun (fin, _) => fin.chars.isEmpty
        let rd := ((List.range (i.length + 2)).flatMap fun n => (tFlowNode n .flowOut q).flatMap fun (m₀, _) =>
          sSLComments m₀).eraseDups
        let tc := rd.any done
        let cur := (((P868B.head i s (surf i s)).map (·.1)).eraseDups).filter done
        let keyEnds := (tImplicitKey q).flatMap fun (u, _) =>
          if u.chars.head? == some ':' then
            (tseq (lift (glit ':')) (tseq (P868B.val q.col) (tCompactMapTail q.col)) u).map (·.1)
          else []
        let node := fun (m : SurfPos) => rd.contains m
        let k1 := fun (m : SurfPos) => keyEnds.contains m
        let k2 := fun (m : SurfPos) => skipSep m == q
        let a1 := cur.any k1
        let a2 := cur.any k2
        let other := cur.any fun m => !k1 m && !k2 m
        let colon := (gopt sSepInLine e).any fun u => u.chars.head? == some ':'
        let c4 := !tc && a1 && !a2 && !other
        let c5 := !tc && a2 && !a1 && !other
        let c6 := !tc && a1 && a2
        let c7 := !tc && !a1 && !a2
        let fs := [true, tc, tc && cur.any node, !tc, c4, c5, c6, c7, !tc && (a1 || a2) && other,
          !tc && cur.any node, !tc && rd.isEmpty, !tc && !colon, !tc && cur.isEmpty]
        t := t.modify (if mem then 0 else 1) fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        if mem then
          p := p.modify (parkIx s) fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) #[c4, c5, c6, c7]
        for (b, k) in fs.zip (List.range cols) do
          if b && k ≥ 2 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), p.toList.map (·.toList), w.toList)

/-- populations, each built from `k` so that none is built at start-up -/
def popOf (k : Nat) : String → List String
  | "w" => P941.sweep k
  | _ => P970.pinned.drop k

def main (args : List String) : IO Unit := do
  let pop := popOf (args.getD 1 "0").toNat! (args.headD "pinned")
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => classRow x).map (·.get)
  let add := List.zipWith (List.zipWith (· + ·))
  let r := (rs.map (·.1)).foldl add (List.replicate 2 (List.replicate cols 0))
  let pk := (rs.map (·.2.1)).foldl add (List.replicate 9 (List.replicate 4 0))
  let w := (rs.map (·.2.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate cols "")
  IO.println s!"classes {args} {pop.length}"
  for x in r do IO.println s!"  {x}"
  IO.println s!"  by park {pk}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1009
