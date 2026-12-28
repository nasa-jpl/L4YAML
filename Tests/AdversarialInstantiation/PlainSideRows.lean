module

public import Tests.AdversarialInstantiation.PlainBlankRows
public meta import Tests.AdversarialInstantiation.PlainBlankRows

/-! Item 1009 (c): rows of the named hypotheses of `Tests/Guards/Proofs/PlainSidesSkeleton.lean`, at the bare `plain`
steps from a state on the cursor twin, by the side the cursor's reading takes (`P1009B.side`).  At a cursor end
`m` that a flow node with comments ends at, its witnesses are the `(n, m₀)` with `m₀` an end of `tFlowNode n` at the
content character and `m` in `sSLComments m₀`: what `Land`'s node side says exists.  A search over the grammar's
mirror; not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1009C
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Proofs.StepFacts (cutLevels)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation

/-- `SForbiddenFree a b` by its text (item 972's reading, copied: its module has a root `main`) -/
def freeT (a b : SurfPos) : Bool := Id.run do
  let span := a.chars.length - b.chars.length
  let mut l := a.chars
  let mut ls := a.col == 0
  for _ in [0:span] do
    if ls && (l.take 3 == ['.', '.', '.'] || l.take 3 == ['-', '-', '-']) &&
        ((l.drop 3).head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r') then return false
    ls := l.head?.any fun c => c == '\n' || c == '\r'
    l := l.tail
  return true

def cols : Nat := 17

/-- rows `[node, first key, next key, other]`, members then non-members.  Columns: 0 steps.  Node side, at the
cursor ends a node reading ends at: 1 one has no witness with `n₀ ≤ n`; 2 one has a witness with `n < n₀`;
3 one has a witness that is not `SForbiddenFree`; 4 one has no free witness; 5 one has no witness with `n₀ ≤ n`
that is free (`hPick` false); 6 route A's conclusion false at a witness with `n₀ ≤ n` that is free (`hN`);
7 `Done` false from the scanner's stop to a cursor node end (`hDone`).  Key sides: 8 an implicit key at the
content character ends at a `:` the blanks from the scanner's stop do not reach (`hY`); 9 the saved key is not
on the line or not at the content character's column (`hK`, asked where such a key is read); 10 no implicit key
ending at a `:` is read.  All sides: 11 the levels behind are not the cut (`hL`); 12 a `?` state of a kept level
changed (`hE`); 13 behind: in flow, a property, or not a finished node.  Key sides, restated: 14 column 8 asked only when a
blank, a break or the end is behind the `:` (`KeyStop`); 15 a block value read behind a `:` that none of them follows
(`ValStart` false); 16 no implicit key ending at such a `:` is read. -/
def sideRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 8 (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if front s == 0 && P868B.cursorB i s && armOf s == some Arm.plain then
        let q := skipSep (surf i s)
        let e := surf i s'
        let n0 := if (levelsOf s).isEmpty then 0 else topWidth s + 1
        let done := fun (m : SurfPos) =>
          (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any fun (fin, _) => fin.chars.isEmpty
        let rd := (List.range (i.length + 2)).flatMap fun n => (tFlowNode n .flowOut q).flatMap fun (m₀, _) =>
          (sSLComments m₀).map fun m => (n, m₀, m)
        let cur := (((P868B.head i s (surf i s)).map (·.1)).eraseDups).filter done
        let ce := cur.filter fun m => rd.any (·.2.2 == m)
        let wit := fun (m : SurfPos) => rd.filter (·.2.2 == m)
        let good := fun (m : SurfPos) => (wit m).filter fun x => n0 ≤ x.1 && freeT q x.2.1
        let blank := (charBefore i s'.offset).any fun c => c == ' ' || c == '\t'
        let keys := ((tImplicitKey q).map (·.1)).filter fun u => u.chars.head? == some ':'
        let ends := fun (u : SurfPos) => (u.chars.drop 1).head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'
        let keysE := keys.filter ends
        let val := talt (tBlockNode (q.col + 1) .blockOut) (lift sSLComments)
        let fs := [true,
          ce.any fun m => !(wit m).any (n0 ≤ ·.1), ce.any fun m => (wit m).any (·.1 < n0),
          ce.any fun m => (wit m).any fun x => !freeT q x.2.1, ce.any fun m => !(wit m).any fun x => freeT q x.2.1,
          ce.any fun m => (good m).isEmpty,
          ce.any fun m => (good m).any fun x => !(gopt sSepInLine x.2.1).contains e,
          ce.any fun m => !((P868B.done blank e).map (·.1)).contains m,
          keys.any fun u => !(gopt sSepInLine e).contains u,
          !keys.isEmpty && !(keyOk s' && s'.simpleKey.pos.col == q.col),
          keys.isEmpty,
          levelsOf s' != cutLevels q.col (levelsOf s),
          (levelsOf s').any fun l => explicitOpen i s' l.width != explicitOpen i s l.width,
          s'.flowLevel != 0 || !(propsOf s').isEmpty || front s' != 0 || (match parkOf s' with | .finished => false | _ => true),
          keysE.any fun u => !(gopt sSepInLine e).contains u,
          keys.any fun u => !ends u && ((glit ':' u).any fun u₁ => !(val u₁).isEmpty),
          keysE.isEmpty]
        let r := P1009B.side i s + (if mem then 0 else 4)
        t := t.modify r fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        for (b, k) in fs.zip (List.range cols) do
          if b && k ≥ 1 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

def main (args : List String) : IO Unit := do
  let pop := P1009B.popOf (args.getD 1 "0").toNat! (args.headD "directed")
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => sideRow x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 8 (List.replicate cols 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate cols "")
  IO.println s!"sides {args} {pop.length}"
  let names := ["node", "first key", "next key", "other"]
  for (x, k) in r.zip (List.range 8) do
    IO.println s!"  {if k < 4 then "member" else "non-member"} {names.getD (k % 4) ""}: {x}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1009C
