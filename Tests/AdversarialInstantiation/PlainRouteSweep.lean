import Tests.AdversarialInstantiation.PlainWalkRows
/-! Item 972: rows for the two holes of `cursor_node_stop_tail`.  A search over the grammar's mirror; not a gate. -/
namespace P972
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation.P970 (gap marker pinned)
open Tests.AdversarialInstantiation

/-- `SForbiddenFree a b` by its text: no line start strictly inside the span begins `---`/`...` with a follower -/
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

def comments : List String := ["a #c", "a #c\n", "a  #c", "a\t#c\nb", "a #c\n#d\n", "a # c\n# d\nb: e", "- a #c\n- b",
  "k: a #c\nj: b", "a #", "a #\n", "a\n#c", "a \n#c\n", "a\n #c\nb", "a #c\n b", "- a #c\n  b", "? a #c\n: b",
  "k:\n  a #c\n", "a  \n", "a \n \n", "a #c\n...\n", "a #c\n---\nb", "--- a #c\n", "a\n b #c\n", "a #c #d", "a#c",
  "a #c\r\nb", "&x a #c", "&x  a  #c\n", "- &x a #c\n- b", "&x\na #c", "!t a #c\n", "k: &x a #c\nj: b",
  "a\n...", "a\n... ", "a\n...b", "a\n---", "a\n--- b", "a\n---b", "a\n -- -", "- a\n...\n", "k: a\n---\n",
  "- a\nb", "k: a\nb", "- - a\n b", "k:\n  j: a\n b", "- a\n- b\nc"]

/-- rows `[bare members, prop members, bare non-members, prop non-members]`; columns: 0 steps; 1 a reading the tail
completes exists; 2 `hBl` false at a reading where route A's premises hold; 3 the same with `Done`'s comment text
behind a blank allowed; 4 the same and `m₀ = e` allowed only; 5 some tail-completing reading has `n < n₀`;
6 every tail-completing reading has `n < n₀`; 7 some tail-completing reading is not `SForbiddenFree` (text);
8 the same by the three-character twin; 9 every tail-completing reading is not free (text) -/
def holeRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 4 (Array.replicate 10 0)
  let mut w : Array String := Array.replicate 10 ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if front s < 2 && P868B.cursorB i s && armOf s == some Arm.plain then
        let q := skipSep (surf i s)
        let e := surf i s'
        let n0 := if (levelsOf s).isEmpty then 0 else topWidth s + 1
        let rd := (List.range (i.length + 2)).flatMap fun n => (tFlowNode n .flowOut q).flatMap fun (m₀, _) =>
          (sSLComments m₀).map fun m => (n, m₀, m)
        let ends := ((rd.map (·.2.2)).eraseDups).filter fun m =>
          (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any fun (fin, _) => fin.chars.isEmpty
        let tc := rd.filter fun x => ends.contains x.2.2
        let ok := tc.filter fun x => freeT q x.2.1 && x.1 ≥ n0 && (gopt sSepInLine x.2.1).contains e
        let text := fun (m : SurfPos) => (gseq sCommentText (gseq sBComment (gstar sLComment)) e).contains m
        let fs := [true, !tc.isEmpty,
          ok.any fun x => !(sSLComments e).contains x.2.2,
          ok.any fun x => !((sSLComments e).contains x.2.2 || (x.2.1 != e && text x.2.2)),
          ok.any fun x => x.2.1 != e && !(sSLComments e).contains x.2.2,
          tc.any fun x => x.1 < n0, !tc.isEmpty && tc.all fun x => x.1 < n0,
          tc.any fun x => !freeT q x.2.1, tc.any fun x => marker (gap q x.2.1) (q.col == 0),
          !tc.isEmpty && tc.all fun x => !freeT q x.2.1]
        let r := front s + (if mem then 0 else 2)
        t := t.modify r fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        for (b, k) in fs.zip (List.range 10) do
          if b && k ≥ 2 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- populations; every one depends on `k`, so that none is built at start-up -/
def popOf (k : Nat) : String → List String
  | "w" => P941.sweep k | "comments" => comments.drop k
  | "prop" => (P953.propPop (if k == 0 then Arm.plain else Arm.anchor)) | "directed" => ((comments ++ pinned).drop k).eraseDups
  | _ => (comments.drop k).take 1

def main (args : List String) : IO Unit := do
  let pop := popOf (args.getD 1 "0").toNat! (args.headD "directed")
  let rs := ((P941.parts pop 64).map fun p => Task.spawn fun _ => holeRow p).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 4 (List.replicate 10 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate 10 "")
  IO.println s!"holes {args} {pop.length}"
  for x in r do IO.println s!"  {x}"
  IO.println s!"  witnesses {w.map String.quote}"
end P972
def main := P972.main
