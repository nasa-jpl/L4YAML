module

public import Tests.AdversarialInstantiation.PlainWalkRows
public meta import Tests.AdversarialInstantiation.PlainWalkRows

/-! Item 1009 (b): `hBl` of `cursor_node_stop_tail` with `Done`'s third alternative as its conclusion,

    ∀ m₀ m, GOpt SSeparateInLine m₀ e → SSLComments m₀ m →
      SSLComments e m ∨ (m₀ ≠ e ∧ RSeq SCNbCommentText (RSeq SBComment (GStar SLComment)) e m)

with `e := surf i s'`, at the `plain` steps from a state on the cursor twin, per side of item 1009 (a).  A search over
the grammar's mirror; not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1009B
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation.P970 (pinned)
open Tests.AdversarialInstantiation

/-- every position a run of blanks in front of `e` starts at, `e` first: all `m₀` with `GOpt SSeparateInLine m₀ e` -/
def blanksBefore (i : String) (e : SurfPos) : List SurfPos := Id.run do
  let pre := (i.toList.take (i.toList.length - e.chars.length)).reverse
  let mut out := [e]
  let mut m := e
  for c in pre do
    if (c == ' ' || c == '\t') && m.col > 0 then
      m := ⟨c :: m.chars, m.col - 1⟩
      out := out ++ [m]
    else break
  return out.filter fun m₀ => (gopt sSepInLine m₀).contains e

/-- the side of a step outside flow: 0 a cursor reading ends at a flow node with comments, 1 the plain is the first
key of a mapping the head opens (at its own column or the saved key's), 2 the head stops in front of the plain,
3 none of them -/
def side (i : String) (s : ScannerState) : Nat :=
  let q := skipSep (surf i s)
  let done := fun (m : SurfPos) =>
    (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any fun (fin, _) => fin.chars.isEmpty
  let rd := ((List.range (i.length + 2)).flatMap fun n => (tFlowNode n .flowOut q).flatMap fun (m₀, _) =>
    sSLComments m₀).eraseDups
  let cur := (((P868B.head i s (surf i s)).map (·.1)).eraseDups).filter done
  let keyEnds := (tImplicitKey q).flatMap fun (u, _) =>
    if u.chars.head? == some ':' then [q.col, s.simpleKey.pos.col].eraseDups.flatMap fun k =>
      (tseq (lift (glit ':')) (tseq (P868B.val k) (tCompactMapTail k)) u).map (·.1)
    else []
  if cur.any rd.contains then 0 else if cur.any keyEnds.contains then 1 else if cur.any (skipSep · == q) then 2 else 3

/-- item 972's comment population and its five populations, copied: its module has a root `main` and cannot be imported -/
def comments : List String := ["a #c", "a #c\n", "a  #c", "a\t#c\nb", "a #c\n#d\n", "a # c\n# d\nb: e", "- a #c\n- b",
  "k: a #c\nj: b", "a #", "a #\n", "a\n#c", "a \n#c\n", "a\n #c\nb", "a #c\n b", "- a #c\n  b", "? a #c\n: b",
  "k:\n  a #c\n", "a  \n", "a \n \n", "a #c\n...\n", "a #c\n---\nb", "--- a #c\n", "a\n b #c\n", "a #c #d", "a#c",
  "a #c\r\nb", "&x a #c", "&x  a  #c\n", "- &x a #c\n- b", "&x\na #c", "!t a #c\n", "k: &x a #c\nj: b",
  "a\n...", "a\n... ", "a\n...b", "a\n---", "a\n--- b", "a\n---b", "a\n -- -", "- a\n...\n", "k: a\n---\n",
  "- a\nb", "k: a\nb", "- - a\n b", "k:\n  j: a\n b", "- a\n- b\nc"]
/-- populations; every one depends on `k`, so that none is built at start-up -/
def popOf (k : Nat) : String → List String
  | "w" => P941.sweep k | "comments" => comments.drop k
  | "prop" => (P953.propPop (if k == 0 then Arm.plain else Arm.anchor)) | "directed" => ((comments ++ pinned).drop k).eraseDups
  | _ => (comments.drop k).take 1
def cols : Nat := 8
def groups : Nat := 10

/-- rows: `front 0` by side (4), `front 1` by side (4), flow, flowKey; members then non-members.  Columns: 0 steps;
1 a pair `(m₀, m)` exists; 2 one with `m₀ ≠ e`; 3 the old `hBl` false at a pair; 4 of them, no `#` in the input;
5 of them, no `#` at the scanner's stop; 6 the restated `hBl` false at a pair; 7 `Done blank e m` false at a pair,
`blank` read off the state behind. -/
def blankRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate (2 * groups) (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if P868B.cursorB i s && armOf s == some Arm.plain then
        let e := surf i s'
        let f := front s
        let g := if f == 0 then side i s else if f == 1 then 4 + side i s else 6 + f
        let pairs := (blanksBefore i e).flatMap fun m₀ => (sSLComments m₀).map fun m => (m₀, m)
        let text := fun (m : SurfPos) => (gseq sCommentText (gseq sBComment (gstar sLComment)) e).contains m
        let old := pairs.any fun x => !(sSLComments e).contains x.2
        let blank := (charBefore i s'.offset).any fun c => c == ' ' || c == '\t'
        let fs := [true, !pairs.isEmpty, pairs.any fun x => x.1 != e, old, old && !i.contains '#',
          old && e.chars.head? != some '#',
          pairs.any fun x => !((sSLComments e).contains x.2 || (x.1 != e && text x.2)),
          pairs.any fun x => !((P868B.done blank e).map (·.1)).contains x.2]
        t := t.modify (g + (if mem then 0 else groups)) fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        for (b, k) in fs.zip (List.range cols) do
          if b && k ≥ 3 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

def main (args : List String) : IO Unit := do
  let pop := popOf (args.getD 1 "0").toNat! (args.headD "directed")
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => blankRow x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate (2 * groups) (List.replicate cols 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate cols "")
  IO.println s!"blank {args} {pop.length}"
  let names := ["bare node", "bare first key", "bare next key", "bare other", "prop node", "prop first key",
    "prop next key", "prop other", "flow", "flowKey"]
  for (x, k) in r.zip (List.range (2 * groups)) do
    IO.println s!"  {if k < groups then "member" else "non-member"} {names.getD (k % groups) ""}: {x}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1009B
