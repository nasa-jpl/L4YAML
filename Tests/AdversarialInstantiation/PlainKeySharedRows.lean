module

public import Tests.AdversarialInstantiation.PlainSideRows
public meta import Tests.AdversarialInstantiation.PlainSideRows

/-! Item 1015: rows of `PlainSides.KeyStop`, `KeySaved`, `LevelsCut`, `KeysKept`, `Behind` as stated, at the bare
`plain` steps outside flow, on and off the cursor twin; and of `PlainSides.ValStart`, which names no step, at every
position of an input.  A search over the grammar's mirror; not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1015R
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Proofs.StepFacts (cutLevels)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation

/-- `PlainSides.colonEnd` -/
def ends (r : List Char) : Bool := r.head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

def cols : Nat := 12
def groups : Nat := 5

/-- rows `[node, first key, next key, other, off the twin]`, members then non-members: the bare `plain` steps outside
flow, the first four from a state on the cursor twin by `P1009B.side`.  Columns: 0 steps; 1 an implicit key at the
content character ends at a `:`; 2 one with a blank, a break or the end behind it (`KeyStop` asked); 3 `KeyStop`
false; 4 `KeySaved` false; 5 `KeySaved` false at a `:` of column 2; 6 `LevelsCut` false; 7 `KeysKept` false;
8 `Behind` false; 9 the content character is `-`, `?` or `:`; 10 the scalar behind spans a line break; 11 column 4
and not column 10. -/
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
        let saved := keyOk s' && s'.simpleKey.pos.col == q.col
        let multi := s'.line != s.line && (q.chars.take (q.chars.length - e.chars.length)).any fun c => c == '\n' || c == '\r'
        let fs := [true, !keys.isEmpty, !keysE.isEmpty,
          keysE.any fun u => !(gopt sSepInLine e).contains u,
          !keys.isEmpty && !saved, !keysE.isEmpty && !saved,
          levelsOf s' != cutLevels q.col (levelsOf s),
          (levelsOf s').any fun l => explicitOpen i s' l.width != explicitOpen i s l.width,
          s'.flowLevel != 0 || !(propsOf s').isEmpty || (match parkOf s' with | .finished => false | _ => true),
          q.chars.head?.any fun c => c == '-' || c == '?' || c == ':',
          multi, !keys.isEmpty && !saved && !multi]
        let r := (if P868B.cursorB i s then P1009B.side i s else 4) + (if mem then 0 else groups)
        t := t.modify r fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        for (b, k) in fs.zip (List.range cols) do
          if b && k ≥ 1 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- every position of `i` with its column -/
def positions (i : String) : List SurfPos := Id.run do
  let mut out : List SurfPos := []
  let mut col := 0
  let mut l := i.toList
  for _ in [0:i.length + 1] do
    out := out ++ [⟨l, col⟩]
    col := if l.head?.any fun c => c == '\n' || c == '\r' then 0 else col + 1
    l := l.tail
  return out

/-- `ValStart`: rows `[column 0, column > 0]`, members then non-members, the positions of the inputs and `k` up to
the input's length.  Columns: 0 pairs `(k, position)`; 1 `Val k` reads from it; 2 it does and none of a blank, a
break or the end is there (`ValStart` false); 3 column 2 and a `:` stands in front of the position. -/
def valRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 4 (Array.replicate 4 0)
  let mut w : Array String := Array.replicate 4 ""
  for i in rows do
    let mem := !(traces i).isEmpty
    let ps := positions i
    for (p, j) in ps.zip (List.range ps.length) do
      for k in List.range (i.length + 1) do
        let rd := !(talt (tBlockNode (k + 1) .blockOut) (lift sSLComments) p).isEmpty
        let bad := rd && !ends p.chars
        let fs := [true, rd, bad, bad && j ≥ 1 && (i.toList.drop (j - 1)).head? == some ':']
        let r := (if p.col == 0 then 0 else 1) + (if mem then 0 else 2)
        t := t.modify r fun c => c.zipWith (fun c (b : Bool) => c + b.toNat) fs.toArray
        for (b, k) in fs.zip (List.range 4) do
          if b && k ≥ 1 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- inputs this item adds: a key whose scalar runs on, the same on a later line, behind a level, a leading indicator -/
def directed : List String := ["a:b\nc", "a:b", "a:b\n c", "a:\nb", "a: b\nc", "- a:b\n  c", "k:\n  a:b\n  c", "a\nb: c",
  "a:b\nc: d", "-a", "?a", ":a", "-a: b", "a:", "a: ", "a:\n", "a :b", "a\tb", "b", "#", "a: #", "\nb", "- a\n- b", "k: v\nj: w"]

def popOf (k : Nat) : String → List String
  | "new" => directed.drop k
  | x => P1009B.popOf k x

def main (args : List String) : IO Unit := do
  let pop := popOf (args.getD 2 "0").toNat! (args.getD 1 "new")
  let isVal := args.head? == some "val"
  let (n, c) := if isVal then (4, 4) else (2 * groups, cols)
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => if isVal then valRow x else stepRow x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate n (List.replicate c 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate c "")
  IO.println s!"keyshared {args} {pop.length}"
  let names := if isVal then ["column 0", "column > 0"] else ["node", "first key", "next key", "other", "off the twin"]
  for (x, k) in r.zip (List.range n) do
    IO.println s!"  {if k < n / 2 then "member" else "non-member"} {names.getD (k % (n / 2)) ""}: {x}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1015R
