module

public import Tests.AdversarialInstantiation.PlainPieceRows
public meta import Tests.AdversarialInstantiation.PlainPieceRows

/-! Item 1023, second pricing: `Hd CP`, the hypothesis of `PlainSidesCorrected.cursor_plain_sidesR` that the bare
walk's five sides do not list.  Bare `plain` steps by their content character: what of `CP` fails there, where the
cursor's reading goes (`P868B.cursorB`, `P1009B.side`, searches over the grammar's mirror, none proved against its
`Prop`), and `PlainP`, `CP` less its four exclusions.  Nothing is proved here. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1023H
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (adOf ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1023R (plainAtB cpB)
open Tests.AdversarialInstantiation

/-- `OwedHereBlock.CP` less its four exclusions `-` `.` `?` `:`: a flow node's first character, no property, no
byte order mark, no `%`. -/
def PlainP (ch : Char) (r : List Char) : Prop := FlowP ch r ∧ ¬ PropP ch r ∧ ch ≠ '\uFEFF' ∧ ch ≠ '%'
instance (ch : Char) (r : List Char) : Decidable (FlowP ch r) := by unfold FlowP; exact inferInstance
instance (ch : Char) (r : List Char) : Decidable (PropP ch r) := by unfold PropP; exact inferInstance
instance (ch : Char) (r : List Char) : Decidable (PlainP ch r) := by unfold PlainP; exact inferInstance
/-- the statement that would stand where `Hd CP` does -/
def PlainHead (i : String) (s : ScannerState) : Prop := Hd PlainP (skipSep (surf i s))
/-- the twin of `Hd PlainP`, tied both ways by `P1023T.hd_iff` -/
def hdB (q : SurfPos) : Bool := match q.chars with | c :: r => decide (PlainP c r) | [] => false
def flowPB (q : SurfPos) : Bool := match q.chars with | c :: r => decide (FlowP c r) | [] => false
def propPB (q : SurfPos) : Bool := match q.chars with | c :: r => decide (PropP c r) | [] => false

/-- what may follow a document marker: the twin of `isMarkerFollower` (`P1023T.follow_iff`) -/
def followB : List Char → Bool
  | [] => true
  | c :: _ => c == ' ' || c == '\t' || c == '\n' || c == '\r'
/-- a document marker at the left margin: the twin of the library's `SCForbidden`, tied both ways by
`P1023T.mark_iff` -/
def markB : SurfPos → Bool
  | ⟨'-' :: '-' :: '-' :: r, 0⟩ => followB r
  | ⟨'.' :: '.' :: '.' :: r, 0⟩ => followB r
  | _ => false
/-- the left-margin fact `PlainP` does not say: no document marker where the node's text starts -/
def MarkerFree (i : String) (s : ScannerState) : Prop := ¬ SCForbidden (skipSep (surf i s))
/-- **`PlainHead` as a conclusion of the plain arm** (stated here, proved by `P1029P.plainHeadAt`; no step, no `flowLevel`, no property
hypothesis): a preprocessed state of a prefix that the plain arm takes somewhere starts at a `PlainP` character. -/
def PlainHeadAt (i : String) : Prop := ∀ s p c s', ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → PlainHead i s
/-- **No document marker in front of the plain arm** (stated here, proved by `P1029P.markerFreeAt`). -/
def MarkerFreeAt (i : String) : Prop := ∀ s p c s', ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → MarkerFree i s
/-- the plain arm takes `p` at `c` to some state: tied both ways to `∃ s', Arm.plain.At p c s'` by `P1023T.arm_iff` -/
def armB (p : ScannerState) (c : Char) : Bool :=
  (match scanNextToken_dispatchStructural p c with | .ok none => true | _ => false) &&
  decide (c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'') &&
  (match scanNextToken_dispatchContent (adOf p) c with | .ok _ => true | .error _ => false)

def heads : List Char := ['-', ':', '?', '.', '%', '\uFEFF']
/-- the class of a content character: its index in `heads`; 6 another one `CP` excludes (none: `cpB` names these
six); 7 one `CP` admits -/
def cls (c : Char) : Nat := if cpB c then 7 else (heads.idxOf? c).getD 6
def nCls : Nat := 8
def names : List String := ["0 bare plain steps", "1 the content character is not the preprocessed one",
  "2 FlowP false", "3 PropP true", "4 PlainHead false", "5 on the cursor twin in front",
  "6 cursor, park finished", "7 cursor, park value / blockEntry / key", "8 cursor, another park",
  "9 cursor, side 0: a flow node and its comments", "10 cursor, side 1: first key", "11 cursor, side 2: a stop in front",
  "12 cursor, side 3: none of the three", "13 cursor in front, the twin false behind the step",
  "14 off the twin in front, on it behind", "15 at a document marker"]
def nCols : Nat := 16

/-- rows: the class of the content character, members then non-members; columns `names` -/
def row (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate (2 * nCls) (Array.replicate nCols 0)
  let mut w : Array String := Array.replicate nCols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        if s.flowLevel == 0 && (propsOf s).isEmpty && plainAtB p c then
          let q := skipSep (surf i s)
          let cur := P868B.cursorB i s
          let side := if cur then P1009B.side i s else 4
          let pk := parkOf s
          let vbk := pk == .value || pk == .blockEntry || pk == .key
          let cur' := P868B.cursorB i s'
          let fs := [true, q.chars.head? != some c, !flowPB q, propPB q, !hdB q, cur,
            cur && pk == .finished, cur && vbk, cur && pk != .finished && !vbk,
            side == 0, side == 1, side == 2, side == 3, cur && !cur', !cur && cur', markB q]
          t := t.modify (cls c + (if mem then 0 else nCls)) fun x => x.zipWith (fun n (b : Bool) => n + b.toNat) fs.toArray
          if !cpB c then
            for (b, k) in fs.zip (List.range nCols) do
              if b && k ≥ 1 && mem && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- `[bare steps that are not plain, `PlainHead` true there, states with no step behind, preprocessing lands on a
character there, `PlainHead` true there]`: the statement is asked at a `plain` step only -/
def otherRow (rows : List String) : List Nat := rows.foldl (fun acc i => Id.run do
  let mut a := acc
  for (s, _) in (steps i).1 do
    if let .ok (some (p, c)) := scanNextToken_preprocess s then
      if s.flowLevel == 0 && (propsOf s).isEmpty && !plainAtB p c then
        a := List.zipWith (· + ·) a [1, (hdB (skipSep (surf i s))).toNat, 0, 0, 0]
  let s := (steps i).2
  match scanNextToken_preprocess s with
  | .ok (some _) => List.zipWith (· + ·) a [0, 0, 1, 1, (hdB (skipSep (surf i s))).toNat]
  | _ => List.zipWith (· + ·) a [0, 0, 1, 0, 0]) [0, 0, 0, 0, 0]

/-- `ColFloor.Behind` (the exact constant, `ScanBundle.cf`'s `key` field) and `KeysBehindCursor`'s first conjunct
(`ScanBundle.kbc`) at the state behind a bare plain step, against what `KeySavedE` asks.  Members then non-members:
bare plain steps; a key possible behind; `Behind` false; the offset bound false; `Behind` true and the saved line is
not the cursor's; `Behind` true and the saved column is not the preprocessed one's (`<` the cursor's) -/
def behindRow (rows : List String) : List Nat := rows.foldl (fun acc i => Id.run do
  let mut a := acc
  let mem := !(traces i).isEmpty
  for (s, s') in (steps i).1 do
    if let .ok (some (p, c)) := scanNextToken_preprocess s then
      if s.flowLevel == 0 && (propsOf s).isEmpty && plainAtB p c then
        let k := s'.simpleKey.possible
        let b : Bool := @decide (L4YAML.Proofs.ColFloor.Behind s'.simpleKey.pos s')
          (by unfold L4YAML.Proofs.ColFloor.Behind; exact inferInstance)
        let fs := [true, k, k && !b, k && !decide (s'.simpleKey.pos.offset < s'.offset),
          k && b && s'.simpleKey.pos.line != s'.line, k && b && s'.simpleKey.pos.col != p.col &&
            decide (s'.simpleKey.pos.col < s'.col)]
        let v := fs.map (·.toNat)
        a := List.zipWith (· + ·) a (if mem then v ++ List.replicate 6 0 else List.replicate 6 0 ++ v)
  return a) (List.replicate 12 0)

def clsNames : List String := ["`-`", "`:`", "`?`", "`.`", "`%`", "BOM", "other excluded", "CP admits"]

def atNames : List String := ["0 states the plain arm takes (`armB`)", "1 `PlainHead` false there", "2 a document marker there",
  "3 of 0: the scanner's step is the plain arm's (`plainAtB`)", "4 `PlainHead` false there", "5 a document marker there",
  "6 of 0: no step behind (a last state)", "7 `PlainHead` false there", "8 of 0: a step behind that is not `plainAtB`",
  "9 `PlainHead` false there", "10 `plainAtB` and not `armB`"]
def nAt : Nat := 11
def ctxNames : List String := ["member bare", "member prop", "member flow", "non-member bare", "non-member prop", "non-member flow"]

/-- `PlainHeadAt` and `MarkerFreeAt` at every state of the scan, the last one included: rows `ctxNames` (bare: block
context and no property in front; prop: block context behind a property; flow), columns `atNames`; the shortest
input per column -/
def atRow (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 6 (Array.replicate nAt 0)
  let mut w : Array String := Array.replicate nAt ""
  for i in rows do
    let mem := !(traces i).isEmpty
    let st := steps i
    for (s, step) in st.1.map (fun (s, _) => (s, true)) ++ [(st.2, false)] do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        let a := armB p c
        let pa := step && plainAtB p c
        if a || pa then
          let q := skipSep (surf i s)
          let nh := !hdB q
          let mk := markB q
          let fs := [a, a && nh, a && mk, a && pa, a && pa && nh, a && pa && mk, a && !step, a && !step && nh,
            a && step && !pa, a && step && !pa && nh, pa && !a]
          let ctx := (if s.flowLevel != 0 then 2 else if (propsOf s).isEmpty then 0 else 1) + (if mem then 0 else 3)
          t := t.modify ctx fun x => x.zipWith (fun n (b : Bool) => n + b.toNat) fs.toArray
          for (b, k) in fs.zip (List.range nAt) do
            if b && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- `plainheadsweep POP K POP K …`: one table per population, in one process -/
def main (args : List String) : IO Unit := do
  for j in List.range (args.length / 2) do
    let pop := P1015R.popOf (args.getD (2 * j + 1) "0").toNat! (args.getD (2 * j) "new")
    let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => (row x, otherRow x)).map (·.get)
    let bh := (((P941.parts pop 64).map fun x => Task.spawn fun _ => behindRow x).map (·.get)).foldl (List.zipWith (· + ·)) (List.replicate 12 0)
    IO.println s!"plainheads behind {bh}"
    let r := (rs.map (·.1.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate (2 * nCls) (List.replicate nCols 0))
    let w := (rs.map (·.1.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
      (List.replicate nCols "")
    let o := (rs.map (·.2)).foldl (List.zipWith (· + ·)) [0, 0, 0, 0, 0]
    IO.println s!"plainheads {(args.drop (2 * j)).take 2} {pop.length} inputs, at {← IO.monoMsNow} ms; not plain / last states {o}"
    for (x, k) in r.zip (List.range (2 * nCls)) do
      IO.println s!"  {if k < nCls then "member" else "non-member"} {clsNames.getD (k % nCls) ""}: {x}"
    IO.println s!"  shortest member witnesses where `CP` fails {(names.zip w).filter (·.2 != "")}"
    let ar := (P941.parts pop 64).map (fun x => Task.spawn fun _ => atRow x) |>.map (·.get)
    let at_ := (ar.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 6 (List.replicate nAt 0))
    let aw := (ar.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
      (List.replicate nAt "")
    for (x, k) in at_.zip ctxNames do
      IO.println s!"  at {k}: {x}"
    IO.println s!"  shortest witnesses per column {(atNames.zip aw).filter (·.2 != "")}"
end Tests.AdversarialInstantiation.P1023H
