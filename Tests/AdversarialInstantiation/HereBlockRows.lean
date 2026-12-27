module

public import Tests.AdversarialInstantiation.OwedLeafCensus
public meta import Tests.AdversarialInstantiation.OwedLeafCensus

/-!
# Item 1001 — the block side of five `here` leaves, rowed before any proof

Rows only.  Each step of the arms `-`, `?`, a block scalar, `]` and `}` is filed by its side (`?` and the scalar by
the flow level in front, the closers by the flow level behind) and by the class of the state in front (`P941.cls`).
`Cursor` is read by `P868B.cursorB`, a trace's existence by `Tests.TraceEnum.traces`: searches over the grammar's
mirror, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1001
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.Serialization.TraceOf (skipSep)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open Tests.AdversarialInstantiation.P930 (steps)

def arms : List Arm := [.blockEntry, .key, .blockScalar, .seqEnd, .mapEnd]

/-- the block side: outside flow in front, or, at a closer, outside flow behind -/
def blockSide (a : Arm) (s s' : ScannerState) : Bool :=
  if a == .seqEnd || a == .mapEnd then s'.flowLevel == 0 else s.flowLevel == 0

/-- the levels behind a `-` or a block `?` at column `k` (`isSeq` its kind): its level over the levels in front cut at
`k`, the top one of the same kind and column replaced; behind a `?` a sequence at `k` is closed -/
def levelsInd (isSeq : Bool) (k : Nat) (ls : List FrameLevel) : List FrameLevel :=
  let c := cutLevels k ls
  let c := if !isSeq then (match c with | l :: r => if l.isSeq && l.width == k then r else c | [] => c) else c
  let r := match c with | l :: r => if l.isSeq == isSeq && l.width == k then r else c | [] => c
  { width := k, isSeq := isSeq, pend := false } :: r

/-- the scanner's facts of the step: at `-`/`?` no property and the indicator's park behind, `levelsInd`, the `?` states
kept but at a `?`'s own column; at a scalar and a closer no property, a finished node behind, the levels cut (a scalar)
or kept (a closer), the `?` states kept -/
def facts (i : String) (a : Arm) (s s' : ScannerState) : Bool :=
  let q := skipSep (surf i s)
  let ws := (levelsOf s).map (·.width)
  let keep := fun (ws : List Nat) => ws.all fun w => explicitOpen i s' w == explicitOpen i s w
  (propsOf s').isEmpty && s'.flowLevel == 0 && match a with
  | .blockEntry => parkOf s' == .blockEntry && levelsOf s' == levelsInd true q.col (levelsOf s) && keep ws
  | .key => parkOf s' == .key && levelsOf s' == levelsInd false q.col (levelsOf s) && explicitOpen i s' q.col &&
      keep (ws.filter (· != q.col))
  | .blockScalar => parkOf s' == .finished && levelsOf s' == cutLevels q.col (levelsOf s) && keep ws
  | _ => parkOf s' == .finished && levelsOf s' == levelsOf s && keep ws

/-- Per arm (row) and side and class (cell `6 * (block side ? 0 : 1) + cls`): 0 member steps from a state on the cursor
twin; 1 the cursor twin false behind; 2 non-member steps from a state on the cursor twin; 3 the cursor twin false
behind; 4 `facts` false (block side). -/
def table (rows : List String) : List (List (List Nat)) := Id.run do
  let mut t : Array (Array (Array Nat)) := Array.replicate 5 (Array.replicate 12 (Array.replicate 5 0))
  for i in rows do
    let mem := !(Tests.TraceEnum.traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let some a := armOf s then
        if let some k := arms.idxOf? a then
          if P868B.cursorB i s then
            let b := blockSide a s s'
            let c := (if b then 0 else 6) + P941.cls s
            let lost := !P868B.cursorB i s'
            t := t.modify k (·.modify c fun r =>
              let r := if mem then (r.modify 0 (· + 1)).modify 1 (· + lost.toNat)
                else (r.modify 2 (· + 1)).modify 3 (· + lost.toNat)
              r.modify 4 (· + (b && !facts i a s s').toNat))
  return t.toList.map fun r => r.toList.map (·.toList)

/-- one side of one arm, summed over the classes -/
def side (t : List (List (List Nat))) (k : Nat) (block : Bool) : List Nat :=
  ((((t.getD k []).drop (if block then 0 else 6)).take 6)).foldl (fun a r => a.zipWith (· + ·) r) [0, 0, 0, 0, 0]

/-- Directed at `-` and `?`: levels opened, resumed, dedented over several, a sequence at its mapping's column, compact
nesting, an explicit value, every document park, behind properties on earlier lines, a byte-order mark, CRLF, comments;
and non-members beside them. -/
def directedInd : List String :=
  (["-", "?"].flatMap fun d => ["", " a", "\n", "\n  a", " # c\n  a", " - b", " ? b", " &x b", " |\n   b", " [b]"].flatMap fun t =>
    ["", "\uFEFF", "# c\n", "--- # c\n", "a\n...\n", "%FOO\n---\n", "&x\n", "&x !t\n", "- ", "- - ", "? ", "? a\n: ", "k:\n", "k:\n  ",
     "k: &x\n", "k: &x\n  ", "- &x\n  ", "? &x\n  ", "- a\n", "- - a\n  ", "- - a\n", "- k:\n    - a\n  ", "- k:\n  - a\n  ", "- k:\n  - a\n",
     "k:\n- a\n", "k: a\n", "? a\n", "? - a\n", "? k:\n  - a\n", "- |\n   a\n", "k: |\n a\n", "[a]\n", "- [a]\n", "- \"a\"\n", "-\ta\n", "k: ",
     "&x ", "--- ", "- k: a\n", "- ? a\n  : b\n  ", "k:\r\n", "- a\n# c\n"].map fun f => f ++ d ++ t)

/-- Directed at a block scalar: header forms, bodies, parks, properties, what follows. -/
def directedScalar : List String :=
  ["|", ">", "|-", ">+", "|2", "|1-", "| # c"].flatMap fun h =>
    ["", "\n", "\n  a", "\n  a\n", "\n\n  a\n\n", "\n   a\n  b\n", "\n a\n# c\n", "\na\n"].flatMap fun b =>
      ["", "--- ", "a\n...\n", "- ", "? ", "k: ", "k:\n  ", "&x ", "--- &x ", "a\n...\n!t ", "- &x ", "k: &x\n  ", "- - ", "? a\n: ", "k:\n- "].flatMap
        fun f => ["", "- c\n", "k: c\n", "...\n", "? c\n"].map fun t => f ++ h ++ b ++ t

/-- Directed at a closer: as a node and as a key, on one line and over several, empty, nested, glued and spaced `:`. -/
def directedClose : List String :=
  [("[", "]"), ("{", "}")].flatMap fun (o, c) =>
    ["", "a", "a, ", " a ", "\n a", "a\n ", "[b]", "[b\n ]", "{b: c}", "? a", "a: b", "\"q\": b", "a # c\n "].flatMap fun b =>
      ["", "- ", "k: ", "? ", "k:\n  ", "&x ", "- &x\n  ", "--- ", "k: a\n", "[", "{a: "].flatMap fun f =>
        ["", "\n", ": v", " : v", ":", ":v", "\n: v", " # c\n", "#c", "]", "}", " x", "\n- d\n", "\nk: d\n"].map fun t => f ++ o ++ b ++ c ++ t

end Tests.AdversarialInstantiation.P1001
