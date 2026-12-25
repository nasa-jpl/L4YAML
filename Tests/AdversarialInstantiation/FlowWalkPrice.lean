module

public import Tests.AdversarialInstantiation
public meta import Tests.AdversarialInstantiation

/-!
# Item 934 — `FlowWalk` and the three open goals it is derived from, each by its text

Rows only, nothing proved.  `Tests/Guards/Proofs/FlowWalkPrice.lean` derives `FlowWalk` from `WholeOpens`, `PartOpens` and
`CloseClash`.  Each is read here at the states of a scan whose separations end at a quote, member or not.  `Cursor` is read by
`P868B.cursorB`, the readings by the grammar mirror's searches (`Tests.TraceEnum`, `P868B`), `Opens` by `P932.opens`
(indentations up to the column + 3): NONE IS PROVED EQUAL TO ITS `Prop`.  The universals over `n`, `c`, `top` are taken at
0, `floor s` and `floor s + 2`, the six contexts and both kinds.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P934
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.TraceEnum
open L4YAML.Tests.Guards.OwedStatement (propsOf surf realToks finished flowStart)
open L4YAML.Proofs.Serialization.TraceOf (skipSep)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)

/-- `QuoteReadingAt.atOpen`, the same text -/
def atOpen (s : ScannerState) : Bool := (realToks s).head?.any fun t =>
  t.val == .flowSequenceStart || t.val == .flowMappingStart || t.val == .flowEntry
/-- the last real token: 0 `[`, 1 `{`, 2 `,`, 3 `:`, 4 `?`, 5 a property, 6 a finished node, 7 another or none -/
def cls (s : ScannerState) : Nat := match (realToks s).head?.map (·.val) with
  | some v => if v == .flowSequenceStart then 0 else if v == .flowMappingStart then 1 else if v == .flowEntry then 2
    else if v == .value then 3 else if v == .key then 4 else if v.isNodeProperty then 5 else if finished v then 6 else 7
  | none => 7
/-- hypotheses hold, refuters -/
abbrev Cell := Nat × Nat
def Cell.add (t : Cell) (ok : Bool) : Cell := (t.1 + 1, t.2 + (!ok).toNat)
structure Tally where
  /-- `FlowWalk` where the twin holds, by the last token's class; where it does not; where it holds, read at `floor s + 1` -/
  walk : List Cell := List.replicate 8 (0, 0)
  loose : Cell := (0, 0)
  sharp : Cell := (0, 0)
  /-- the twin's landings: two collections open or more, a block level open, a property in front, behind a line break inside
  the collection, the innermost a mapping, a reading of the open collections as a key (`flowKey`), as a node (`flowIn`) -/
  feat : List Nat := List.replicate 7 0
  /-- `WholeOpens` in a sequence and in a mapping; `PartOpens` by class; `CloseClash`; `entry_whole`; `inner_opens` -/
  whole : List Cell := [(0, 0), (0, 0)]
  part : List Cell := List.replicate 8 (0, 0)
  close : Cell := (0, 0)
  ew : Cell := (0, 0)
  inner : Cell := (0, 0)
  /-- flow states with a closed-with-no-entry reading and no quote; quotes in flow with none -/
  closeOff : Nat × Nat := (0, 0)
  /-- off the hypotheses: a whole entry read where no quote stands, an entry read with no rest of the collection behind it -/
  wholeOff : Cell := (0, 0)
  partOff : Cell := (0, 0)
  /-- a quote behind a flow `?`: landings, in a member, the twin, a member without the twin, the twin at a non-member, the
  twin without the reading; then the twin in front of the quote's step and lost behind it, and those in a member -/
  quest : List Nat := List.replicate 8 0
  /-- by class: the twin in front of a quote's step inside flow, lost behind it -/
  lost : List Cell := List.replicate 8 (0, 0)
deriving Repr, BEq
def bumps (l : List Nat) (bs : List Bool) : List Nat := bs.zipIdx.foldl (fun l (b, j) => l.modify j (· + b.toNat)) l
def step (t : Tally) (i : String) : Tally := Id.run do
  let mut t := t
  let st := P868.states i
  for (s, nx) in st.zip (st.drop 1 |>.map some) ++ (st.getLast?.map fun s => (s, none)).toList do
    let a := surf i s; let q := skipSep a
    let quote := q.chars.head? == some '"' || q.chars.head? == some '\''
    let fl := P925.floor s
    let stack := s.flowStack.toList.reverse
    if s.flowLevel != 0 && !quote then
      if !((P868B.flowEntry fl .flowIn i s (stack.head?.getD true)).2 a).isEmpty then
        t := { t with closeOff := (t.closeOff.1 + 1, t.closeOff.2) }
      if !(tseq (P868B.oSep fl .flowIn) (if stack.head?.getD true then tFlowSeqEntry fl .flowIn else tFlowMapEntry fl .flowIn) a).isEmpty then
        t := { t with wholeOff := t.wholeOff.add (P932.opens fl q) }
    if quote then
      let c := q.chars.head?.getD ' '
      let k := cls s
      if s.flowLevel != 0 then
        let o := P868B.cursorB i s
        let ok := P925.reads c fl q
        if o then
          t := { t with walk := t.walk.modify k (Cell.add · ok), sharp := t.sharp.add (P925.reads c (fl + 1) q) }
          let fs : List Bool := [decide (stack.length ≥ 2), !(levelsOf s).isEmpty, !(propsOf s).isEmpty, decide (s.line > (flowStart s).line),
            stack.head? == some false, !(P868B.flowInner fl .flowKey i s stack a).isEmpty,
            !(P868B.flowInner fl .flowIn i s stack a).isEmpty]
          t := { t with feat := bumps t.feat fs }
          match nx with
          | some s' => t := { t with lost := t.lost.modify k (Cell.add · (P868B.cursorB i s')) }
          | none => pure ()
        else t := { t with loose := t.loose.add ok }
        if (P868B.flowEntry fl .flowIn i s (stack.head?.getD true)).2 a |>.isEmpty then
          t := { t with closeOff := (t.closeOff.1, t.closeOff.2 + 1) }
        if k == 4 then
          let m := P905.member i.toList
          let back := match nx with | some s' => o && !P868B.cursorB i s' | none => false
          t := { t with quest := bumps t.quest [true, m, o, m && !o, o && !m, o && !ok, back, back && m] }
      for n in [0, fl, fl + 2].eraseDups do
        for cx in P916.ctxs do
          for top in [true, false] do
            let e := P868B.flowEntry n cx i s top
            let w := tseq (P868B.oSep n cx) (if top then tFlowSeqEntry n cx else tFlowMapEntry n cx) a
            let op := P932.opens n q
            if !w.isEmpty then t := { t with whole := t.whole.modify (if top then 0 else 1) (Cell.add · op) }
            if atOpen s then t := { t with ew := t.ew.add (e.1 a == w) }
            else if (e.1 a).any fun (m, _) => !(P868B.flowTail n cx top m).isEmpty then
              t := { t with part := t.part.modify k (Cell.add · op) }
            else if !(e.1 a).isEmpty then t := { t with partOff := t.partOff.add op }
            if !(e.2 a).isEmpty then t := { t with close := t.close.add false }
          for sk in [stack, [], [true], [false, true]].eraseDups do
            if !(P868B.flowInner n cx i s sk a).isEmpty then t := { t with inner := t.inner.add (P932.opens n q) }
  return t
def tally (l : List String) : Tally := l.foldl step {}
/-- G: a quote inside `[ ]` and `{ }`, nested, behind `,`, `?` and `:`, behind a property, over a line break, under a block
level, in a collection read as a key, behind a finished node, and in a collection left open -/
def frames : List (String × String) := [("[", "]"), ("[ ", " ]"), ("[a, ", "]"), ("[a,", ", b]"), ("{", ": v}"), ("{k: ", "}"),
  ("{k: v, ", ": w}"), ("{", "}"), ("[[", "]]"), ("{a: [", "]}"), ("[{", ": v}]"), ("[a, [b, ", "]]"), ("[? ", " : v]"),
  ("{? ", " : v}"), ("[?", "]"), ("[? k : ", "]"), ("{? ", "}"), ("[? ", ":v]"), ("[k: ", "]"), ("[", ": v]"), ("[\"k\":", "]"),
  ("{\"k\":", "}"), ("[&a ", "]"), ("{!t ", ": v}"), ("{k: &a ", "}"), ("[&a !t ", "]"), ("[? &a ", "]"), ("[a, &a\n ", "]"),
  ("[\n", "\n]"), ("{\n  k:\n  ", "\n}"), ("[a,\n ", "]"), ("k: [", "]"), ("- [", "]"), ("k:\n  - {a: ", "}"),
  ("- k: [a, ", "]"), ("? [", "]\n: v"), ("k:\n  [\n  ", "]"), ("[", "]: v"), ("{", ": a}: v"), ("- [", "]: v"),
  ("[a ", "]"), ("[\"a\" ", "]"), ("{a: b ", "}"), ("[", ""), ("{k: ", ""), ("[*a ", "]"), ("[&a x, ? ", " :b]"), ("{? ", " :b}"), ("[? ", "\n:b]"), ("[]\n- [", "]"), ("{}: [", "]")]
def flow : List String := frames.flatMap fun (a, b) => P925.bodies.map fun q => a ++ q ++ b
/-- G's inputs where the twin holds at a quote behind a flow `?` and the input is no member -/
def free : List String := flow.filter fun i => !P905.member i.toList && (P868.states i).any fun s =>
  let q := skipSep (surf i s)
  s.flowLevel != 0 && cls s == 4 && (q.chars.head? == some '"' || q.chars.head? == some '\'') && P868B.cursorB i s
def sweepT : List String := P913.sweep ["", "- ", "k: ", "[", "{", "&a "] ["\"", "'", "a", "\n", "\n ", " ", ": ", ", ", "&a ", "- ", "]"] 3

/-- the big file's rows, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← collectTests
  let state ← IO.mkRef ({ category := "P934" } : Tests.TestCollector)
  check state "P934 G `FlowWalk` and its three open goals, each by its text, 816 inputs with a quote inside flow: the twin holds at 548 landings (behind `[` 143, `{` 59, `,` 75, `:` 89, `?` 98, a property 84, a finished node 0), none without the reading, 103 without it at `floor + 1`; off the twin 124 of 236 lack it; `WholeOpens` 5210 and 5210, `PartOpens` 662, 656 and 556, `inner_opens` 4718, `entry_whole` 11712: no refuter; `CloseClash`'s hypotheses hold nowhere; no step over a quote loses the twin" (tally flow == { walk := [(143, 0), (59, 0), (75, 0), (89, 0), (98, 0), (84, 0), (0, 0), (0, 0)], loose := (236, 124), sharp := (548, 103), feat := [56, 63, 84, 14, 190, 117, 548], whole := [(5210, 0), (5210, 0)], part := [(0, 0), (0, 0), (0, 0), (662, 0), (656, 0), (556, 0), (0, 0), (0, 0)], close := (0, 0), ew := (11712, 0), inner := (4718, 0), closeOff := (32, 784), wholeOff := (1206, 408), partOff := (6766, 2832), quest := [112, 91, 98, 0, 7, 0, 0, 0], lost := [(138, 0), (56, 0), (70, 0), (83, 0), (91, 0), (78, 0), (0, 0), (0, 0)] })
  check state "P934 F item 913's fuel rows: 6 landings of `FlowWalk` where the twin holds, none behind `?` or a property; no refuter" (tally P913.fuel == { walk := [(1, 0), (1, 0), (2, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)], sharp := (6, 0), feat := [0, 0, 0, 0, 4, 6, 6], whole := [(248, 0), (248, 0)], part := [(0, 0), (0, 0), (0, 0), (24, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ew := (96, 0), inner := (72, 0), closeOff := (0, 6), wholeOff := (2, 2), partOff := (756, 336), lost := [(1, 0), (1, 0), (2, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)] })
  check state "P934 A item 925's 16 quoted texts in 78 frames: 295 landings of `FlowWalk` where the twin holds, 94 behind a property, none behind `?`; no refuter; a closed-with-no-entry reading at 48 flow states, none at a quote" (tally P925.named == { walk := [(107, 0), (52, 0), (28, 0), (14, 0), (0, 0), (94, 0), (0, 0), (0, 0)], loose := (73, 58), sharp := (295, 58), feat := [56, 40, 94, 0, 122, 63, 295], whole := [(7766, 0), (7766, 0)], part := [(0, 0), (0, 0), (0, 0), (100, 0), (0, 0), (690, 0), (0, 0), (0, 0)], ew := (6336, 0), inner := (2608, 0), closeOff := (48, 368), wholeOff := (520, 152), partOff := (28202, 11172), lost := [(101, 0), (49, 0), (26, 0), (13, 0), (0, 0), (88, 0), (0, 0), (0, 0)] })
  check state "P934 S item 923's sweep: no landing of `FlowWalk` where the twin holds (it closes no collection); off the twin 133 of 154 lack the reading; `WholeOpens` 1586 and 1586, no refuter" (tally (P913.sweep P923.starts P923.words 3) == { loose := (154, 133), whole := [(1586, 0), (1586, 0)], ew := (3672, 0), closeOff := (0, 154), wholeOff := (780, 0), partOff := (26748, 23400) })
  check state "P934 T item 925's sweep: 2 landings of `FlowWalk` where the twin holds; `PartOpens` also behind a token of no flow class (60); no refuter" (tally sweepT == { walk := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], loose := (884, 778), sharp := (2, 0), feat := [0, 0, 0, 0, 0, 2, 2], whole := [(4124, 0), (4124, 0)], part := [(0, 0), (0, 0), (0, 0), (36, 0), (0, 0), (24, 0), (0, 0), (60, 0)], ew := (17376, 0), inner := (168, 0), closeOff := (181, 886), wholeOff := (1382, 494), partOff := (58200, 51816), lost := [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] })
  check state "P934 Q a quote behind a flow `?`: the twin holds at a non-member in 7 inputs of G, each with a marker inside the quote (item 925's class), none of item 930's shape" (free == ["[? \"a\n--- b\" : v]", "{? \"a\n--- b\" : v}", "{? \"a\n--- b\"}", "[? \"a\n--- b\":v]", "[&a x, ? \"a\n--- b\" :b]", "{? \"a\n--- b\" :b}", "[? \"a\n--- b\"\n:b]"])
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P934
