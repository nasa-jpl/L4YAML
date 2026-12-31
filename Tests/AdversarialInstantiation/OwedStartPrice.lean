module

public import Tests.AdversarialInstantiation.StartAtStreamRows
public meta import Tests.AdversarialInstantiation.StartAtStreamRows

/-!
# Item 1040 — the nine open `start` cases of `Owed`, rows for the pricing

Rows only; nothing is proved here.  A step's arm is `OwedStepSplit.armOf` (the sweeps' twin of `Arm.At`, not proved
against it); `Owed` is read by `P868B.owedB`, its `start` field by `P868B.startB`, the cursor relation by
`P868B.cursorB`, a trace's existence by `Tests.TraceEnum.traces`: searches over the grammar's mirror, none proved
against its `Prop`.  The populations too large for the build are read by `lake -d suite exe startrestsweep`.

`opensB` is the twin of a CANDIDATE statement, stated nowhere as a `Prop`: the cursor relation at the start of every
open flow collection.  Its start is read by `rewind` off the state with the collection closed, so the index is the
depth of `s.flowStack`, a projection of the scanner state.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1040
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps upTo)
open Tests.AdversarialInstantiation.P941 (restAt)
open Tests.AdversarialInstantiation.P1000 (front)

/-- the `start` cases open at item 1040, which priced them; item 1054 paid the seven content cases -/
def openStart : List Arm :=
  [.seqEnd, .mapEnd, .anchor, .alias, .tag, .blockScalar, .doubleQuoted, .singleQuoted, .plain]

/-- the open `start` cases now, off `payment` -/
def openNow : List Arm := Arm.all.filter fun a => payment .start a == .open

/-- **The list, off the build**: the two close arms are open; the seven content cases of item 1040 are paid. -/
def rowList : Bool := openNow == [.seqEnd, .mapEnd] &&
  openStart == openNow ++ L4YAML.Tests.Guards.OwedStart.content
#guard rowList
#guard openNow.length == 2 && (Arm.all.filter fun a => payment .start a != .open).length == 16
#guard L4YAML.Tests.Guards.OwedStart.content.all fun a => payment .start a == .behindNode
#guard openStart.all fun a => a.last.isNone
#guard (Arm.all.filter fun a => a.last.isNone) == Arm.directive :: openStart

/-- **The statement each owes**, as the build reads it: `Leaf .start a` unfolded. -/
example (a : Arm) : Leaf .start a = ∀ i s s' p c, (∃ ev, TraceOf i ev) → StreamBridge.ScanPrefix i s → Owed i s →
    scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
    Pending s' → ∃ s₀, rewind i s' = some s₀ ∧ Cursor i s₀ := rfl

/-- the state with its innermost open flow collection closed: the closer's token, the stack popped -/
def closeTop (s : ScannerState) : ScannerState :=
  if s.flowStack.back?.getD true then scanFlowSequenceEnd s else scanFlowMappingEnd s

/-- the starts of the open flow collections, innermost first: `rewind` off the state closed 1, 2, … deep -/
def openStarts (i : String) (s : ScannerState) : List (Option ScannerState) :=
  ((List.range s.flowStack.size).foldl (fun (acc : ScannerState × List (Option ScannerState)) _ =>
    let c := closeTop acc.1; (c, acc.2 ++ [rewind i c])) (s, [])).2

/-- the candidate: the cursor twin at the start of every open flow collection -/
def opensB (i : String) (s : ScannerState) : Bool :=
  (openStarts i s).all fun r => (r.map (P868B.cursorB i ·)).getD false

/-- the rewound state stands where a scan state of the list does: as many tokens, the same byte -/
def histB (i : String) (before : List ScannerState) (s' : ScannerState) : Bool :=
  ((rewind i s').map fun r => before.any fun q => q.tokens.size == r.tokens.size && q.offset == r.offset).getD false

/-- `StartBehindNode`'s hypotheses on the state in front -/
def behindAt (s : ScannerState) : Bool := restAt s && !P1007.atStream s

/-- Per open `start` case, MEMBERS (`mem`) or not: 0 steps of the arm from a state on `Owed`'s twin; 1 a node pending
behind; 2 the start twin false behind; 3 `rewind` answers nothing behind; 4 the rewound state stands where a state of
the scan in front does; 5 the last token in front is a placeholder or a block end; then the steps by `front` of the
state in front (9 columns, 6 to 14). -/
def startRow (mem : Bool) (rows : List String) : List (List Nat) := Id.run do
  let arms := openStart
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 15 0)
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      let st := (steps i).1
      for ((s, s'), k) in st.zipIdx do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if P868B.owedB i s then
            t := t.modify a fun r => ((((((r.modify 0 (· + 1)).modify 1 (· + (decide (Pending s')).toNat)).modify 2
              (· + (!P868B.startB i s').toNat)).modify 3 (· + (rewind i s').isNone.toNat)).modify 4
              (· + (histB i ((st.take (k + 1)).map (·.1)) s').toNat)).modify 5
              (· + (s.tokens.toList.getLast?.any (!isReal ·)).toNat)).modify (6 + front s) (· + 1)
  return t.toList.map (·.toList)

/-- `StartBehindNode a` per content arm, members: 0 steps of the arm with its two hypotheses from a state on `Owed`'s
twin; 1 the start twin false behind; 2 the rewound state keeps fewer tokens than the state in front holds (block
ends or placeholders dropped); 3 the rewound state stands where no state of the scan in front does; then the steps
by `front` (9 columns, 4 to 12), and the start twin false by `front` (9 columns, 13 to 21). -/
def behindRow (rows : List String) : List (List Nat) := Id.run do
  let arms := L4YAML.Tests.Guards.OwedStart.content
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 22 0)
  for i in rows do
    if !(Tests.TraceEnum.traces i).isEmpty then
      let st := (steps i).1
      for ((s, s'), k) in st.zipIdx do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if behindAt s && P868B.owedB i s then
            let bad := !P868B.startB i s'
            let short := ((rewind i s').map fun r => decide (r.tokens.size < s.tokens.size)).getD false
            t := t.modify a fun r => (((((r.modify 0 (· + 1)).modify 1 (· + bad.toNat)).modify 2 (· + short.toNat)).modify 3
              (· + (!histB i ((st.take (k + 1)).map (·.1)) s').toNat)).modify (4 + front s) (· + 1)).modify
              (13 + front s) (· + bad.toNat)
  return t.toList.map (·.toList)

/-- The candidate at every state of a scan, members or not: 0 inputs; 1 states on `Owed`'s twin; 2 of those inside
flow; 3 the candidate false at those; 4 the candidate false at any state on `Owed`'s twin. -/
def opensRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 5 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      t := t.modify 0 (· + 1)
      let (st, fin) := steps i
      for s in st.map (·.1) ++ [fin] do
        if P868B.owedB i s then
          let bad := !opensB i s
          t := ((t.modify 1 (· + 1)).modify 2 (· + (decide (s.flowLevel > 0)).toNat)).modify 4 (· + bad.toNat)
          if s.flowLevel > 0 then t := t.modify 3 (· + bad.toNat)
  return t.toList

/-- The close arms, members: 0 steps from a state on `Owed`'s twin; 1 the candidate true in front; 2 the start twin
true behind; 3 the start behind is the candidate's innermost start in front (as many tokens, the same byte);
4 properties stand in front of the opener (the rewound state keeps fewer tokens than the opener's index). -/
def closeRow (rows : List String) : List (List Nat) := Id.run do
  let arms : List Arm := [.seqEnd, .mapEnd]
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate 5 0)
  for i in rows do
    if !(Tests.TraceEnum.traces i).isEmpty then
      for (s, s') in (steps i).1 do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if P868B.owedB i s then
            let r' := rewind i s'
            let same := match (openStarts i s).head?.join, r' with
              | some x, some y => x.tokens.size == y.tokens.size && x.offset == y.offset
              | _, _ => false
            let props := (r'.map fun r => (s.tokens.toList.drop r.tokens.size).any fun v =>
              isReal v && v.val.isNodeProperty &&
                !((s.tokens.toList.drop r.tokens.size).takeWhile (· != v)).any fun u =>
                  u.val == .flowSequenceStart || u.val == .flowMappingStart).getD false
            t := t.modify a fun r => ((((r.modify 0 (· + 1)).modify 1 (· + (opensB i s).toNat)).modify 2
              (· + (P868B.startB i s').toNat)).modify 3 (· + same.toNat)).modify 4 (· + props.toNat)
  return t.toList.map (·.toList)

/-- The five statements `StartBehindNode a` splits into (S0 to S4), per content arm, at the steps with its two
hypotheses; `mem` reads members from a state on `Owed`'s twin, else non-members from any state: 0 steps; 1 the last
token in front is no finished node (S0 false); 2 it is a flow closer; 3 the start twin false behind a closer (S1
false); 4 behind a closer `rewind` does not answer the byte the state in front stands at; 5 it is a scalar or an
alias inside flow (S2 false on members); 6 outside flow; 7 of those, the node is not on a later line than the state
in front (S3 false); 8 `rewind` does not answer the tokens in front at the start of the node's line (S3 false);
9 the cursor twin false at that state built off the state in front (S4 false); 10 the node is not on a later line than the
token in front starts on (S3 as restated: the comparison `rewind` makes). -/
def skelRow (mem : Bool) (rows : List String) : List (List Nat) := Id.run do
  let arms := L4YAML.Tests.Guards.OwedStart.content
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 11 0)
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, s') in (steps i).1 do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if behindAt s && (!mem || P868B.owedB i s) then
            if let .ok (some (p, _)) := scanNextToken_preprocess s then
              let v := s.tokens.toList.getLast?.map (·.val)
              let fin := (v.map finished).getD false
              let closer := v == some .flowSequenceEnd || v == some .flowMappingEnd
              let body := fin && !closer
              let out := body && s.flowLevel == 0
              let off := p.offset - p.col
              let r := rewind i s'
              let stands (o : Nat) := (r.map fun r => r.tokens.size == s.tokens.size && r.offset == o).getD false
              let vline := (s.tokens.toList.getLast?.map (·.pos.line)).getD 0
              t := t.modify a fun x => ((((((((((x.modify 0 (· + 1)).modify 1 (· + (!fin).toNat)).modify 2
                (· + closer.toNat)).modify 3 (· + (closer && !P868B.startB i s').toNat)).modify 4
                (· + (closer && !stands s.offset).toNat)).modify 5 (· + (body && s.flowLevel != 0).toNat)).modify 6
                (· + out.toNat)).modify 7 (· + (out && !decide (s.line < p.line)).toNat)).modify 8
                (· + (out && !stands off).toNat)).modify 9
                (· + (out && !P868B.cursorB i (L4YAML.Tests.Guards.OwedStart.startAt i s s.tokens.toList off)).toNat)).modify 10
                (· + (out && !decide (vline < p.line)).toNat)
  return t.toList.map (·.toList)

/-- the first `n` inputs with a step of arm `a` from a state on `Owed`'s twin whose `front` is `k`; `mem` picks
members, `bad` asks the start twin false behind -/
def witness (rows : List String) (a : Arm) (k : Nat) (mem bad : Bool) (n : Nat := 4) : List String :=
  (rows.filter fun i => (Tests.TraceEnum.traces i).isEmpty != mem && (steps i).1.any fun (s, s') =>
    armOf s == some a && P868B.owedB i s && (k == 9 || front s == k) && (!bad || !P868B.startB i s')).take n

/-! ## The directed rows (written before the sweeps' readings were used; pinned by the build) -/

/-- members with a content step behind a finished node: a quoted, a block, a multi-line scalar, an alias, a flow
closer (with a comment, a blank line, a byte-order mark), a property, a `:`-led key in front or behind -/
def behindMembers : List String :=
  ["a: 'b'\n:c: d\n", "a: |\n b\nc: d\n", "a: b\n# c\n  \nd: e\n", "a: b\n  c\nd: e\n", "a: \"b\n  c\"\nd: e\n",
   "a: &x b\nc: *x\n*x : d\n", "a: [b]\nc: d\n", "a: {b: c} # d\n\n\"e\": f\n", "a:\n  b: [c]\nd: e\n",
   "a: b\n!t c: d\n", "a: b\n&x c: d\n", "a: |\n b\n\"c\": d\n", "a: [b]\n&x c: d\n", "\uFEFFa: [b]\nc: d\n",
   "a: |\n b\n c: d\n", "k: [a] # c\n'd': e\n"]

/-- non-members whose scan takes a content step behind a finished node, or stops in front of one -/
def behindOthers : List String :=
  ["\"a\"\n\"b\"\n", "[\"a\" \"b\"]\n", "a: b\n|\n c\n", "- a\n- b\nc\n", "[a]\nb\n", "\"a\" :b\n", "[[a] b]\n",
   "a: [b] c\n", "a: b\n\n|\n"]

/-- members with a flow closer: nested, a key, properties in front of the opener, on its own line, a byte-order
mark -/
def closeMembers : List String :=
  ["[a]\n", "&x [a, {b: c}]: d\n", "!t [*x]", "k: [a] # c\n", "? [a]\n: {b: c}\n", "- \"a\"\n- [b, [c]]\n",
   "&x a: [*x]\n", "[\n a\n]\n", "!t &x [a]\n", "a: !t {}\n", "\uFEFF[a]\n", "- &x\n  [a]\n"]

/-- non-members with a flow closer: item 943's four, and a closer too many -/
def closeOthers : List String := ["&x a: []:", "&x a: []: ", "- \n[]", "k: \n[]", "[a]]\n", "{a: b}}\n"]

#guard behindMembers.all (fun i => !(Tests.TraceEnum.traces i).isEmpty) &&
  closeMembers.all (fun i => !(Tests.TraceEnum.traces i).isEmpty) &&
  behindOthers.all (fun i => (Tests.TraceEnum.traces i).isEmpty) &&
  closeOthers.all fun i => (Tests.TraceEnum.traces i).isEmpty

/-- **`StartBehindNode` and its five parts at members**: 16 steps over six arms, 6 of them behind a flow closer; no
part false but S3 as first stated. -/
def expectedSkelMembers : List (List Nat) :=
  [[2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [9, 0, 3, 0, 0, 0, 6, 1, 0, 0, 0]]
#guard skelRow true behindMembers == expectedSkelMembers

/-! **REFUTED at members, S3 as first stated** (`s.line < p.line`): behind a block scalar the state in front already
stands on the node's line.  The restated premise (column 10) is not false there. -/
#guard (skelRow true ["a: |\n b\nc: d\n"]).map (fun r => (r[7]!, r[10]!)) ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]
#guard (skelRow true ["a: |\n b\n\"c\": d\n"]).map (fun r => (r[7]!, r[10]!)) ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]

/-! **S4 needs the membership**: at the three steps non-members take so the cursor twin is false. -/
#guard (skelRow false behindOthers).map (fun r => (r[0]!, r[9]!)) ==
  [(0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (1, 1)]

/-! **The close arms at members**: 11 and 3 steps, the candidate true in front, the start twin true behind, the
start behind the candidate's innermost start in front at each; properties in front of the opener at 3 and 1. -/
#guard closeRow closeMembers == [[11, 11, 11, 11, 3], [3, 3, 3, 3, 1]]
#guard ((startRow true closeMembers).take 2).map (·.take 4) == [[11, 11, 0, 0], [3, 3, 0, 0]]
#guard opensRow true closeMembers == [12, 81, 36, 0, 0]

/-! **REFUTED off the language, `Leaf .start .seqEnd` without its membership**: at item 943's four non-members a
state on `Owed`'s twin steps by `]` to a state whose start twin is false, and the candidate is false in front. -/
#guard ((startRow false closeOthers).take 2).map (·.take 4) == [[4, 4, 4, 0], [0, 0, 0, 0]]
#guard closeOthers.map (fun i => opensRow false [i]) ==
  [[1, 1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]]

end Tests.AdversarialInstantiation.P1040
