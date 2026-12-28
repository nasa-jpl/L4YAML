module

public import Tests.AdversarialInstantiation.OwedLeafCensus
public meta import Tests.AdversarialInstantiation.OwedLeafCensus

/-!
# Item 943 — candidate restatements of `OwedStatement.Cursor`, rowed before any edit

Rows only.  `cursorF` is `P868B.cursorB` with switchable changes; with every switch off it is `cursorB` (row Z).
Nothing here is proved against `Cursor`, `Owed` or `TraceOf`: searches over the grammar's mirror.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P943
open Tests.TraceEnum L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open Tests.AdversarialInstantiation.P930 (steps upTo)
open Tests.AdversarialInstantiation.P941 (sweep)
open P868B (here nope gd optT val colonVal propKey done oSep flowColonVal close flowTail flowOuter tails rest)

/-- The switches.  `docEnd`: behind a property at the document end's park, 1 adds the bare document, 2 reads only it.
`comment`: inside flow behind a finished node and a blank, a comment may run to the line's end first.
`sep`: behind a flow `?`, the `:` of an open entry needs a separation in front of its value unless adjacent to JSON.
`emptyKey` (item 955): the column of an empty key's `:` behind properties: 0 the run's first property, 1 the first on the
cursor's line, 2 the run's last, 3 the saved key, 4 the saved key where no level is open, the column is right of the top
level or a mapping is open there.  `propNode` (item 977): behind a property the park's production has no compact
collection. -/
structure Fix where
  docEnd : Nat := 0
  comment : Bool := false
  sep : Bool := false
  emptyKey : Nat := 0
  propNode : Bool := false
deriving Repr, BEq

def node (fx : Fix) (i : String) (s : ScannerState) : T :=
  match parkOf s with
  | .documentEnd =>
    let d : T := tseq (lift sSLComments) (tseq (lift (gstar sLComment)) (topt tAnyDocument))
    if (propsOf s).isEmpty || fx.docEnd == 0 then d
    else if fx.docEnd == 1 then talt d tBareDocument else tBareDocument
  | _ => if fx.propNode && !(propsOf s).isEmpty then P868B.propNode i s else P868B.node i s

def blockHead (fx : Fix) (i : String) (s : ScannerState) : T :=
  let w := topWidth s
  let k := s.simpleKey.pos.col
  let blank := (charBefore i s.offset).any fun c => c == ' ' || c == '\t'
  let key : T := gd (keyOk s) (colonVal k)
  if (propsOf s).isEmpty then
    if parkOf s == .finished then talt (done blank) key else node fx i s
  else
    let n := if (levelsOf s).isEmpty then 0 else w + 1
    let content : T := fun a => bindR (sSeparate n .flowOut a) fun a₁ =>
      if topTab n a a₁ then bindT (tFlowNode n .flowOut a₁) (lift sSLComments) else []
    let n₀ := if parkOf s == .streamStart || parkOf s == .documentStart then 0 else w + 1
    let nSeq := if parkOf s == .value || parkOf s == .key then n₀ - 1 else n₀
    let coll : T := fun a => bindR (sSLComments a) fun a₁ => (List.range (i.length + 1)).flatMap fun m =>
      tBlockSeqEntries (nSeq + m) a₁ ++ tBlockMapEntries (n₀ + m) a₁
    let at_ (t : Option (Positioned YamlToken)) : T := colonVal ((t.map (·.pos.col)).getD 0)
    let emptyKey : T := match fx.emptyKey with
      | 0 => at_ (propsOf s).getLast?
      | 1 => at_ ((propsOf s).filter (·.pos.line == s.line)).getLast?
      | 2 => at_ (propsOf s).head?
      | 3 => key
      | _ => gd ((levelsOf s).isEmpty || topWidth s < k || s.indents.any fun e => !e.isSequence && e.column == (k : Int)) key
    let next := ((surf i s).chars.dropWhile fun c => c == ' ' || c == '\t').head?
    gd (next != some '*')
      (talt (done blank) (talt content (talt coll (talt (node fx i s)
        (talt (gd (keyOk s) (propKey k)) emptyKey)))))

section Flow
variable (n : Nat) (c : YamlContext)
def flowEntry (fx : Fix) (i : String) (s : ScannerState) (top : Bool) : T × T :=
  let node := tFlowNode n c
  let whole := tseq (oSep n c) (if top then tFlowSeqEntry n c else tFlowMapEntry n c)
  let val : T := optT (tseq (if jsonLast i s then oSep n c else lift (sSeparate n c)) node)
  let colonHere : T :=
    if top && !flowExplicitOpen i s then gd (keyOk s) (tseq (lift (gseq (gopt sSepInLine) (glit ':'))) val)
    else tseq (oSep n c) (tseq (lift (glit ':')) val)
  let sepVal : T := tseq (oSep n c) (tseq (lift (glit ':')) (optT (tseq (lift (sSeparate n c)) node)))
  let colon : T := if fx.sep then sepVal else flowColonVal n c
  let open_ := talt here (talt (tseq (oSep n c) (tseq node (optT (flowColonVal n c)))) colon)
  let blank := (charBefore i s.offset).any fun c => c == ' ' || c == '\t'
  let lead : T := if fx.comment && blank then optT (lift (gseq sCommentText (gseq sBComment (gstar sLComment)))) else here
  match (((realToks s).head?.map (·.val)) : Option YamlToken) with
  | some YamlToken.flowSequenceStart | some YamlToken.flowMappingStart | some YamlToken.flowEntry =>
    (whole, tseq (oSep n c) (close top))
  | some YamlToken.value => (optT (tseq (oSep n c) node), nope)
  | some v => if finished v then (tseq lead (optT colonHere), nope) else (open_, nope)
  | none => (open_, nope)
def flowInner (fx : Fix) (i : String) (s : ScannerState) : List Bool → T
  | [] => nope
  | top :: rest =>
    tseq (talt (tseq (flowEntry n c fx i s top).1 (flowTail n c top)) (flowEntry n c fx i s top).2)
      (flowOuter n c rest)
end Flow

def flowHead (fx : Fix) (i : String) (s : ScannerState) : T :=
  let n := if (levelsOf s).isEmpty then 0 else topWidth s + 1
  let stack := s.flowStack.toList.reverse
  let k := (flowStart s).col
  talt
    (tseq (flowInner n .flowIn fx i s stack) fun a =>
      lift sSLComments a ++ (if a.chars.isEmpty || a.col == 0 then [(a, [])] else []))
    (tseq (flowInner n .flowKey fx i s stack) (colonVal k))

def head (fx : Fix) (i : String) (s : ScannerState) : T := if s.flowLevel == 0 then blockHead fx i s else flowHead fx i s

/-- the twin of `Cursor` under the switches -/
def cursorF (fx : Fix) (i : String) (s : ScannerState) : Bool :=
  (tseq (head fx i s) (tseq (tails i s (levelsOf s)) rest) (surf i s)).any fun (fin, _) => fin.chars.isEmpty
def startF (fx : Fix) (i : String) (s : ScannerState) : Bool :=
  !decide (Pending s) || ((rewind i s).map (cursorF fx i ·)).getD false
def owedF (fx : Fix) (i : String) (s : ScannerState) : Bool :=
  decide (IndentReplay s) && decide (L4YAML.Proofs.FlowReplay.FlowReplay s) && cursorF fx i s && startF fx i s

/-- every state of a scan: the seed and the state behind each step -/
def states (i : String) : List ScannerState :=
  let st := (steps i).1
  match st with
  | [] => [(steps i).2]
  | (s, _) :: _ => s :: st.map (·.2)

/-- Per population, members then non-members, each: scan states; off the cursor twin as it stands; off it under the
switches; kept as it stands and lost under them; off `Owed`'s twin as it stands; off it under the switches; kept and
lost; then, members only, inputs with a state off the cursor twin and off `Owed`'s under the switches. -/
def row (fx : Fix) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 16 0
  for i in rows do
    let o := if (Tests.TraceEnum.traces i).isEmpty then 7 else 0
    let mut bc := false
    let mut bo := false
    for s in states i do
      let c := cursorF {} i s
      let c' := cursorF fx i s
      let w := owedF {} i s
      let w' := owedF fx i s
      t := t.modify o (· + 1)
      if !c then t := t.modify (o + 1) (· + 1)
      if !c' then t := t.modify (o + 2) (· + 1); bc := true
      if c && !c' then t := t.modify (o + 3) (· + 1)
      if !w then t := t.modify (o + 4) (· + 1)
      if !w' then t := t.modify (o + 5) (· + 1); bo := true
      if w && !w' then t := t.modify (o + 6) (· + 1)
    if o == 0 then
      if bc then t := t.modify 14 (· + 1)
      if bo then t := t.modify 15 (· + 1)
  return t.toList

/-- non-member states off the cursor twin with every switch off and on it under the switches: input, state's index -/
def newOn (fx : Fix) (rows : List String) : List (String × Nat) :=
  rows.flatMap fun i =>
    if (Tests.TraceEnum.traces i).isEmpty then
      ((states i).zipIdx.filter fun (s, _) => !cursorF {} i s && cursorF fx i s).map fun (_, k) => (i, k)
    else []

/-- states where the twin in `OwedTwin` and the mirror under the switches disagree, on the cursor or on `Owed` -/
def twinDiff (fx : Fix) (rows : List String) : Nat :=
  (rows.map fun i => ((states i).filter fun s =>
    P868B.cursorB i s != cursorF fx i s || P868B.owedB i s != owedF fx i s).length).sum

def addL (a b : List Nat) : List Nat := (a.zip b).map fun (x, y) => x + y
def parts (rows : List String) (k : Nat) : List (List String) :=
  (List.range k).map fun j => (rows.zipIdx.filter fun (_, n) => n % k == j).map (·.1)
/-- `row` in `k` tasks -/
def rowPar (fx : Fix) (rows : List String) (k : Nat := 8) : List Nat :=
  let ts := (parts rows k).map fun p => Task.spawn fun _ => row fx p
  ts.foldl (fun r x => addL r x.get) (List.replicate 16 0)

/-- the close arms' `start`: per arm (`seqEnd`, `mapEnd`), members then non-members, steps from a state on `Owed`'s
twin: steps; a node pending in front; pending behind; pending behind and not in front; the rewound offset unchanged
where both rewind; the start twin false behind; the cursor twin false behind. -/
def closeRow (rows : List String) : List (List Nat) := Id.run do
  let arms : List Arm := [.seqEnd, .mapEnd]
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate 14 0)
  for i in rows do
    let o := if (Tests.TraceEnum.traces i).isEmpty then 7 else 0
    for (s, s') in (steps i).1 do
      if let some a := (armOf s).bind fun a => arms.idxOf? a then
        if P868B.owedB i s then
          let p := decide (Pending s)
          let p' := decide (Pending s')
          let same := match rewind i s, rewind i s' with
            | some a, some b => a.offset == b.offset
            | _, _ => false
          t := t.modify a fun r => ((((((r.modify o (· + 1)).modify (o + 1) (· + p.toNat)).modify (o + 2) (· + p'.toNat)).modify
            (o + 3) (· + (p' && !p).toNat)).modify (o + 4) (· + same.toNat)).modify (o + 5) (· + (!P868B.startB i s').toNat)).modify
            (o + 6) (· + (!P868B.cursorB i s').toNat)
  return t.toList.map (·.toList)

/-- non-members with a close step from a state on `Owed`'s twin to one off the start twin -/
def closeLost (rows : List String) (n : Nat := 6) : List String :=
  (rows.filter fun i => (Tests.TraceEnum.traces i).isEmpty && (steps i).1.any fun (s, s') =>
    (armOf s == some .seqEnd || armOf s == some .mapEnd) && P868B.owedB i s && !P868B.startB i s').take n

/-- the text as it stood, and the restated text: only the bare document behind a property at the document end's park,
and a comment in front of the tail behind a finished flow node and a blank -/
def wide : Fix := {docEnd := 1, comment := true}
def narrow : Fix := {docEnd := 2, comment := true}

def cur (fx : Fix) (i : String) (k : Nat) : Bool := ((states i)[k]?.map (cursorF fx i)).getD false

/-- item 941's member refuters and the flow `?` pair of item 930 -/
def members : List String := ["a\n...\n&x |\n b\n", "a\n...\n!t |\n b\n", "[a # c\n]", "{a: b # c\n}", "[&a x, ? *a : b]"]
/-- a property behind `...` and a directive on the next line: no trace; the bare document does not read it -/
def separating : String := "a\n...\n&x\n%YAML 1.2\n---\n"

/-- per input: traces; states; off the cursor twin as it stood, under `fx`; off `Owed`'s as it stood, under `fx` -/
def witness (fx : Fix) (i : String) : List Nat :=
  let ss := states i
  [(Tests.TraceEnum.traces i).length, ss.length, (ss.filter (!cursorF {} i ·)).length, (ss.filter (!cursorF fx i ·)).length,
    (ss.filter (!owedF {} i ·)).length, (ss.filter (!owedF fx i ·)).length]

/-- the 14 non-member states of the three-word sweep that the restated text admits and the old text refused -/
def admitted : List (String × Nat) :=
  (["a", "---", "..."].flatMap fun w => ["", "|"].flatMap fun b =>
    [(s!"&x a: [{w} # c{b}\n]", 5), (s!"- &x a\n- \{{w} # c{b}\n}", 6)]) ++
  [("a\n...\n&x &x |\n", 3), ("a\n...\n!t !t |\n", 3)]

/-- the twin in `OwedTwin` against the mirror: item 943's text with item 955's empty key and item 977's park behind a property -/
def twinIs : Fix := {narrow with emptyKey := 3, propNode := true}

-- members: one trace each; the first four off both twins at one state as the text stood, at none restated
#guard members.map (witness narrow) ==
  [[1, 5, 1, 0, 1, 0], [1, 5, 1, 0, 1, 0], [1, 4, 1, 0, 1, 0], [1, 6, 1, 0, 1, 0], [1, 10, 0, 0, 0, 0]]
-- the narrowing: no trace; behind the property the cursor twin holds as it stood and with the alternative added,
-- and fails where only the bare document is read
#guard witness narrow separating == [0, 4, 3, 4, 4, 4] && witness wide separating == [0, 4, 3, 3, 4, 4]
#guard cur {} separating 3 && cur wide separating 3 && !cur narrow separating 3
-- the widening: 14 states, no trace, refused as the text stood, admitted restated; these inputs have no other
#guard admitted.length == 14 && admitted.all fun (i, k) =>
  (Tests.TraceEnum.traces i).isEmpty && !cur {} i k && cur narrow i k && !owedF narrow i ((states i)[k]?.getD default)
#guard (newOn narrow (admitted.map (·.1))).length == 14
#guard twinDiff twinIs (separating :: members ++ admitted.map (·.1)) == 0

/-- `flowEntry_here` restated, by the twin, at the cursor of every state inside flow with `,` `]` `}` behind the
separations, in both contexts: such states; ends of the open entry; ends off the cursor (the old conclusion's
failures); ends whose separations stop elsewhere (the restated conclusion's failures). -/
def entryRow (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 4 0
  for i in rows do
    for s in states i do
      if let some top := s.flowStack.toList.reverse.head? then
        let a := surf i s
        let q := skipSep a
        if q.chars.head?.any fun l => l == ',' || l == ']' || l == '}' then
          let n := if (levelsOf s).isEmpty then 0 else topWidth s + 1
          t := t.modify 0 (· + 1)
          for c in [YamlContext.flowIn, .flowKey] do
            for (b, _) in (P868B.flowEntry n c i s top).1 a do
              t := t.modify 1 (· + 1)
              if b != a then t := t.modify 2 (· + 1)
              if skipSep b != q then t := t.modify 3 (· + 1)
  return t.toList

#guard entryRow ["[a # c\n]", "{a: b # c\n}", "[a # c\n, b]", "[a, b]", "[\"a\" # c\n# d\n\n]"] == [7, 20, 6, 0]
def rowEntry : Bool := entryRow (sweep 2) == [3298, 3932, 0, 0]

def rowSmall : Bool := row narrow (sweep 2) ==
  [18432, 2, 0, 0, 2, 0, 0, 33708, 33480, 33480, 0, 33706, 33706, 0, 0, 0]
def rowTwin : Bool := twinDiff twinIs (sweep 2) == 0

/-- item 941's rows, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P941.collect
  let state ← IO.mkRef ({ category := "P943" } : Tests.TestCollector)
  check state "P943 S the restated cursor on the two-word sweep, 12719 inputs: 18432 member states, 2 off the cursor twin and off `Owed`'s as the text stood, none restated, none kept and lost; 33708 non-member states, 33480 off the cursor twin before and after" rowSmall
  check state "P943 E `flowEntry_here` as restated, on the two-word sweep: 3298 states in flow in front of `,`, `]` or `}`, 3932 ends of the entry read there, none moving the position behind its separations" rowEntry
  check state "P943 T the twin in `OwedTwin` and this file's mirror of the text agree at every state of the two-word sweep" rowTwin
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P943
