module

public import Tests.TraceEnum.OwedTwin
public import Tests.Guards.Proofs.OwedAliasRest
public meta import Tests.TraceEnum.OwedTwin
public meta import Tests.Guards.Proofs.OwedAliasRest

/-!
# Item 930 — what `Leaf .here .alias` still needs, by the text of each open statement

Rows only.  The six open statements of `Tests/Guards/Proofs/OwedAliasRest.lean` at the alias steps of two directed
sweeps, members or not.  The scanner's facts are decided; `Cursor` is read by `P868B.cursorB`, `SCNsAliasNode` by
the trace enumerator's `sAliasNode`, and a trace's existence by `Tests.TraceEnum.traces`: searches over the
grammar's mirror, none proved against its `Prop`.  The universal over a column is taken up to the input's length.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P930
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedAliasRest

/-- the steps of the scan prefix, first to last, and the state the loop stops at -/
def steps (input : String) : List (ScannerState × ScannerState) × ScannerState := Id.run do
  let s₀ := (ScannerState.mk' input).emit .streamStart
  let mut s := if s₀.peek? == some '\uFEFF' then s₀.consumeBOM else s₀
  let mut out := #[]
  let mut go := true
  for _ in [0:(input.utf8ByteSize + 1) * 4] do
    if go then
      match scanNextToken s with
      | .ok (some s') => out := out.push (s, s'); s := s'
      | _ => go := false
  return (out.toList, s)

/-- `AliasStep`'s last two conjuncts at a step of a scan: the preprocessed state -/
def aliasAt (s s' : ScannerState) : Option ScannerState :=
  match scanNextToken_preprocess s with
  | .ok (some (p, '*')) => (match scanNextToken_dispatchContent (adOf p) '*' with
    | .ok t => if t.tokens == s'.tokens && t.offset == s'.offset then some p else none
    | .error _ => none)
  | _ => none

def cols (i : String) : List Nat := List.range (i.length + 2)
def aliasSpan (i : String) (s s' : ScannerState) : Bool := (Tests.TraceEnum.sAliasNode (skipSep (surf i s))).contains (surf i s')
def sameOpen (i : String) (s s' : ScannerState) : Bool := (cols i).all fun w => explicitOpen i s' w == explicitOpen i s w
def starAt (i : String) (s : ScannerState) : Bool := (skipSep (surf i s)).chars.head? == some '*'

/-- `FlowFacts`, conjunct by conjunct -/
def flowFacts (i : String) (s s' : ScannerState) : List Bool :=
  [!lastIs s (·.isNodeProperty), s'.flowLevel != 0, s'.flowStack == s.flowStack, levelsOf s' == levelsOf s,
   flowStart s' == flowStart s, lastIs s' isAlias, flowExplicitOpen i s' == flowExplicitOpen i s, sameOpen i s s',
   aliasSpan i s s', !lastIs s entryOpen || keyOk s']

/-- `PropFacts`, conjunct by conjunct -/
def propFacts (i : String) (s s' : ScannerState) : List Bool :=
  let q := skipSep (surf i s)
  [s'.flowLevel == 0, (propsOf s').isEmpty, parkOf s' == .finished, aliasSpan i s s', sameOpen i s s',
   levelsOf s' == L4YAML.Proofs.StepFacts.cutLevels q.col (levelsOf s), keyOk s', s'.simpleKey.pos.col == q.col]

/-- `PropFront` -/
def propFront (i : String) (s : ScannerState) : Bool :=
  decide (topWidth s < (surf i s).col) &&
    (!(parkOf s == .streamStart || parkOf s == .documentStart) || (levelsOf s).isEmpty)

/-- the state in front of a flow step: 0 an opener or a `,`, 1 a `:`, 2 a `?`, 3 a finished node, 4 a property, 5 other -/
def flowCls (s : ScannerState) : Nat :=
  if lastIs s entryOpen then 0 else if lastIs s (· == .value) then 1 else if lastIs s (· == .key) then 2
  else if lastIs s finished then 3 else if lastIs s (·.isNodeProperty) then 4 else 5

def bump (t : Array (Array Nat)) (r c : Nat) (b : Bool) : Array (Array Nat) :=
  if b then t.modify r (·.modify c (· + 1)) else t

/-- Alias steps inside flow, per class of `flowCls`: steps; a fact of `FlowFacts` false; the twin in front; of them the
`*` not where the separations end; the twin lost behind; lost at a member; the twin in front at a member. -/
def flowRow (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 6 (Array.replicate 7 0)
  for i in rows do
    for (s, s') in (steps i).1 do
      if s.flowLevel != 0 && (aliasAt s s').isSome then
        let k := flowCls s
        t := bump (bump t k 0 true) k 1 ((flowFacts i s s').contains false)
        if P868B.cursorB i s then
          let lost := !P868B.cursorB i s'
          let mem := (k == 2 || lost) && !(Tests.TraceEnum.traces i).isEmpty
          t := bump (bump (bump (bump (bump t k 2 true) k 3 (!starAt i s)) k 4 lost) k 5 (lost && mem)) k 6 mem
  return t.toList.map (·.toList)

/-- `AliasFlowExplicit`: alias steps behind a flow `?` of a member with `Owed`'s twin in front; the twin lost behind. -/
def explicitRow (rows : List String) : Nat × Nat := Id.run do
  let mut n := 0; let mut x := 0
  for i in rows do
    for (s, s') in (steps i).1 do
      if s.flowLevel != 0 && (aliasAt s s').isSome && lastIs s (· == .key) then
        if P868B.owedB i s && !(Tests.TraceEnum.traces i).isEmpty then
          n := n + 1; x := x + (!P868B.cursorB i s').toNat
  return (n, x)

/-- Alias steps outside flow behind a property: steps; no key allowed at the preprocessed state; `PropFront` false; a
fact of `PropFacts` false; the twin in front; of them the `*` not where the separations end; the twin lost behind; then,
of the steps with the twin in front, the alias right of the top level, at it, left of it; and a `:` behind the alias. -/
def propRow (rows : List String) : List Nat := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 1 (Array.replicate 11 0)
  for i in rows do
    for (s, s') in (steps i).1 do
      if s.flowLevel == 0 && !(propsOf s).isEmpty then
        if let some p := aliasAt s s' then
          t := bump (bump (bump (bump t 0 0 true) 0 1 (!p.simpleKeyAllowed)) 0 2 (!propFront i s)) 0 3
            ((propFacts i s s').contains false)
          if P868B.cursorB i s then
            let q := skipSep (surf i s); let w := topWidth s
            let colon := ((surf i s').chars.dropWhile fun c => c == ' ' || c == '\t').head? == some ':'
            t := bump (bump (bump (bump (bump (bump (bump t 0 4 true) 0 5 (!starAt i s)) 0 6 (!P868B.cursorB i s')) 0 7
              (decide (w < q.col))) 0 8 (q.col == w)) 0 9 (decide (q.col < w))) 0 10 colon
  return (t.toList.map (·.toList)).headD []

/-- `AliasPropFront`: states outside flow with a property in front; `PropFront` false; off its premise, states outside
flow with none in front at which it is false. -/
def frontRow (rows : List String) : Nat × Nat × Nat := Id.run do
  let mut n := 0; let mut x := 0; let mut o := 0
  for i in rows do
    let (st, last) := steps i
    for s in st.map (·.1) ++ [last] do
      if s.flowLevel == 0 && !(propsOf s).isEmpty then
        n := n + 1; x := x + (!propFront i s).toNat
      else if s.flowLevel == 0 then o := o + (!propFront i s).toNat
  return (n, x, o)

/-- every concatenation of exactly `n` of the words, and of at most `n` -/
def cat (ws : List String) : Nat → List String
  | 0 => [""]
  | n + 1 => (cat ws n).flatMap fun w => ws.map (w ++ ·)
def upTo (ws : List String) (n : Nat) : List String := (List.range (n + 1)).flatMap (cat ws)

/-- the alias inside `[ ]` and `{ }`: behind an opener, a `,`, a `:`, a `?`, a property, a finished node; a `:` behind
it with and without a blank; over lines, tabs, CRLF, a byte-order mark, a comment; closed and unclosed; nested -/
def flowWords : List String := ["*a", "? ", ":", ":b", ",", " ", "\n", "\t", "&b ", "\"q\"", "[", "]", "{", "}"]
def flowSweep : List String := (upTo flowWords 4).flatMap fun w =>
  [("[&a x, ", "]"), ("{&a x: y, ", "}"), ("&a x: [", "]"), ("- &a x\n- {", "}"), ("\uFEFF[&a x, ", "]"), ("[&a x,\r\n", "]"),
   ("[&a x, # c\n", "]")].flatMap fun (f, c) => [f ++ w, f ++ w ++ c]

/-- a property in front of the alias outside flow: an anchor, a tag, both; on the alias's line and on lines before; the
alias a key and no key; left of, at and right of the open level; behind `-`, `?`, `:`, a marker, the stream's start -/
def propWords : List String := ["&b ", "!t ", "&b", "\n", "\n  ", "\n    ", "*a", " : ", ": c", " # c", "- ", "? ", "k: ", "\t", "\r\n"]
def propSweep : List String := (upTo propWords 4).flatMap fun w =>
  ["&a x: " ++ w, "- &a x\n- " ++ w, "? &a x\n: " ++ w, "&a x:\n  " ++ w, "--- &a x\n--- " ++ w, "&a x: y\n" ++ w,
   "&a x:\n  k: " ++ w, "\uFEFF&a x: " ++ w, "&a x\n--- " ++ w]

/-- off `AliasFlowRead`'s premise: behind a flow `?` the twin holds in front of the alias and is lost behind it; no trace -/
def refuter : String := "[&a x, ? *a :b]"

/-- the inputs with an alias step behind a flow `?` at which the twin holds in front and is lost behind -/
def lostBehind (rows : List String) : List String := rows.filter fun i => (steps i).1.any fun (s, s') =>
  s.flowLevel != 0 && (aliasAt s s').isSome && lastIs s (· == .key) && P868B.cursorB i s && !P868B.cursorB i s'

/-- **Finding.**  The 19 inputs of the flow sweep with such a step, none a member: behind a flow `?` the cursor in front
does not give the cursor behind the alias under the current `FlowEntry`, so `AliasFlowExplicit` keeps its membership premise. -/
def lost : List String :=
  (["[&a x, ", "{&a x: y, ", "&a x: [", "- &a x\n- {", "\uFEFF[&a x, ", "[&a x,\r\n", "[&a x, # c\n"].zip ["]", "}", "]", "}", "]", "]", "]"]).flatMap
    (fun (f, c) => [" ", "\t"].map fun b => f ++ "? *a" ++ b ++ ":b" ++ c) ++
  ["[&a x, ? *a\n:b]", "{&a x: y, ? *a\n:b}", "\uFEFF[&a x, ? *a\n:b]", "[&a x,\r\n? *a\n:b]", "[&a x, # c\n? *a\n:b]"]
#guard lost.length == 19 && lost.all fun i => (Tests.TraceEnum.traces i).isEmpty && lostBehind [i] == [i]

def rowSize : Bool := (flowSweep.length, propSweep.length) == (579194, 488169)
def rowFlow : Bool := flowRow flowSweep == [[30668, 0, 3745, 0, 0, 0, 0], [998, 0, 415, 0, 0, 0, 0],
  [2752, 0, 706, 0, 19, 0, 684], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]]
def rowRefuter : Bool := (flowRow [refuter]).getD 2 [] == [1, 0, 1, 0, 1, 0, 0] && (lostBehind flowSweep).length == 19 &&
  (lostBehind flowSweep).all lost.contains
def rowExplicit : Bool := explicitRow flowSweep == (684, 0)
def rowProp : Bool := propRow propSweep == [254, 0, 0, 0, 66, 0, 0, 33, 27, 6, 66] && propRow flowSweep == List.replicate 11 0
def rowFront : Bool := frontRow (flowSweep ++ propSweep) == (853247, 0, 1067363)

end Tests.AdversarialInstantiation.P930
