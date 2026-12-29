module

public import Tests.AdversarialInstantiation.PlainPieceRows
public meta import Tests.AdversarialInstantiation.PlainPieceRows
public import Tests.AdversarialInstantiation.LoopFactCollect
public import Tests.AdversarialInstantiation.PlainHeadRows
public meta import Tests.AdversarialInstantiation.PlainHeadRows
public meta import Tests.AdversarialInstantiation.LoopFactCollect

/-! Item 1023, the pricing step: the columns of `P1023R.cols` pinned on small inputs.  The predictions are in the
item's entry of `DOCS.md`, committed before this file; `PlainPieceTie.lean` says what a column shows of its
constant. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1023
open Tests.AdversarialInstantiation.P1023R (row names nCols lastRow)
open Tests.AdversarialInstantiation.P1021 (pairs)
open Tests.AdversarialInstantiation.P1022 (members others none_)

/-- per column `[asked, false]` members, `[asked, false]` non-members -/
def read (rows : List String) : List (List Nat) := (row rows).1
/-- per input, per column `[asked, false]` over its steps, members and non-members together -/
def per (rows : List String) : List (List (List Nat)) :=
  rows.map fun i => (read [i]).map fun x => [x.getD 0 0 + x.getD 2 0, x.getD 1 0 + x.getD 3 0]

/-- the flow inputs of the mandate -/
def flows : List String := ["[a: b]", "[a\nb]", "{a: b, c}", "[a,\nb]: c", "[? a: b]"]
/-- a plain behind a quoted scalar, behind a property, across a break inside flow, at a character `CP` excludes -/
def extras : List String := ["\"a\" b: c", "&x a:b\nc", "&x a: b", "[a:x\nb]", "[a\nb: c]", "::", "-a", "a:b\nc"]
/-- the columns false at some step of one input -/
def falseAt (i : String) : List Nat :=
  ((per [i]).getD 0 []).zipIdx.filterMap fun (x, j) => if x.getD 1 0 > 0 then some j else none
/-- columns 0 to 13 (the step, `NoStructPlain`, `CP`, `KeptPlain`, `AcrossPlain`, `PossiblePlain`, `ColPlain`, bare
`AllowedPlain`, `KeySavedE`'s conclusion, its two readings where false, the refuter, the control, `AllowedPlain`
under a key) -/
def head14 (rows : List String) : List (List Nat) := (read rows).take 14
def z : List Nat := [0, 0, 0, 0]

/-- the four pairs, 7 plain steps: the pieces false at none; `CP` false at `::` and `? ::`; `KeySavedE`'s conclusion
false at `a⏎a`, where the line moved and the reader builds no key; 2 steps with a key built, the conclusion true -/
def rowPairs : Bool := head14 pairs == [[7, 0, 0, 0], [7, 0, 0, 0], [7, 2, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0],
    [7, 0, 0, 0], [7, 0, 0, 0], [7, 0, 0, 0], [7, 1, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0], [2, 0, 0, 0], [2, 0, 0, 0],
    [2, 0, 0, 0]] && (read pairs).drop 14 == List.replicate 10 z &&
  pairs.map falseAt == [[], [2], [8], [], [], [], [], [2]]
#guard rowPairs
/-- sixteen members, 26 plain steps: the conclusion false at 3 members' steps and 1 non-member's, each with the line
moved and no key built; 8 steps with a key built to a `:` that ends, 10 to any `:` where `KeySaved`'s is false at 1 -/
def rowMembers : Bool := head14 members == [[25, 0, 1, 0], [25, 0, 1, 0], [25, 0, 1, 0], [25, 0, 1, 0], [25, 0, 1, 0],
    [25, 0, 1, 0], [25, 0, 1, 0], [25, 0, 1, 0], [25, 3, 1, 1], [3, 0, 1, 0], [3, 0, 1, 0], [8, 0, 0, 0], [10, 1, 0, 0],
    [8, 0, 0, 0]] && (read members).drop 14 == List.replicate 10 z
#guard rowMembers
/-- nine inputs with no trace, 11 plain steps -/
def rowOthers : Bool := head14 others == [[2, 0, 9, 0], [2, 0, 9, 0], [2, 0, 9, 0], [2, 0, 9, 0], [2, 0, 9, 0],
    [2, 0, 9, 0], [2, 0, 9, 0], [2, 0, 9, 0], [2, 1, 9, 1], [1, 0, 1, 0], [1, 0, 1, 0], [0, 0, 5, 0], [1, 0, 5, 0],
    [0, 0, 5, 0]] && (read others).drop 14 == List.replicate 10 z
#guard rowOthers
/-- the empty input and three with no plain step: nothing asked -/
def rowNone : Bool := read none_ == List.replicate nCols z
#guard rowNone
/-- the five flow inputs, 10 plain steps, none outside flow: `FlowStop` false at none; the line moves at `[a⏎b]`
(columns 17, 18); `FlowKeySaved` is false at `[? a: b]` (columns 20, 21), a member, with a key built -/
def rowFlows : Bool := (read flows).drop 16 == [[8, 0, 2, 0], [8, 1, 2, 0], [8, 1, 2, 0], [3, 0, 0, 0], [3, 1, 0, 0],
    [3, 1, 0, 0], z, [8, 0, 2, 0]] &&
  (read flows).take 2 == [[8, 0, 2, 0], [8, 0, 2, 0]] && flows.map falseAt == [[], [17, 18], [], [], [20, 21]]
#guard rowFlows
/-- eight more: a property in front (`AllowedPlain` false, column 22; `PropKey`'s conclusion false at `&x a:b⏎c`,
column 14, and true under a `:` that ends, column 15); a break inside flow; `CP` false at `::` and `-a`; the
control `a:b⏎c` (`KeySaved` false, `KeySavedE`'s hypothesis not met) -/
def rowExtras : Bool := extras.map falseAt == [[], [14, 22], [22], [17, 18, 21], [17, 18], [2], [2], [8, 12]] &&
  (read extras).getD 11 [] == [1, 0, 0, 0] && (read extras).getD 15 [] == [1, 0, 0, 0]
#guard rowExtras
/-- the last states: inputs, rejected at the last state, a step behind it -/
def rowLast : Bool := [pairs, members, others, none_, flows, extras].map lastRow ==
  [[8, 0, 0], [16, 1, 0], [9, 5, 0], [4, 0, 0], [5, 1, 0], [8, 2, 0]]
#guard rowLast
#guard names.length == nCols

/-! ## `Hd CP`: the bare plain steps by content character (`PlainHeadRows.lean`) -/

/-- the classes with a step, as `(class + 8 if a non-member's, columns)`, and `P1023H.otherRow` -/
def heads (rows : List String) : List (Nat × List Nat) × List Nat :=
  (((P1023H.row rows).1.zipIdx.filter fun (r, _) => r.getD 0 0 > 0).map fun (r, k) => (k, r), P1023H.otherRow rows)
/-- a plain at each character `CP` excludes and a blank, a marker or a `%` in its place -/
def headInputs : List String := ["-a", "::", "?a", ".a", "-a: b", "- -a", "? ::", "---a", "...a", ". .", "-\ta",
  "...", "---", "%a", "- %a", "-"]
/-- the four pairs: `CP` fails at the 2 steps at `:` (`::`, `? ::`), both on the cursor twin and a first key;
`PlainHead` false at 0 of 7; of 6 bare steps that are not plain `PlainHead` holds at 0 -/
def rowHeadPairs : Bool := heads pairs == ([(1, [2, 0, 0, 0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0]),
  (7, [5, 0, 0, 0, 0, 5, 0, 1, 4, 5, 0, 0, 0, 0, 0, 0])], [6, 0, 8, 0, 0])
#guard rowHeadPairs
/-- sixteen members, nine inputs with no trace, four with no plain step: `PlainHead` false at 0 of 26 and 11 -/
def rowHeadSmall : Bool := [members, others, none_].map heads ==
  [([(7, [25, 0, 0, 0, 0, 25, 1, 11, 13, 17, 7, 1, 0, 0, 0, 0]), (15, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])],
     [14, 1, 16, 1, 0]),
   ([(7, [2, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0]), (15, [9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0])],
     [7, 3, 9, 5, 2]),
   ([], [0, 0, 4, 0, 0])]
#guard rowHeadSmall
/-- a plain at `-`, `:`, `?`, `.`: one step each, of a member, on the cursor twin, `PlainHead` true, at no document
marker; a blank behind the indicator, a marker, a `%`: no plain step -/
def rowHeadChars : Bool := headInputs.map (fun i => ((heads [i]).1.map fun (k, r) => (k, r.take 6 ++ r.drop 15))) ==
  [[(0, [1, 0, 0, 0, 0, 1, 0])], [(1, [1, 0, 0, 0, 0, 1, 0])], [(2, [1, 0, 0, 0, 0, 1, 0])], [(3, [1, 0, 0, 0, 0, 1, 0])],
   [(0, [1, 0, 0, 0, 0, 1, 0]), (7, [1, 0, 0, 0, 0, 1, 0])], [(0, [1, 0, 0, 0, 0, 1, 0])], [(1, [1, 0, 0, 0, 0, 1, 0])],
   [(0, [1, 0, 0, 0, 0, 1, 0])], [(3, [1, 0, 0, 0, 0, 1, 0])], [(3, [1, 0, 0, 0, 0, 1, 0])], [(7, [1, 0, 0, 0, 0, 1, 0])],
   [], [], [], [], []]
#guard rowHeadChars
#guard P1023H.names.length == P1023H.nCols
/-- `ColFloor.Behind` and the offset bound behind the bare plain steps: false at none; `Behind` holds with the saved
line not the cursor's at `a⏎a` (1 of the pairs' 7, 3 and 1 of the members' 25 and 1, 1 and 1 of the others' 2 and 9), and
with the saved column not the preprocessed one's nowhere on these; a key is possible behind every one of the steps -/
def rowBehind : Bool := [pairs, members, others, none_, ["a\na"], ["a: b"]].map P1023H.behindRow ==
  [[7, 7, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [25, 25, 0, 0, 3, 0, 1, 1, 0, 0, 1, 0], [2, 2, 0, 0, 1, 0, 9, 9, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
#guard rowBehind

/-! ## `PlainHeadAt` and `MarkerFreeAt`: the plain arm's conclusions, at every state (`P1023H.atRow`) -/

/-- the rows with a state, as `(row of P1023H.ctxNames, columns P1023H.atNames)` -/
def ats (rows : List String) : List (Nat × List Nat) :=
  ((P1023H.atRow rows).1.zipIdx.filter fun (r, _) => r.any (· > 0)).map fun (r, k) => (k, r)
/-- the four pairs, sixteen members, nine inputs with no trace, four with no plain step, five flow inputs: `PlainHead`
false at 0 of the 7, 27, 13, 0, 10 states the plain arm takes; a document marker at 1 of the members' and 2 of the
others', none of them a step of the scanner's plain arm -/
def rowAtSmall : Bool := [pairs, members, others, none_, flows].map ats ==
  [[(0, [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0])],
   [(0, [26, 0, 1, 25, 0, 0, 0, 0, 1, 0, 0]), (3, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(0, [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]), (3, [11, 0, 2, 9, 0, 0, 0, 0, 2, 0, 0])], [],
   [(2, [8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]), (5, [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0])]]
#guard rowAtSmall
/-- `?a` and the flow heads `[-a]`, `[:a]`, `[?a]`: one plain step each, `PlainHead` true, no marker -/
def rowAtHeads : Bool := ["?a", "[-a]", "[:a]", "[?a]"].map (fun i => ats [i]) ==
  [[(0, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])], [(2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])], [(2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])]]
#guard rowAtHeads
/-- **`MarkerFreeAt` is false as stated**: at `...`, `---` and `--- a` the plain arm takes the preprocessed state
somewhere (`armB`, so `Arm.plain.At p c s'` for some `s'`) at a document marker; the scanner's step there is not the
plain arm's.  `.a`, ` ...`, `..`, `...a`: one plain step, at no marker. -/
def rowAtMarks : Bool := ["...", ".a", "---", " ...", "..", "...a", "--- a"].map (fun i => ats [i]) ==
  [[(0, [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0])], [(0, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(0, [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0])], [(0, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(0, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])], [(0, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(0, [2, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0])]]
#guard rowAtMarks
/-- a marker inside flow at a state with no step behind (`[⏎...⏎]`); a marker behind a plain (`a⏎...`); `...` off the
margin and inside flow, a plain behind a property at `-` and `:`, a `%` behind a key: no marker, `PlainHead` true;
` %a`, `[-,a]`, `[- a]`: the plain arm takes no state -/
def rowAtMore : Bool := ["[\n...\n]", "a\n...", "- ...", "[...]", "!t -a", "&x :a", "a: %b", " %a", "[-,a]", "[- a]"].map
    (fun i => ats [i]) ==
  [[(5, [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0])], [(0, [2, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0])],
   [(0, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])], [(2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(1, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])], [(1, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])],
   [(3, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])], [], [], []]
#guard rowAtMore
#guard P1023H.atNames.length == P1023H.nAt

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1022.collect
  let state ← IO.mkRef ({ category := "P1023" } : Tests.TestCollector)
  check state "P1023 P the four pairs, 7 plain steps: the pieces false at 0; `KeySavedE`'s conclusion false at `a⏎a`, no key built there" rowPairs
  check state "P1023 M sixteen members, 26 plain steps: the conclusion false at 4, the line moved and no key built at each; 8 keys built, 0 false" rowMembers
  check state "P1023 O nine inputs with no trace, 11 plain steps: the conclusion false at 2, no key built at either" rowOthers
  check state "P1023 N the empty input and three with no plain step: 0 asked" rowNone
  check state "P1023 F five flow inputs, 10 plain steps: `FlowStop` false at 0; `FlowKeySaved` false at `[? a: b]` with a key built" rowFlows
  check state "P1023 X a property in front, a break inside flow, `CP` false at `::` and `-a`, the control `a:b⏎c`" rowExtras
  check state "P1023 L the last states: no step behind any" rowLast
  check state "P1023 HP the four pairs: `CP` fails at 2 plain steps (`::`, `? ::`), `PlainHead` at 0 of 7" rowHeadPairs
  check state "P1023 HS sixteen members, nine inputs with no trace: `PlainHead` false at 0 of 26 and 11 plain steps" rowHeadSmall
  check state "P1023 HC a plain at `-` `:` `?` `.`: on the cursor twin, `PlainHead` true, no marker; none at a blank, a marker, `%`" rowHeadChars
  check state "P1023 B `ColFloor.Behind` behind the bare plain steps: false at 0; true with the saved line not the cursor's at `a⏎a`" rowBehind
  check state "P1023 AS `PlainHeadAt`: `PlainHead` false at 0 of the states the plain arm takes on the pairs, members, others, flow inputs" rowAtSmall
  check state "P1023 AH `?a`, `[-a]`, `[:a]`, `[?a]`: one plain step each, `PlainHead` true, no marker" rowAtHeads
  check state "P1023 AM `MarkerFreeAt` false as stated at `...`, `---`, `--- a` (the scanner's step is not the plain arm's); `.a`, ` ...`, `..`, `...a` at no marker" rowAtMarks
  check state "P1023 AX a marker inside flow at a last state, behind a plain; none off the margin, behind a property, at `%`" rowAtMore
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P1023
