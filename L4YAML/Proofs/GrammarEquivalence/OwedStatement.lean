module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepFacts
public import L4YAML.Proofs.Serialization.TraceOf.Document
public import L4YAML.Proofs.Scanner.FlowReplay

/-!
# The forward `scans` relation `Owed`, STATED (item 868)

Item 847 tested a Bool twin of the relation a member's scan keeps (`scansweep --owed-split`): one
cursor relation, at a state and at the state its pending node started from.  Here it is a `Prop` over
the trace grammar's own relations.  Every index is the input, a projection of the scanner state, or a
surface position bound by the existential; there is no index over the scan's history.

* `IndentReplay`, `FlowReplay`: the two stacks are a replay of the token array.  Decidable.
  Both are the library's (`L4YAML/Proofs/Scanner/IndentReplay.lean`, `FlowReplay.lean`), proved along `ScanPrefix`.
* `Cursor`: from the cursor, the park's production (`Head`), then the open levels' tails innermost
  first (`Tails`), then the rest of the stream (`Rest`), read the input to its end.  Not decidable;
  `scansweep --owed-prop` decides a Bool twin written against the same projections.
* `rewind`: the state at the pending node's start, a function of the input and the state.

* `OwedSeed`, `OwedStep`, `OwedStop`: what a proof would show of `Owed` along `ScanPrefix`.

Restated by item 888: `parkOf` passes over a directive's token, and `FlowEntry` reads the `:` behind a
flow `?` (`flowExplicitOpen`, a projection of the input and the tokens) as a mapping's.

Only the two replays are proved (in the library, along `ScanPrefix`; `owed_indent` and `owed_flow` pay the `indents` and `flow` fields); `Owed` and its three steps are stated.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedStatement
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix scanSeed SideContentRest)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.FlowReplay (flowReplay FlowReplay)
open L4YAML.Tests.Guards.PositionalStepFacts (PT replay cursorOf IndentKinds IndentCols)

/-! ## The two stacks as replays of the token array -/

/- `IndentReplay` is the library's (`L4YAML/Proofs/Scanner/IndentReplay.lean`), proved along a scan prefix there. -/
export L4YAML.Proofs.IndentReplay (IndentReplay)

/-! ## Projections of the state -/

/-- The characters of the input from byte `off`. -/
def dropBytes : List Char → Nat → List Char
  | c :: r, n => if n = 0 then c :: r else dropBytes r (n - c.utf8Size)
  | [], _ => []

/-- The surface position at byte `off`, at column `col`. -/
def surfAt (i : String) (off col : Nat) : SurfPos := ⟨dropBytes i.toList off, col⟩

/-- The cursor's surface position. -/
def surf (i : String) (s : ScannerState) : SurfPos := surfAt i s.offset s.col

/-- The character at byte `off`. -/
def charAt (i : String) (off : Nat) : Option Char := (dropBytes i.toList off).head?

/-- The character in front of byte `off`. -/
def charBefore (i : String) (off : Nat) : Option Char :=
  (i.toList.take (i.toList.length - (dropBytes i.toList off).length)).getLast?

/-- The innermost open level's width, 0 with none open. -/
def topWidth (s : ScannerState) : Nat := ((levelsOf s).head?.map (·.width)).getD 0

def finished : YamlToken → Bool
  | .scalar .. | .alias _ | .flowSequenceEnd | .flowMappingEnd => true
  | _ => false

def isReal (t : PT) : Bool := t.val != .placeholder && t.val != .blockEnd

/-- The tokens that are no placeholder and no block end, last first. -/
def realToks (s : ScannerState) : List PT := s.tokens.toList.reverse.filter isReal

/-- The tokens in front of the last node of a reversed token list. -/
def afterNode : List PT → Nat → List PT
  | t :: r, d =>
    let d := match t.val with
      | .flowSequenceEnd | .flowMappingEnd => d + 1
      | .flowSequenceStart | .flowMappingStart => d - 1
      | _ => d
    if d == 0 then r else afterNode r d
  | [], _ => []

/-- How many real tokens stand in front of the pending node (its properties, then a scalar, an alias
or a closed flow collection). -/
def target (s : ScannerState) : Nat :=
  let real := realToks s
  let body := if (real.head?.map (finished ·.val)).getD false then afterNode real 0 else real
  (body.dropWhile (·.val.isNodeProperty)).length

/-- A node is pending: properties or a finished node end the real tokens. -/
def Pending (s : ScannerState) : Prop := target s ≠ (realToks s).length
instance (s : ScannerState) : Decidable (Pending s) := by unfold Pending; infer_instance

/-- The prefix through the `k`-th real token. -/
def cutAt : List PT → Nat → List PT
  | _, 0 => []
  | t :: r, k + 1 => t :: cutAt r (if isReal t then k else k + 1)
  | [], _ => []

/-- The state at the pending node's start, off the input and the state: the tokens in front of the
node, the levels they leave open, the cursor behind the last of them when it is an indicator, a marker
or a flow bracket, and otherwise the start of the node's line when that is a later one; no simple key. -/
def rewind (i : String) (s : ScannerState) : Option ScannerState :=
  if target s = (realToks s).length then none else
  let pre := cutAt s.tokens.toList (target s)
  match pre.getLast? with
  | none => none
  | some last =>
    let width : Option Nat := match last.val with
      | .value | .blockEntry | .key | .flowEntry | .flowSequenceStart | .flowMappingStart
      | .flowSequenceEnd | .flowMappingEnd => some 1
      | .documentStart | .documentEnd => some 3
      | .streamStart => some 0
      | _ => none
    let node := (s.tokens.toList.drop pre.length).find? isReal
    let lineStart : Option Nat := node.bind fun t =>
      if t.pos.line > last.pos.line then some (t.pos.offset - t.pos.col) else none
    (match width with | some wd => some (last.pos.offset + wd) | none => lineStart).map fun off =>
      { s with tokens := pre.toArray, offset := off, line := (cursorOf i off).1, col := (cursorOf i off).2,
               indents := (#[{ column := -1, isSequence := false }] : Array IndentEntry) ++
                 ((replay pre.toArray).map fun (cq : Int × Bool) =>
                   ({ column := cq.1, isSequence := cq.2 } : IndentEntry)).toArray,
               simpleKey := { s.simpleKey with possible := false } }

/-- The last `.key` at column `w` sits on a `?` and is not the start of the token behind it. -/
def explicitKey (i : String) (s : ScannerState) (w : Nat) : Bool :=
  let rev := s.tokens.toList.reverse
  let after := rev.takeWhile fun t => !(t.val == .key && t.pos.col == w)
  ((rev.drop after.length).head?.map fun k => charAt i k.pos.offset == some '?' &&
    (after.getLast?.map (·.pos.offset != k.pos.offset)).getD true).getD false

/-- The mapping level of width `w` holds a `?` entry with no `:` yet. -/
def explicitOpen (i : String) (s : ScannerState) (w : Nat) : Bool :=
  let rev := s.tokens.toList.reverse
  let after := rev.takeWhile fun t => !(t.val == .key && t.pos.col == w)
  explicitKey i s w && !after.any fun t => t.val == .value && t.pos.col == w

/-- What the cursor is parked behind. -/
inductive Park where
  | streamStart | documentStart | documentEnd | directive | value | blockEntry | key | finished | other
deriving DecidableEq, Repr

/-- The properties directly in front of the cursor, last first. -/
def propsOf (s : ScannerState) : List PT :=
  (s.tokens.toList.reverse.takeWhile fun t => t.val.isNodeProperty || t.val == .placeholder).filter
    (·.val.isNodeProperty)

def isDirective : YamlToken → Bool
  | .versionDirective .. | .tagDirective .. => true
  | _ => false

/-- The park: the last token that is no property (and no placeholder), a pending directive run apart:
behind a directive's token, or behind the placeholders a reserved directive leaves, with no property. -/
def parkOf (s : ScannerState) : Park :=
  let toks := s.tokens.toList.reverse
  let props := propsOf s
  let behind := toks.dropWhile fun t => t.val.isNodeProperty || (t.val == .placeholder && !props.isEmpty)
  let real := behind.filter (·.val != .placeholder)
  let named : Option YamlToken → Park := fun
    | some YamlToken.streamStart => .streamStart
    | some YamlToken.documentStart => .documentStart
    | some YamlToken.documentEnd => .documentEnd
    | some YamlToken.value => .value
    | some YamlToken.blockEntry => .blockEntry
    | some YamlToken.key => .key
    | some v => if finished v then .finished else .other
    | none => .other
  let p := named (real.head?.map (·.val))
  let start := fun (q : Park) => q == .streamStart || q == .documentEnd
  if (real.head?.map (isDirective ·.val)).getD false then
    if props.isEmpty && start (named ((real.dropWhile (isDirective ·.val)).head?.map (·.val))) then .directive
    else .other
  else if start p && props.isEmpty &&
      (toks.head?.map fun (t : PT) => t.val == .placeholder).getD false then .directive else p

/-- A simple key is saved on the cursor's line. -/
def keyOk (s : ScannerState) : Bool := s.simpleKey.possible && s.simpleKey.pos.line == s.line

/-! ## The grammar side -/

def Here : TRel := fun a b e => b = a ∧ e = []
def Nope : TRel := fun _ _ _ => False
def Guard (p : Prop) (P : TRel) : TRel := fun a b e => p ∧ P a b e
def RSeq (P Q : SurfPos → SurfPos → Prop) : SurfPos → SurfPos → Prop := fun a b => ∃ m, P a m ∧ Q m b

/-- A block value: a node one deeper, or nothing but comments. -/
def Val (n : Nat) : TRel := TAlt (TBlockNode (n + 1) .blockOut) (Lift SSLComments)

/-- Behind an implicit key at column `k`: its `:`, the value, the mapping's other entries. -/
def ColonVal (k : Nat) : TRel :=
  TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':'))) (TSeq (Val k) (TCompactMapTail k))

/-- Behind an implicit key's properties: the key's content, its `:`, the value, the other entries. -/
def PropKey (k : Nat) : TRel :=
  TSeq (Lift SSeparateInLine) (TSeq (TFlowNode 0 .blockKey) (TSeq (Lift (GOpt SSeparateInLine))
    (TSeq (Lift (GLit ':')) (TSeq (Val k) (TCompactMapTail k)))))

/-- Behind a finished node: nothing (at a line start or the end), comments, or a comment's text
behind a blank. -/
def Done (blank : Bool) : TRel := fun a b e =>
  e = [] ∧ (b = a ∨ SSLComments a b ∨
    (blank = true ∧ RSeq SCNbCommentText (RSeq SBComment (GStar SLComment)) a b)) ∧
  (b ≠ a ∨ a.chars = [] ∨ a.col = 0)

/-- Behind a `?` whose `:` is still owed at width `w`: the `:` at the level's column and its value. -/
def ExplicitValue (w : Nat) : TRel := fun a b e =>
  ∃ a₁ a₂, SIndent w a a₁ ∧ GLit ':' a₁ a₂ ∧ BlockExplicitValueAt a₂ ∧ TBlockIndented w .blockOut a₂ b e

/-- The production owed by the park outside flow, with no property in front of the cursor. -/
def Node (i : String) (s : ScannerState) : TRel :=
  let w := topWidth s
  match parkOf s with
  | .streamStart =>
    if (propsOf s).isEmpty then TSeq (Lift SLDocumentPrefix) (TOpt TLAnyDocument) else TLBareDocument
  | .documentStart => TLExplicitBody
  | .documentEnd =>
    if (propsOf s).isEmpty then TSeq (Lift SSLComments) (TSeq (Lift (GStar SLComment)) (TOpt TLAnyDocument))
    else TLBareDocument
  | .directive =>
    TSeq (Lift fun a b => GStar SLComment a b ∨ SSLComments a b) (TSeq (TStar TLDirective)
      (TSeq (Lift SCDirectivesEnd) TLExplicitBody))
  | .value => if explicitKey i s w then TBlockIndented w .blockOut else Val w
  | .blockEntry => TBlockIndented w .blockIn
  | .key => TBlockIndented w .blockOut
  | .finished | .other => Nope

/-- The park's production behind a property: no compact collection, those stand directly behind the indicator. -/
def PropNode (i : String) (s : ScannerState) : TRel :=
  let w := topWidth s
  match parkOf s with
  | .blockEntry => TAlt (TBlockNode (w + 1) .blockIn) (Lift SSLComments)
  | .value | .key => Val w
  | _ => Node i s

/-- The head outside flow. -/
def BlockHead (i : String) (s : ScannerState) : TRel :=
  let w := topWidth s
  let k := s.simpleKey.pos.col
  let blank := (charBefore i s.offset).any fun c => c == ' ' || c == '\t'
  let key : TRel := Guard (keyOk s = true) (ColonVal k)
  if (propsOf s).isEmpty then
    if parkOf s = .finished then TAlt (Done blank) key else Node i s
  else
    let n := if (levelsOf s).isEmpty then 0 else w + 1
    -- the node's content on a later line
    let content : TRel := fun a b e => ∃ a₁ a₂, SSeparate n .flowOut a a₁ ∧ TopTabOk n a a₁ ∧
      TFlowNode n .flowOut a₁ a₂ e ∧ SSLComments a₂ b
    -- the collection the properties belong to, on the later lines
    let n₀ := if parkOf s = .streamStart ∨ parkOf s = .documentStart then 0 else w + 1
    let nSeq := if parkOf s = .value ∨ parkOf s = .key then n₀ - 1 else n₀
    let coll : TRel := fun a b e => ∃ a₁ m, SSLComments a a₁ ∧
      (TBlockSeqEntries (nSeq + m) a₁ b e ∨ TBlockMapEntries (n₀ + m) a₁ b e)
    let next := ((surf i s).chars.dropWhile fun c => c == ' ' || c == '\t').head?
    Guard (next ≠ some '*')
      (TAlt (Done blank) (TAlt content (TAlt coll (TAlt (PropNode i s)
        -- last: the `:` and value of an empty implicit key, at the saved key's column
        (TAlt (Guard (keyOk s = true) (PropKey k)) key)))))

/-- The position of the outermost open flow collection's first token: its opener, or the first of
the properties on the opener's line in front of it. -/
def flowStart (s : ScannerState) : YamlPos :=
  let fwd := (realToks s).reverse
  let rec outer : List PT → Nat → List PT → List PT
    | t :: r, d, acc => match t.val with
      | .flowSequenceStart | .flowMappingStart => outer r (d + 1) (if d == 0 then t :: r else acc)
      | .flowSequenceEnd | .flowMappingEnd => outer r (d - 1) acc
      | _ => outer r d acc
    | [], _, acc => acc
  let fromOpen := outer fwd 0 []
  let before := (fwd.take (fwd.length - fromOpen.length)).reverse
  let line₀ := (fromOpen.head?.map (·.pos.line)).getD 0
  let front := before.dropWhile fun t => t.val.isNodeProperty && t.pos.line == line₀
  ((before.take (before.length - front.length)).getLast?.map (·.pos)).getD
    ((fromOpen.head?.map (·.pos)).getD default)

/-- The last real token is a quoted scalar or a closed flow collection: its `:` needs no separation. -/
def jsonLast (i : String) (s : ScannerState) : Bool :=
  match (realToks s).head? with
  | some t => match t.val with
    | .flowSequenceEnd | .flowMappingEnd => true
    | .scalar .. => (charAt i t.pos.offset).any fun ch => ch == '"' || ch == '\''
    | _ => false
  | none => false

section Flow
variable (n : Nat) (c : YamlContext)

def OSep : TRel := Lift (GOpt (SSeparate n c))
def OptT (P : TRel) : TRel := TAlt Here P

/-- A `:` and its optional value inside flow. -/
def FlowColonVal : TRel :=
  TSeq (OSep n c) (TSeq (Lift (GLit ':')) (OptT (TSeq (OSep n c) (TFlowNode n c))))

def Close (isSeq : Bool) : TRel := Lift (GLit (if isSeq then ']' else '}'))

/-- The rest of a flow collection behind one of its entries. -/
def FlowTail (isSeq : Bool) : TRel :=
  let entries := if isSeq then TFlowSeqEntries n c else TFlowMapEntries n c
  TSeq (OSep n c) (TAlt (Close isSeq) (TSeq (Lift (GLit ',')) (TSeq (OSep n c)
    (TAlt (Close isSeq) (TSeq entries (Close isSeq))))))

/-- The enclosing collections, innermost first: each may take a `:` and value behind the collection
closed inside it, then its own rest. -/
def FlowOuter : List Bool → TRel
  | [] => Here
  | b :: r => TSeq (OptT (FlowColonVal n c)) (TSeq (FlowTail n c b) (FlowOuter r))

/-- The innermost open flow collection's current entry, nested collections left out, last first. -/
def entryToks : List PT → Nat → List PT
  | t :: r, d => match t.val with
    | .flowSequenceEnd | .flowMappingEnd => entryToks r (d + 1)
    | .flowSequenceStart | .flowMappingStart => if d = 0 then [] else entryToks r (d - 1)
    | .flowEntry => if d = 0 then [] else entryToks r d
    | _ => if d = 0 then t :: entryToks r d else entryToks r d
  | [], _ => []

/-- The current flow entry starts at a `?` and holds no `:` yet. -/
def flowExplicitOpen (i : String) (s : ScannerState) : Bool :=
  let e := entryToks (realToks s) 0
  (e.getLast?.map fun k => k.val == .key && charAt i k.pos.offset == some '?').getD false &&
    !e.any (·.val == .value)

/-- The innermost collection's entry at the cursor, by the last real token, and the collection
closed with no entry. -/
def FlowEntry (i : String) (s : ScannerState) (top : Bool) : TRel × TRel :=
  let node := TFlowNode n c
  let whole := TSeq (OSep n c) (if top then TFlowSeqEntry n c else TFlowMapEntry n c)
  let val : TRel := OptT (TSeq (if jsonLast i s then OSep n c else Lift (SSeparate n c)) node)
  -- in a sequence an implicit pair's key and `:` are on one line; behind `?` the `:` is as in a mapping
  let colonHere : TRel :=
    if top && !flowExplicitOpen i s then Guard (keyOk s = true) (TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':'))) val)
    else TSeq (OSep n c) (TSeq (Lift (GLit ':')) val)
  -- behind a finished node and a blank, a comment may run to the line's end in front of the tail
  let lead : TRel :=
    if (charBefore i s.offset).any fun c => c == ' ' || c == '\t' then
      OptT (Lift (RSeq SCNbCommentText (RSeq SBComment (GStar SLComment))))
    else Here
  match (((realToks s).head?.map (·.val)) : Option YamlToken) with
  | some YamlToken.flowSequenceStart | some YamlToken.flowMappingStart | some YamlToken.flowEntry =>
    (whole, TSeq (OSep n c) (Close top))
  | some YamlToken.value => (OptT (TSeq (OSep n c) node), Nope)
  | some v =>
    if finished v then (TSeq lead (OptT colonHere), Nope)
    else (TAlt Here (TAlt (TSeq (OSep n c) (TSeq node (OptT (FlowColonVal n c)))) (FlowColonVal n c)), Nope)
  | none => (TAlt Here (TAlt (TSeq (OSep n c) (TSeq node (OptT (FlowColonVal n c)))) (FlowColonVal n c)), Nope)

/-- The open flow collections from the cursor to the outermost one's close. -/
def FlowInner (i : String) (s : ScannerState) : List Bool → TRel
  | [] => Nope
  | top :: rest =>
    TSeq (TAlt (TSeq (FlowEntry n c i s top).1 (FlowTail n c top)) (FlowEntry n c i s top).2)
      (FlowOuter n c rest)
end Flow

/-- The head inside flow: the open collections, then what follows the outermost one, read as a node
(`flowIn`) or as an implicit key at its start's column (`flowKey`). -/
def FlowHead (i : String) (s : ScannerState) : TRel :=
  let n := if (levelsOf s).isEmpty then 0 else topWidth s + 1
  let stack := s.flowStack.toList.reverse
  let k := (flowStart s).col
  TAlt
    (TSeq (FlowInner n .flowIn i s stack) fun a b e =>
      e = [] ∧ (SSLComments a b ∨ (b = a ∧ (a.chars = [] ∨ a.col = 0))))
    (TSeq (FlowInner n .flowKey i s stack) (ColonVal k))

/-- The park's production at the cursor. -/
def Head (i : String) (s : ScannerState) : TRel :=
  if s.flowLevel = 0 then BlockHead i s else FlowHead i s

/-- One open level's tail; a mapping level with a `?` and no `:` yet may take its `:` and value first. -/
def LevelTail (i : String) (s : ScannerState) (e : FrameLevel) : TRel :=
  if e.isSeq then TCompactSeqTail e.width
  else if explicitOpen i s e.width then TSeq (OptT (ExplicitValue e.width)) (TCompactMapTail e.width)
  else TCompactMapTail e.width

/-- The open levels' tails, innermost first. -/
def Tails (i : String) (s : ScannerState) : List FrameLevel → TRel
  | [] => Here
  | e :: r => TSeq (LevelTail i s e) (Tails i s r)

/-- `TLYamlStream`'s two continues. -/
def StreamStep : TRel :=
  TAlt (TSeq (TPlus TLDocumentSuffix) (TSeq (Lift (GStar SLComment))
      (TSeq (TOpt TLAnyDocument) (TStar TLDocumentSuffix))))
    (TSeq (Lift (GStar SLComment)) (TSeq (TOpt TLExplicitDocument) (TStar TLDocumentSuffix)))

/-- The rest of the stream behind the open document's node. -/
def Rest : TRel := TSeq (TStar TLDocumentSuffix) (TStar StreamStep)

/-- **The cursor relation.**  The park's production, the open levels' tails and the rest of the stream
read the input from the cursor to its end. -/
def Cursor (i : String) (s : ScannerState) : Prop :=
  ∃ fin ev, TSeq (Head i s) (TSeq (Tails i s (levelsOf s)) Rest) (surf i s) fin ev ∧ fin.chars = []

/-- **`Owed`.**  The two stacks are replays of the tokens; the cursor relation holds at the state,
and at the state its pending node started from. -/
structure Owed (i : String) (s : ScannerState) : Prop where
  indents : IndentReplay s
  flow : FlowReplay s
  here : Cursor i s
  start : Pending s → ∃ s₀, rewind i s = some s₀ ∧ Cursor i s₀

/-- The `indents` field at every state of a scan, of any input. -/
lemma owed_indent {i : String} {s : ScannerState} (h : ScanPrefix i s) : IndentReplay s :=
  L4YAML.Proofs.IndentReplay.indentReplay_of_prefix h

/-- The `flow` field at every state of a scan, of any input. -/
lemma owed_flow {i : String} {s : ScannerState} (h : ScanPrefix i s) : FlowReplay s :=
  L4YAML.Proofs.FlowReplay.flowReplay_of_prefix h

/-- The seed of a string of the language is in `Owed`. -/
def OwedSeed : Prop := ∀ i, (∃ ev, TraceOf i ev) → Owed i (scanSeed i)

/-- A step keeps `Owed` on a string of the language.  `SideContentRest` is undecided at refused scans
(`: !⏎!`), so it is a premise here, not a fact used. -/
def OwedStep : Prop := ∀ i s s', (∃ ev, TraceOf i ev) → SideContentRest i → ScanPrefix i s →
  Owed i s → scanNextToken s = .ok (some s') → Owed i s'

/-- A step from a state in `Owed` raises nothing but an undefined alias. -/
def OwedStop : Prop := ∀ i s e, ScanPrefix i s → Owed i s → scanNextToken s = .error e →
  ∃ name line col, e = .undefinedAlias name line col

/-- `OwedStop` at one constructor, off the cursor field alone: what a leaf `scans.k` asks behind `OwedSeed` and
`OwedStepFree` when nothing but `here` refuses it (item 895; stated, not proved). -/
def HereStop (k : Nat) : Prop := ∀ i s e, ScanPrefix i s → Cursor i s → scanNextToken s = .error e → e.ctorIdx ≠ k

end L4YAML.Tests.Guards.OwedStatement
