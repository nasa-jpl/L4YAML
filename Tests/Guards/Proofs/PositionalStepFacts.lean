module
public import L4YAML.Scanner.Scanner
public import L4YAML.Proofs.Parser.TokenGrammar
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-!
# The positional step facts of a scan, STATED (item 855)

Items 819 and 821 carry a scan on its token values.  `DocStartLineOk` at every `---` of a scan
(`DocStartFact`, what `shape.32` needs) reads positions, so here are the same step facts with the
positions in: what one `scanNextToken` step does to `tokens`, `docStartLine` and the saved keys.
Each is a decidable relation between the two states of a step, read off the states and not off a
dispatcher's body.  Nothing is proved here; `Tests/AdversarialInstantiation.lean` (`P855`) decides
each on the steps of its instances.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)

abbrev PT := Positioned YamlToken
def valAt (ts : Array PT) (j : Nat) : Option YamlToken := ts[j]?.map (·.val)
def posAt (ts : Array PT) (j : Nat) : Option YamlPos := ts[j]?.map (·.pos)
def endAt (ts : Array PT) (j : Nat) : Option YamlPos := ts[j]?.map (·.endPos)
def lineAt (ts : Array PT) (j : Nat) : Option Nat := ts[j]?.map (·.pos.line)
def BlockStartAt (ts : Array PT) (j : Nat) : Prop :=
  valAt ts j = some .blockSequenceStart ∨ valAt ts j = some .blockMappingStart
/-- The saved keys a `:` can still claim: the current one and the flow stack's. -/
def liveKeys (s : ScannerState) : List SimpleKeyState :=
  (s.simpleKey :: s.simpleKeyStack.toList).filter (·.possible)
/-- The last token that is no placeholder in front of index `n`. -/
def lastReal (ts : Array PT) (n : Nat) : Option PT :=
  ((ts.toList.take n).filter (·.val != .placeholder)).getLast?
def markerLine (o : Option PT) : Option Nat :=
  match o with
  | some t => if t.val = .documentStart then some t.pos.line else none
  | none => none
def propOnLine (o : Option PT) (line : Nat) : Bool :=
  match o with
  | some t => t.val.isNodeProperty && t.pos.line == line
  | none => false
/-- The step made a block start at `j`: appended, or written into a placeholder's slot. -/
def Created (s s' : ScannerState) (j : Nat) : Prop :=
  BlockStartAt s'.tokens j ∧ (valAt s.tokens j = none ∨ valAt s.tokens j = some .placeholder)
def NoneCreated (s s' : ScannerState) : Prop := ∀ i, i < s'.tokens.size → ¬ Created s s' i
/-- `k` is a key the state behind already had (the end line may have moved). -/
def OldKey (s : ScannerState) (k : SimpleKeyState) : Prop :=
  ∃ k₀ ∈ liveKeys s, k₀.tokenIndex = k.tokenIndex ∧ k₀.pos = k.pos

/-! ## The nine relations of one step -/

/-- F1: the array does not shrink; a token that is no placeholder keeps value and positions. -/
def TokensKept (s s' : ScannerState) : Prop :=
  s.tokens.size ≤ s'.tokens.size ∧ ∀ j, j < s.tokens.size → valAt s.tokens j = some .placeholder ∨
    (valAt s'.tokens j = valAt s.tokens j ∧ posAt s'.tokens j = posAt s.tokens j ∧
      endAt s'.tokens j = endAt s.tokens j)
/-- F2: a placeholder stays one or becomes `.blockMappingStart` or `.key`, at its position. -/
def SlotBecomes (s s' : ScannerState) : Prop :=
  ∀ j, j < s.tokens.size → valAt s.tokens j = some .placeholder →
    (valAt s'.tokens j = some .placeholder ∨ valAt s'.tokens j = some .blockMappingStart ∨
      valAt s'.tokens j = some .key) ∧ posAt s'.tokens j = posAt s.tokens j
/-- F3: a created block start is on the line of the state behind, which is not the marker's. -/
def CreatedOffMarker (s s' : ScannerState) : Prop :=
  ∀ j, j < s'.tokens.size → Created s s' j →
    lineAt s'.tokens j = some s'.line ∧ s'.docStartLine ≠ some s'.line
/-- F4: an appended `.documentStart` is the last token, its line is the register, and the step
creates no block start and leaves no live key. -/
def MarkerStep (s s' : ScannerState) : Prop :=
  ∀ j, j < s'.tokens.size → s.tokens.size ≤ j → valAt s'.tokens j = some .documentStart →
    j + 1 = s'.tokens.size ∧ s'.docStartLine = lineAt s'.tokens j ∧ (liveKeys s').length = 0 ∧
      NoneCreated s s'
/-- F5: a step that appends no `.documentStart` keeps the register. -/
def RegisterKept (s s' : ScannerState) : Prop :=
  (∃ j, j < s'.tokens.size ∧ s.tokens.size ≤ j ∧ valAt s'.tokens j = some .documentStart) ∨
    s'.docStartLine = s.docStartLine
/-- F6: a live key is an old one, or sits at or past the old size with no `.documentStart`
appended in front of it. -/
def KeysKept (s s' : ScannerState) : Prop :=
  ∀ k ∈ liveKeys s', OldKey s k ∨ (s.tokens.size ≤ k.tokenIndex ∧
    ∀ j, j < k.tokenIndex → s.tokens.size ≤ j → valAt s'.tokens j ≠ some .documentStart)
/-- F7: a block start written into an old slot is at a live key's index, with its position. -/
def SlotWriter (s s' : ScannerState) : Prop :=
  ∀ j, j < s.tokens.size → Created s s' j →
    ∃ k ∈ liveKeys s, k.tokenIndex = j ∧ posAt s'.tokens j = some k.pos
/-- F8: an appended token is on a line between the two states' lines. -/
def EmitLine (s s' : ScannerState) : Prop :=
  ∀ j, j < s'.tokens.size → s.tokens.size ≤ j →
    ∃ l, lineAt s'.tokens j = some l ∧ s.line ≤ l ∧ l ≤ s'.line
/-- F9 (for `shape.30`): a new live key, and an appended block start, is not directly behind a
node property of its own line. -/
def OffPropLine (s s' : ScannerState) : Prop :=
  (∀ k ∈ liveKeys s', OldKey s k ∨ propOnLine (lastReal s'.tokens k.tokenIndex) k.pos.line = false) ∧
  ∀ j, j < s'.tokens.size → s.tokens.size ≤ j → BlockStartAt s'.tokens j →
    propOnLine (lastReal s'.tokens j) s'.line = false

instance (ts : Array PT) (j : Nat) : Decidable (BlockStartAt ts j) := by unfold BlockStartAt; infer_instance
instance (s s' : ScannerState) (j : Nat) : Decidable (Created s s' j) := by unfold Created; infer_instance
instance (s s' : ScannerState) : Decidable (NoneCreated s s') := by unfold NoneCreated; infer_instance
instance (s : ScannerState) (k : SimpleKeyState) : Decidable (OldKey s k) := by unfold OldKey; infer_instance
instance (s s' : ScannerState) : Decidable (TokensKept s s') := by unfold TokensKept; infer_instance
instance (s s' : ScannerState) : Decidable (SlotBecomes s s') := by unfold SlotBecomes; infer_instance
instance (s s' : ScannerState) : Decidable (CreatedOffMarker s s') := by unfold CreatedOffMarker; infer_instance
instance (s s' : ScannerState) : Decidable (MarkerStep s s') := by unfold MarkerStep; infer_instance
instance (s s' : ScannerState) : Decidable (RegisterKept s s') := by unfold RegisterKept; infer_instance
instance (s s' : ScannerState) : Decidable (KeysKept s s') := by unfold KeysKept; infer_instance
instance (s s' : ScannerState) : Decidable (SlotWriter s s') := by unfold SlotWriter; infer_instance
instance (s s' : ScannerState) : Decidable (EmitLine s s') := by
  unfold EmitLine
  have : ∀ j, Decidable (∃ l, lineAt s'.tokens j = some l ∧ s.line ≤ l ∧ l ≤ s'.line) := fun j =>
    match h : lineAt s'.tokens j with
    | some l => decidable_of_iff (s.line ≤ l ∧ l ≤ s'.line)
        ⟨fun h => ⟨l, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
    | none => isFalse (fun ⟨_, e, _⟩ => by cases e)
  infer_instance
instance (s s' : ScannerState) : Decidable (OffPropLine s s') := by unfold OffPropLine; infer_instance

/-- **The step facts.**  Every step of a scan prefix has the nine. -/
def StepFacts : Prop :=
  ∀ (input : String) (s s' : ScannerState), ScanPrefix input s → scanNextToken s = .ok (some s') →
    TokensKept s s' ∧ SlotBecomes s s' ∧ CreatedOffMarker s s' ∧ MarkerStep s s' ∧ RegisterKept s s' ∧
      KeysKept s s' ∧ SlotWriter s s' ∧ EmitLine s s' ∧ OffPropLine s s'

/-! ## What the step facts are to carry -/

/-- The invariant of item 842's `P842.inv`: (a) no block start directly behind a `---` of its
line; (b) behind a last real `---` the register is its line; (c) so it is at every live key. -/
def MarkerInv (s : ScannerState) : Prop :=
  (∀ j, j < s.tokens.size → BlockStartAt s.tokens j →
    markerLine (lastReal s.tokens j) = none ∨ markerLine (lastReal s.tokens j) ≠ lineAt s.tokens j) ∧
  (markerLine (lastReal s.tokens s.tokens.size) = none ∨
    markerLine (lastReal s.tokens s.tokens.size) = s.docStartLine) ∧
  ∀ k ∈ liveKeys s, markerLine (lastReal s.tokens k.tokenIndex) = none ∨
    markerLine (lastReal s.tokens k.tokenIndex) = s.docStartLine
instance (s : ScannerState) : Decidable (MarkerInv s) := by unfold MarkerInv; infer_instance

/-- The same shape for `shape.30`'s site in `validateNodeProps`: no block start, and no live key,
directly behind a node property of its line. -/
def PropInv (s : ScannerState) : Prop :=
  (∀ j, j < s.tokens.size → BlockStartAt s.tokens j →
    ∀ l, lineAt s.tokens j = some l → propOnLine (lastReal s.tokens j) l = false) ∧
  ∀ k ∈ liveKeys s, propOnLine (lastReal s.tokens k.tokenIndex) k.pos.line = false
instance (s : ScannerState) : Decidable (PropInv s) := by
  unfold PropInv
  have : ∀ j, Decidable (∀ l, lineAt s.tokens j = some l → propOnLine (lastReal s.tokens j) l = false) :=
    fun j => match h : lineAt s.tokens j with
    | some l => decidable_of_iff (propOnLine (lastReal s.tokens j) l = false)
        ⟨fun h _ e => by cases e; exact h, fun h => h l rfl⟩
    | none => isTrue (fun _ e => by cases e)
  infer_instance

/-- The loop's end: the scan is a prefix state's tokens and then `.blockEnd`s and `.streamEnd`. -/
def EndFact : Prop :=
  ∀ (input : String) (ts : Array PT), scan input = .ok ts →
    ∃ s E, ScanPrefix input s ∧ scanNextToken s = .ok none ∧ ts.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.val = .blockEnd ∨ t.val = .streamEnd

/-- The filter: two neighbours of the filtered array are a token and its last real token. -/
def FilterFact : Prop :=
  ∀ (ts : Array PT) (d : Nat) (x y : PT),
    (ts.filter fun t => t.val != .placeholder)[d]? = some x →
    (ts.filter fun t => t.val != .placeholder)[d + 1]? = some y →
    ∃ j, j < ts.size ∧ ts[j]? = some y ∧ lastReal ts j = some x

/-- **What `shape.32` needs**: `DocStartLineOk` at every `---` of a scan. -/
def DocStartFact : Prop :=
  ∀ (input : String) (ts : L4YAML.Proofs.TokenGrammar.Toks), scanFiltered input = .ok ts →
    ∀ d, L4YAML.Proofs.TokenGrammar.tok ts d = some .documentStart →
      L4YAML.Proofs.TokenGrammar.DocStartLineOk ts d

/-- **What `shape.30`'s first site needs**: no node property of a scan is directly followed by a
block start of its line. -/
def PropLineFact : Prop :=
  ∀ (input : String) (ts : Array PT), scanFiltered input = .ok ts →
    ∀ d x y, ts[d]? = some x → ts[d + 1]? = some y → x.val.isNodeProperty = true →
      (y.val = .blockSequenceStart ∨ y.val = .blockMappingStart) → x.pos.line ≠ y.pos.line

/-! ## The indentation stack and the cursor (for the forward `scans` invariant) -/

/-- The stack the token array replays: a block start pushes its kind and column, a `.blockEnd` pops. -/
def replay (ts : Array PT) : List (Int × Bool) :=
  ts.foldl (fun st t => match t.val with
    | .blockSequenceStart => st ++ [((t.pos.col : Int), true)]
    | .blockMappingStart => st ++ [((t.pos.col : Int), false)]
    | .blockEnd => st.dropLast
    | _ => st) []
/-- G1: `indents` is its base entry, then the kinds the token array replays. -/
def IndentKinds (s : ScannerState) : Prop :=
  (s.indents.toList.take 1).map (fun e => (e.column, e.isSequence)) = [(-1, false)] ∧
    (s.indents.toList.drop 1).map (·.isSequence) = (replay s.tokens).map (·.2)
/-- G2: with the columns, each the `pos.col` of its block start. -/
def IndentCols (s : ScannerState) : Prop :=
  (s.indents.toList.drop 1).map (fun e => (e.column, e.isSequence)) = replay s.tokens

/-- `(line, col)` of the input at byte `off`: a line break opens a line (a `\r` directly before a
`\n` moves nothing), a leading BOM spends no column, any other character spends one. -/
def cursorOf (input : String) (off : Nat) : Nat × Nat := Id.run do
  let mut p : String.Pos.Raw := ⟨0⟩
  let mut line := 0
  let mut col := 0
  for _ in [0:off] do
    if p.byteIdx < off then
      let c := String.Pos.Raw.get input p
      let first := p.byteIdx == 0
      p := String.Pos.Raw.next input p
      if c == '\r' && String.Pos.Raw.get? input p == some '\n' then pure ()
      else if c == '\n' || c == '\r' then
        line := line + 1
        col := 0
      else if first && c == '\uFEFF' then col := 0
      else col := col + 1
  return (line, col)
/-- G3: the cursor's line and column are the input's at its offset; so is every token's `pos`,
which is not past the cursor. -/
def CursorTrue (input : String) (s : ScannerState) : Prop :=
  cursorOf input s.offset = (s.line, s.col) ∧ ∀ j, (h : j < s.tokens.size) →
    cursorOf input s.tokens[j].pos.offset = (s.tokens[j].pos.line, s.tokens[j].pos.col) ∧
      s.tokens[j].pos.offset ≤ s.offset
/-- The width of an indicator, a marker or a flow bracket. -/
def width (v : YamlToken) : Option Nat :=
  match v with
  | .blockEntry | .key | .value | .flowEntry | .flowSequenceStart | .flowSequenceEnd
  | .flowMappingStart | .flowMappingEnd => some 1
  | .documentStart | .documentEnd => some 3
  | _ => none
/-- G4: behind a last appended indicator, marker or flow bracket the cursor is its `pos` plus its
width, on its line. -/
def BehindIndicator (s s' : ScannerState) : Prop :=
  s.tokens.size < s'.tokens.size → ∀ t ∈ s'.tokens.back?, ∀ w ∈ width t.val,
    s'.offset = t.pos.offset + w ∧ s'.line = t.pos.line ∧ s'.col = t.pos.col + w
/-- G5: the cursor does not move back; an appended token starts at or past the old cursor and
ends at or before the new one. -/
def CursorForward (s s' : ScannerState) : Prop :=
  s.offset ≤ s'.offset ∧ ∀ j, (h : j < s'.tokens.size) → s.tokens.size ≤ j →
    s.offset ≤ s'.tokens[j].pos.offset ∧ s'.tokens[j].pos.offset ≤ s'.tokens[j].endPos.offset ∧
      s'.tokens[j].endPos.offset ≤ s'.offset

instance (s : ScannerState) : Decidable (IndentKinds s) := by unfold IndentKinds; infer_instance
instance (s : ScannerState) : Decidable (IndentCols s) := by unfold IndentCols; infer_instance
instance (input : String) (s : ScannerState) : Decidable (CursorTrue input s) := by
  unfold CursorTrue; infer_instance
instance (s s' : ScannerState) : Decidable (BehindIndicator s s') := by
  unfold BehindIndicator; infer_instance
instance (s s' : ScannerState) : Decidable (CursorForward s s') := by unfold CursorForward; infer_instance

/-- **The statement to prove** for the forward `scans` invariant: the two state facts at every
prefix state, the two step facts at every step. -/
def CursorFacts : Prop :=
  (∀ (input : String) (s : ScannerState), ScanPrefix input s →
    IndentKinds s ∧ IndentCols s ∧ CursorTrue input s) ∧
  ∀ (input : String) (s s' : ScannerState), ScanPrefix input s → scanNextToken s = .ok (some s') →
    BehindIndicator s s' ∧ CursorForward s s'

end L4YAML.Tests.Guards.PositionalStepFacts
