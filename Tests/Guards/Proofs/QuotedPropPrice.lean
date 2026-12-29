import Tests.Guards.Proofs.SingleQuotedBare

/-!
# Item 965 — the quoted arms outside flow behind a property: a skeleton (a price, no proof)

`WalkM .prop a` for `doubleQuoted` and `singleQuoted` from named open statements, and each arm's `HereLeaf` from
that walk, its proved bare walk and its two flow walks.  The key saved behind a property is not
`cursor_node_stop`'s `hK`: it is at the text's column only where no property in front is on the text's line
(`KeyCol`).  `cursor_node_stop` asks for no property in front, so the cursor's consumer here is a second one
(`PropCursor`), open.  Every statement below marked OPEN is a premise; none is proved by this item.
-/

namespace L4YAML.Tests.Guards.QuotedPropPrice
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedAliasRest (PropFront AliasPropFront)
open L4YAML.Tests.Guards.PerSitePrice (HereLeaf)
open L4YAML.Tests.Guards.NodeWalkPrice
open L4YAML.Proofs.StepFacts (cutLevels)

/-- The column a key is saved at behind the step: the column saved in front where a property in front is on the
line the step ends on, the text's column where none is. -/
def KeyCol (i : String) (s s' : ScannerState) : Nat :=
  if (propsOf s).any (·.pos.line == s'.line) then s.simpleKey.pos.col else (skipSep (surf i s)).col

/-- The scanner's facts of a node's step outside flow behind a property: `BareFacts`' without the key. -/
def Behind (i : String) (s s' : ScannerState) : Prop :=
  s'.flowLevel = 0 ∧ (propsOf s').isEmpty = true ∧ parkOf s' = .finished ∧
    (∀ w, explicitOpen i s' w = explicitOpen i s w) ∧
    levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s)

/-- A key saved at `KeyCol` where a `:` can follow the text. -/
def KeySaved (i : String) (s s' : ScannerState) : Prop :=
  ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
    keyOk s' = true ∧ s'.simpleKey.pos.col = KeyCol i s s'

/-- OPEN, per arm.  `Behind` at the arm's step behind a property. -/
def PropFacts (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = false →
  Cursor i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  Behind i s s'

/-- OPEN, per arm.  `KeySaved` at the arm's step behind a property. -/
def PropKey (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = false →
  Cursor i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  KeySaved i s s'

/-- OPEN, per arm.  `BareRead` behind a property (the proofs of `BareRead` at the quoted arms do not read their
no-property premise). -/
def PropRead (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = false →
  Cursor i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  ReadStop i s s'

/-- OPEN, shared.  The cursor's consumer behind a property, at a member: `cursor_node_stop` with a property in
front and the key at `KeyCol`.  Without membership it is false (`- &x !t  "q": v⏎   z: w`). -/
def PropCursor : Prop := ∀ i s s', (∃ ev, TraceOf i ev) → s.flowLevel = 0 → (propsOf s).isEmpty = false → Cursor i s → PropFront i s →
  Behind i s s' → ReadStop i s s' → KeySaved i s s' → Cursor i s'

/-- **The walk behind a property from the five.** -/
lemma walk_prop_of {a : Arm} (hF : PropFacts a) (hK : PropKey a) (hR : PropRead a) (hPF : AliasPropFront)
    (hC : PropCursor) : WalkM .prop a := by
  intro i s s' p c hm path ⟨hf, hp⟩ hc hs hpre ha
  exact hC i s s' hm hf hp hc (hPF i s path hf hp) (hF i s s' p c path hf hp hc hs hpre ha)
    (hR i s s' p c path hf hp hc hs hpre ha) (hK i s s' p c path hf hp hc hs hpre ha)

/-- `HereLeaf .doubleQuoted`: the bare walk proved (items 956, 964), the walk behind a property from the five. -/
lemma hereLeaf_doubleQuoted_of (hF : PropFacts .doubleQuoted) (hK : PropKey .doubleQuoted)
    (hR : PropRead .doubleQuoted) (hPF : AliasPropFront) (hC : PropCursor)
    (hFl : WalkM .flow .doubleQuoted) (hX : WalkM .flowKey .doubleQuoted) : HereLeaf .doubleQuoted :=
  hereLeaf_of_walks L4YAML.Tests.Guards.DoubleQuotedBare.walk_bare_doubleQuoted.toM
    (walk_prop_of hF hK hR hPF hC) hFl hX

/-- `HereLeaf .singleQuoted`: the bare walk proved (item 959), the walk behind a property from the five. -/
lemma hereLeaf_singleQuoted_of (hF : PropFacts .singleQuoted) (hK : PropKey .singleQuoted)
    (hR : PropRead .singleQuoted) (hPF : AliasPropFront) (hC : PropCursor)
    (hFl : WalkM .flow .singleQuoted) (hX : WalkM .flowKey .singleQuoted) : HereLeaf .singleQuoted :=
  hereLeaf_of_walks L4YAML.Tests.Guards.SingleQuotedBare.walk_bare_singleQuoted.toM
    (walk_prop_of hF hK hR hPF hC) hFl hX

/-- `KeyCol` is the text's column where no property in front is on the line, as `cursor_node_stop`'s `hK` asks. -/
example {i : String} {s s' : ScannerState} (h : (propsOf s).any (·.pos.line == s'.line) = false) :
    KeyCol i s s' = (skipSep (surf i s)).col := by simp [KeyCol, h]

end L4YAML.Tests.Guards.QuotedPropPrice
