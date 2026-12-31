import Tests.Guards.Proofs.PlainTailSkeleton
import Tests.Guards.Proofs.DoubleQuotedBare
import Tests.Guards.Proofs.PropWalkPrice
/-! Item 1009 (c): the bare `plain` step of the cursor relation, split by the side the cursor's reading takes —
a flow node with comments (`Land`'s node side), the first key of a mapping the head opens (`Land`'s `KeyAt`
side), the next key of an open mapping (the tails).  A skeleton: every missing piece is a named hypothesis,
none is proved here, nothing is paid.  Rows: `Tests/AdversarialInstantiation/PlainSideRows.lean`. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
namespace L4YAML.Tests.Guards.PlainSides
open L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.PlainTail

/-- The tails and the rest of the stream read from `m` to the end of the input. -/
def Completes (i : String) (s : ScannerState) (m : SurfPos) : Prop :=
  ∃ fin ev, TSeq (Tails i s (levelsOf s)) Rest m fin ev ∧ fin.chars = []

/-- Whether a blank stands in front of the scanner's stop. -/
def blankAt (i : String) (s' : ScannerState) : Bool := (charBefore i s'.offset).any fun c => c == ' ' || c == '\t'

/-! ## The named hypotheses -/

/-- NODE SIDE, which reading.  At an end of the cursor's head that the tails complete and a flow node with
comments ends at, one such node is read at the floor's indentation or deeper and spans no document marker.
(`Land` keeps neither the indentation nor the marker condition of the production it was read from.) -/
def Pick (i : String) (s : ScannerState) : Prop :=
  ∀ m e₁ n m₀ e, OwedStatement.Head i s (surf i s) m e₁ → Completes i s m →
    TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → SSLComments m₀ m →
    ∃ n' m₀' e', n₀ s ≤ n' ∧ TFlowNode n' .flowOut (skipSep (surf i s)) m₀' e' ∧ SSLComments m₀' m ∧
      SForbiddenFree (skipSep (surf i s)) m₀'

/-- NODE SIDE, route A (item 970): the scanner stops in the blanks behind such a node. -/
def RouteA (i : String) (s s' : ScannerState) : Prop :=
  ∀ n m₀ m e, n₀ s ≤ n → TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → SSLComments m₀ m →
    SForbiddenFree (skipSep (surf i s)) m₀ → Completes i s m → GOpt SSeparateInLine m₀ (surf i s')

/-- NODE SIDE, the comments behind the node read from the scanner's stop: `Done`, its third alternative
included (item 972's `hBl`, whose conclusion `SSLComments (surf i s') m` is false at `a #`). -/
def BlankDone (i : String) (s' : ScannerState) : Prop :=
  ∀ m₀ m, GOpt SSeparateInLine m₀ (surf i s') → SSLComments m₀ m → Done (blankAt i s') (surf i s') m []

/-- Whether a blank, a break or the end stands at the head of the text. -/
def colonEnd (r : List Char) : Bool := r.head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- KEY SIDES: the blanks from the scanner's stop reach the `:` of an implicit key read at the content character,
when a blank, a break or the end is behind the `:`.  Without that it is false: at `a:{` the scalar is `a:{`. -/
def KeyStop (i : String) (s s' : ScannerState) : Prop :=
  ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ → colonEnd r = true →
    GOpt SSeparateInLine (surf i s') u

/-- KEY SIDES, grammar only: a block value read behind a `:` starts at a blank, a break or the end. -/
def ValStart : Prop := ∀ k r col y e, Val k ⟨r, col⟩ y e → colonEnd r = true

/-- KEY SIDES: where such a key is read, a key is saved on the line at the content character's column. -/
def KeySaved (i : String) (s s' : ScannerState) : Prop :=
  ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
    keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col

/-- ALL SIDES: the levels behind are the levels in front cut at the content character's column. -/
def LevelsCut (i : String) (s s' : ScannerState) : Prop :=
  levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s)

/-- ALL SIDES: the `?` states of the levels kept. -/
def KeysKept (i : String) (s s' : ScannerState) : Prop :=
  ∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width

/-- ALL SIDES: behind the step, outside flow, no property, a finished node. -/
def Behind (s' : ScannerState) : Prop := s'.flowLevel = 0 ∧ (propsOf s').isEmpty = true ∧ parkOf s' = .finished

/-! ## The three sides -/

/-- The head behind the step: `Done`, or the `:` of a saved key and its value. -/
lemma head_behind {i : String} {s' : ScannerState} (hB : Behind s') {x : SurfPos} {e : List Event}
    (h : Done (blankAt i s') (surf i s') x e ∨ (keyOk s' = true ∧ ColonVal s'.simpleKey.pos.col (surf i s') x e)) :
    OwedStatement.Head i s' (surf i s') x e := by
  simp only [OwedStatement.Head, hB.1, ↓reduceIte, BlockHead, hB.2.1, hB.2.2]
  rcases h with h | h
  · exact .left _ _ _ h
  · exact .right _ _ _ h

/-- The cursor behind, from a head behind that ends where the cursor's head ended, the levels kept. -/
lemma cursor_kept {i : String} {s s' : ScannerState} {m b fin : SurfPos} {e e₃ e₄ : List Event}
    (hh : OwedStatement.Head i s' (surf i s') m e) (hTl : Tails i s (levelsOf s) m b e₃) (hR : Rest b fin e₄)
    (hfin : fin.chars = []) (hw : topWidth s ≤ (skipSep (surf i s)).col) (hL : LevelsCut i s s')
    (hE : KeysKept i s s') : Cursor i s' := by
  unfold LevelsCut at hL; unfold KeysKept at hE
  have hkeep : levelsOf s' = levelsOf s := hL.trans (cut_top _ hw)
  refine ⟨fin, _, TSeq.mk _ _ _ _ _ hh (TSeq.mk _ _ _ e₃ _ ?_ hR), hfin⟩
  rw [hkeep, tails_congr_on _ (hkeep ▸ hE)]; exact hTl

/-- **NODE SIDE.**  The cursor's head ends at a flow node with comments, at the top level's column or right of it. -/
lemma node_side {i : String} {s s' : ScannerState} {m b fin : SurfPos} {e₁ e₃ e₄ e : List Event} {n : Nat} {m₀ : SurfPos}
    (hB : Behind s') (hH : OwedStatement.Head i s (surf i s) m e₁) (hTl : Tails i s (levelsOf s) m b e₃)
    (hR : Rest b fin e₄) (hfin : fin.chars = []) (hn : TFlowNode n .flowOut (skipSep (surf i s)) m₀ e)
    (hc : SSLComments m₀ m) (hw : topWidth s ≤ (skipSep (surf i s)).col)
    (hPick : Pick i s) (hA : RouteA i s s') (hDone : BlankDone i s') (hL : LevelsCut i s s') (hE : KeysKept i s s') :
    Cursor i s' := by
  have hcomp : Completes i s m := ⟨fin, _, TSeq.mk _ _ _ _ _ hTl hR, hfin⟩
  obtain ⟨n', m₀', e', hn0, hn', hc', hfree⟩ := hPick _ _ _ _ _ hH hcomp hn hc
  exact cursor_kept (head_behind hB (.inl (hDone _ _ (hA _ _ _ _ hn0 hn' hc' hfree hcomp) hc'))) hTl hR hfin hw hL hE

/-! ## By build: what the proved lemmas supply on the two key sides -/

/-- The key's reading needs no new lemma: `PlainSidesCorrected.first_key_sideR` spends `Land`'s `KeyAt` side and
`next_key_sideR` spends `tails_key` (the lemmas of those names without the `R` took the refuted `ValStart`; item 1049
deleted them).  The scanner's side is `BareFacts` and the key half of `BareRead`, whatever the arm. -/
lemma key_pieces_of_bare {a : Arm} (hF : BareFacts a) (hR : BareRead a) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hs : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : a.At p c s') :
    Hd CP (skipSep (surf i s)) ∧ Behind s' ∧ KeysKept i s s' ∧ LevelsCut i s s' ∧ KeySaved i s s' ∧ KeyStop i s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF i s s' p c path hf hp hC hs hpre hat
  exact ⟨h1, ⟨h2, h3, h4⟩, fun l _ => h5 l.width, h6, h7, fun u e r col hk hu _ => (hR i s s' p c path hf hp hC hs hpre hat).2 u e r col hk hu⟩

/-- Proved at the two quoted arms.  At `.plain`, `BareRead`'s key half reads false (`a:{`) and so does
`BareFacts`' last conjunct (`a:b⏎c`, item 1015); neither is instantiated there. -/
example := @key_pieces_of_bare .doubleQuoted L4YAML.Tests.Guards.DoubleQuotedBare.bareFacts_doubleQuoted
  L4YAML.Tests.Guards.DoubleQuotedBare.bareRead_doubleQuoted

/-- Item 963's property fact has `KeySaved`'s conclusion, at a property's step and the position `at_ i s`. -/
example {i : String} {s s' : ScannerState} (h : L4YAML.Tests.Guards.PropWalkPrice.PropBehind i s s')
    (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true) :
    ∀ u e r col, TImplicitKey (L4YAML.Tests.Guards.PropWalkPrice.at_ i s) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (L4YAML.Tests.Guards.PropWalkPrice.at_ i s).col :=
  h.saved hf (.inl hp)

/-- Item 995's twins speak of the preprocessed state: the key saved there is at its line and byte offset. -/
example {s p : ScannerState} {c : Char} (ha : s.simpleKeyAllowed = true) (hfl : p.inFlow = false)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.offset = p.offset :=
  ⟨L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_line ha hfl hpre,
    L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_offset ha hfl hpre⟩

end L4YAML.Tests.Guards.PlainSides
