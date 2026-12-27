/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.NodeWalkPrice

/-!
# The `here` leaves of `anchor` and `tag`, PRICED (item 954)

Statements and glue only; no open statement is proved here.  Capstone: 7.7 `parse_iff_grammar`, through `scans`,
`OwedStepFree` and its `Leaf .here a` (`leaf_of_hereLeaf`).

The four classes of the state in front and `HereLeaf a` from its four walks are item 953's (`Front`, `WalkM`,
`hereLeaf_of_walks`).  Its bare walk does not serve here: `BareFacts` asks for a finished node and no property behind
the step, and behind a property's step the park is the one in front and the property run is one longer.

The two arms share the walks.  An arm supplies the scanner's facts of its step (`PropFacts a`), the extent of its
property (`PropExtent a`) and no `*` behind it (`PropStar a`); `HeadPeel`, `TailPeel` and `FlowPeel` read the grammar
and the relation, and name no arm.  No statement spends membership.  Rows: `Tests/AdversarialInstantiation/PropWalkRows.lean`.
-/

namespace L4YAML.Tests.Guards.PropWalkPrice
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PerSitePrice (HereLeaf leaf_of_hereLeaf)
open L4YAML.Tests.Guards.NodeWalkPrice (Front WalkM hereLeaf_of_walks)
open L4YAML.Proofs.StepFacts (cutLevels)

/-- The first position behind the separations at the cursor: the property's. -/
abbrev at_ (i : String) (s : ScannerState) : SurfPos := skipSep (surf i s)

/-! ## An arm's inputs -/

/-- What a property's step leaves, off the scanner alone. -/
structure PropBehind (i : String) (s s' : ScannerState) : Prop where
  flow : s'.flowLevel = s.flowLevel
  stack : s'.flowStack = s.flowStack
  props : (propsOf s').isEmpty = false
  /-- a level closed at the property puts a block end between it and the run in front -/
  run : levelsOf s' = levelsOf s → parkOf s' = parkOf s ∧ ∃ t, propsOf s' = t :: propsOf s
  explicitTop : explicitKey i s' (topWidth s) = explicitKey i s (topWidth s)
  explicit : ∀ w, explicitOpen i s' w = explicitOpen i s w
  cut : s.flowLevel = 0 → levelsOf s' = cutLevels (at_ i s).col (levelsOf s)
  kept : s.flowLevel ≠ 0 → levelsOf s' = levelsOf s ∧ flowExplicitOpen i s' = flowExplicitOpen i s ∧
    flowStart s' = flowStart s
  /-- a key whose `:` follows is saved at the property, on a later line than the properties in front or with none -/
  saved : s.flowLevel = 0 → ((propsOf s).isEmpty = true ∨ s'.line ≠ s.line) →
    ∀ u e r col, TImplicitKey (at_ i s) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (at_ i s).col
  /-- a key saved in front of a property on the same line stays -/
  same : s.flowLevel = 0 → (propsOf s).isEmpty = false → s'.line = s.line → keyOk s = true →
    keyOk s' = true ∧ s'.simpleKey.pos.col = s.simpleKey.pos.col

/-- The first character that is no blank. -/
def nextChar (a : SurfPos) : Option Char := (a.chars.dropWhile fun c => c == ' ' || c == '\t').head?

/-- OPEN.  The scanner's facts of the arm's step. -/
def PropFacts (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' → PropBehind i s s'

/-- OPEN.  A property the grammar reads where the arm's step starts, with no `!` or `<` behind it, ends at the
cursor.  Without `TagStop` the tag's is false: `!!str` reads `!` too. -/
def PropExtent (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  ∀ x, SCNsAnchorProperty (at_ i s) x ∨ SCNsTagProperty (at_ i s) x → TagStop x → x = surf i s'

/-- OPEN.  No `*` behind the arm's property on its line, outside flow. -/
def PropStar (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → s.flowLevel = 0 → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  nextChar (surf i s') ≠ some '*'

/-- The step as the grammar side reads it: no arm named. -/
structure PropStep (i : String) (s s' : ScannerState) : Prop where
  path : ScanPrefix i s
  step : scanNextToken s = .ok (some s')
  behind : PropBehind i s s'
  head : (at_ i s).chars.head? = some '&' ∨ (at_ i s).chars.head? = some '!'
  extent : ∀ x, SCNsAnchorProperty (at_ i s) x ∨ SCNsTagProperty (at_ i s) x → TagStop x → x = surf i s'

/-! ## The grammar's side, one text for both arms -/

/-- OPEN.  Outside flow in class `k`, a reading of the head that the tails and the stream's rest finish either stops
in front of the property, or is read by the head behind it with every level kept. -/
def HeadPeel (k : Front) : Prop := ∀ i s s' m b fin e₁ e₂ e₃, k.At s → PropStep i s s' →
  nextChar (surf i s') ≠ some '*' → BlockHead i s (surf i s) m e₁ → Tails i s (levelsOf s) m b e₂ →
  Rest b fin e₃ → fin.chars = [] →
  (skipSep m = at_ i s ∧ (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = [])) ∨
    (levelsOf s' = levelsOf s ∧ ∃ e, BlockHead i s' (surf i s') m e)

/-- OPEN.  Outside flow, where the head stops in front of the property, an open mapping's next key starts at it and the
head behind reads the key's rest. -/
def TailPeel : Prop := ∀ i s s' m b fin e₁ e₂ e₃, s.flowLevel = 0 → PropStep i s s' →
  nextChar (surf i s') ≠ some '*' → BlockHead i s (surf i s) m e₁ → skipSep m = at_ i s → (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = []) →
  Tails i s (levelsOf s) m b e₂ → Rest b fin e₃ → fin.chars = [] → Cursor i s'

/-- OPEN.  Inside flow a reading of the head is one of the head behind the property. -/
def FlowPeel (k : Front) : Prop := ∀ i s s' m b fin e₁ e₂ e₃, k.At s → PropStep i s s' →
  FlowHead i s (surf i s) m e₁ → Tails i s (levelsOf s) m b e₂ → Rest b fin e₃ → fin.chars = [] →
  ∃ e, FlowHead i s' (surf i s') m e

/-! ## Glue -/

/-- The arm's step as the grammar side reads it. -/
lemma propStep_of {a : Arm} (hF : PropFacts a) (hE : PropExtent a)
    (hH : ∀ i s s' p c, ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
      (at_ i s).chars.head? = some '&' ∨ (at_ i s).chars.head? = some '!')
    {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hC : Cursor i s)
    (hs : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') : PropStep i s s' :=
  ⟨path, hs, hF i s s' p c path hC hs hpre ha, hH i s s' p c path hpre ha, hE i s s' p c path hC hs hpre ha⟩

/-- The tails read the same with the levels and their `?` states kept. -/
lemma tails_kept {i : String} {s s' : ScannerState} (hL : levelsOf s' = levelsOf s)
    (hE : ∀ w, explicitOpen i s' w = explicitOpen i s w) {m b : SurfPos} {e : List Event}
    (h : Tails i s (levelsOf s) m b e) : Tails i s' (levelsOf s') m b e := by
  rw [hL, L4YAML.Tests.Guards.OwedHere.tails_congr_on _ fun l _ => hE l.width]; exact h

/-- Outside flow, from `HeadPeel` and `TailPeel`. -/
lemma cursor_block_of {k : Front} (hH : HeadPeel k) (hT : TailPeel) {i : String} {s s' : ScannerState}
    (hk : k.At s) (hf : s.flowLevel = 0) (st : PropStep i s s') (hx : nextChar (surf i s') ≠ some '*')
    (hC : Cursor i s) : Cursor i s' := by
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ h hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  simp only [OwedStatement.Head, hf, ↓reduceIte] at h
  rcases hH i s s' m b fin _ _ _ hk st hx h hTl hR hfin with ⟨h1, h2⟩ | ⟨hL, e, h'⟩
  · exact hT i s s' m b fin _ _ _ hf st hx h h1 h2 hTl hR hfin
  · exact ⟨fin, _, .mk _ _ _ e _ (by simpa only [OwedStatement.Head, st.behind.flow, hf, ↓reduceIte] using h')
      (.mk _ _ _ _ _ (tails_kept hL st.behind.explicit hTl) hR), hfin⟩

/-- Inside flow, from `FlowPeel`. -/
lemma cursor_flow_of {k : Front} (hF : FlowPeel k) {i : String} {s s' : ScannerState}
    (hk : k.At s) (hf : s.flowLevel ≠ 0) (st : PropStep i s s') (hC : Cursor i s) : Cursor i s' := by
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m₁ e₁ e₂ h hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  simp only [OwedStatement.Head, hf, ↓reduceIte] at h
  obtain ⟨e, h'⟩ := hF i s s' m₁ b fin _ _ _ hk st h hTl hR hfin
  exact ⟨fin, _, .mk _ _ _ e _ (by simpa only [OwedStatement.Head, st.behind.flow, hf, ↓reduceIte] using h')
    (.mk _ _ _ _ _ (tails_kept (st.behind.kept hf).1 st.behind.explicit hTl) hR), hfin⟩

/-- The character an arm's step starts at (item 930's `star_at`, for `&` and `!`), OPEN. -/
def PropHead (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  a.At p c s' → (at_ i s).chars.head? = some '&' ∨ (at_ i s).chars.head? = some '!'

/-- **`HereLeaf a` for a property's arm**: the arm's four inputs and the five shared statements. -/
lemma hereLeaf_prop_of {a : Arm} (hF : PropFacts a) (hE : PropExtent a) (hS : PropStar a) (hH : PropHead a)
    (hB : HeadPeel .bare) (hP : HeadPeel .prop) (hT : TailPeel) (hFl : FlowPeel .flow) (hX : FlowPeel .flowKey) :
    HereLeaf a :=
  hereLeaf_of_walks
    (fun i s s' p c _ path hk hC hs hpre ha => cursor_block_of hB hT hk hk.1
      (propStep_of hF hE hH path hC hs hpre ha) (hS i s s' p c path hk.1 hC hs hpre ha) hC)
    (fun i s s' p c _ path hk hC hs hpre ha => cursor_block_of hP hT hk hk.1
      (propStep_of hF hE hH path hC hs hpre ha) (hS i s s' p c path hk.1 hC hs hpre ha) hC)
    (fun _ _ _ _ _ _ path hk hC hs hpre ha => cursor_flow_of hFl hk hk.1
      (propStep_of hF hE hH path hC hs hpre ha) hC)
    (fun _ _ _ _ _ _ path hk hC hs hpre ha => cursor_flow_of hX hk hk.1
      (propStep_of hF hE hH path hC hs hpre ha) hC)

/-- `anchor`. -/
lemma hereLeaf_anchor_of (hF : PropFacts .anchor) (hE : PropExtent .anchor) (hS : PropStar .anchor)
    (hH : PropHead .anchor) (hB : HeadPeel .bare) (hP : HeadPeel .prop) (hT : TailPeel) (hFl : FlowPeel .flow)
    (hX : FlowPeel .flowKey) : HereLeaf .anchor := hereLeaf_prop_of hF hE hS hH hB hP hT hFl hX

/-- `tag`: the same five shared statements. -/
lemma hereLeaf_tag_of (hF : PropFacts .tag) (hE : PropExtent .tag) (hS : PropStar .tag) (hH : PropHead .tag)
    (hB : HeadPeel .bare) (hP : HeadPeel .prop) (hT : TailPeel) (hFl : FlowPeel .flow) (hX : FlowPeel .flowKey) :
    HereLeaf .tag := hereLeaf_prop_of hF hE hS hH hB hP hT hFl hX

/-- The two leaves of `OwedStepSplit`, from the two `HereLeaf`. -/
lemma leaves_of (h1 : HereLeaf .anchor) (h2 : HereLeaf .tag) : Leaf .here .anchor ∧ Leaf .here .tag :=
  ⟨leaf_of_hereLeaf h1, leaf_of_hereLeaf h2⟩

/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.propStep_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propStep_of
/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.cursor_block_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cursor_block_of
/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.cursor_flow_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cursor_flow_of
/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.hereLeaf_prop_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hereLeaf_prop_of
/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.hereLeaf_anchor_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hereLeaf_anchor_of
/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.hereLeaf_tag_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hereLeaf_tag_of
/-- info: 'L4YAML.Tests.Guards.PropWalkPrice.leaves_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_of

end L4YAML.Tests.Guards.PropWalkPrice
