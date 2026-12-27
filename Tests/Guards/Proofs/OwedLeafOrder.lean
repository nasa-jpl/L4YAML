/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedAliasRest
public meta import Tests.Guards.Proofs.OwedStepSplit

/-!
# The open leaves of the `Owed` step, by name, and two reductions that price them (item 941, PRICED)

24 at item 941; 23 since item 952 paid `here × directive`.

No leaf is paid here and no open statement is proved.

* `openLeaves`: the leaves `payment` leaves open, by name, held to `payment` by a `#guard`.
* `leaf_start_content_of`: a content arm's `start` leaf from ONE open statement, `StartRest`: the two cases
  items 900 and 906 proved (behind a property, behind an indicator of a width) need nothing else.
* `cursor_node`: `cursor_alias` with the alias read out of it.  The proof spends the alias at two places only,
  the node's end and the key's blanks; they are the premises `hN` and `hY` here, so the transport outside flow with
  no property in front is one lemma for every arm whose character is a content character (`CP`).

The indices (Rule 8): `i` the input; `s`, `p`, `s'` scanner states; `surf`, `skipSep …`, `m₀`, `u` surface
positions; `n` the production's own indentation.  None ranges over the scan's history.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.StepFacts (cutLevels)

/-! ## The open leaves, by name -/

/-- The leaves no lemma pays, in dispatch order: 14 of the cursor, 9 of the pending start. -/
def openLeaves : List (Field × Arm) :=
  [(.here, .seqStart), (.here, .seqEnd), (.here, .mapStart), (.here, .mapEnd),
   (.here, .blockEntry), (.here, .key), (.here, .value), (.here, .anchor), (.here, .alias), (.here, .tag),
   (.here, .blockScalar), (.here, .doubleQuoted), (.here, .singleQuoted), (.here, .plain),
   (.start, .seqEnd), (.start, .mapEnd), (.start, .anchor), (.start, .alias), (.start, .tag),
   (.start, .blockScalar), (.start, .doubleQuoted), (.start, .singleQuoted), (.start, .plain)]

#guard openLeaves == (Field.all.flatMap fun f => Arm.all.map fun a => (f, a)).filter fun (f, a) => payment f a == .open
#guard openLeaves.length == 23 && (openLeaves.filter (·.1 == .here)).length == 14 &&
  (openLeaves.filter (·.1 == .start)).length == 9

/-! ## The pending start behind a content arm -/

/-- OPEN.  The pending start behind a content arm's step from a state whose last real token is no property and whose
last token is no indicator of a width: the stream's start, a finished node, a directive's token or a placeholder. -/
def StartRest (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  lastIs s (·.isNodeProperty) = false → (∀ L₀ v, s.tokens.toList = L₀ ++ [v] → OwedStart.indicator v.val = none) →
  Field.start.Holds i s'

/-- **A content arm's `start` leaf from `StartRest`.** -/
lemma leaf_start_content_of {a : Arm} (hm : a ∈ OwedStart.content) (hR : StartRest a) : Leaf .start a := by
  intro i s s' p c m path hO h hpre ha
  cases hr : realToks s with
  | nil =>
    refine hR i s s' p c m path hO h hpre ha (by simp [lastIs, hr]) fun L₀ v hl => ?_
    cases hw : OwedStart.indicator v.val with
    | none => rfl
    | some wd => exact absurd (OwedStart.head_plain (i := i) hl hw) (by
        have : isReal v = true := by cases hv : v.val <;> simp [OwedStart.indicator, hv] at hw <;> simp [isReal, hv]
        simp [realToks, hl, this] at hr)
  | cons t rest =>
    by_cases hp : t.val.isNodeProperty = true
    · exact OwedStart.start_behind_property hm hO hpre ha hr hp
    · rcases List.eq_nil_or_concat s.tokens.toList with hl | ⟨L₀, v, hl⟩
      · exact hR i s s' p c m path hO h hpre ha (by simp [lastIs, hr, hp]) fun L₀ v hl' => by simp [hl] at hl'
      · rw [List.concat_eq_append] at hl
        cases hw : OwedStart.indicator v.val with
        | none =>
          refine hR i s s' p c m path hO h hpre ha (by simp [lastIs, hr, hp]) fun L₁ v₁ hl' => ?_
          obtain ⟨-, hv⟩ := List.append_inj' (hl.symm.trans hl') rfl
          cases hv; exact hw
        | some wd => exact OwedStepFacts.start_behind_indicator_of_prefix hm path hO hpre ha hl hw

/-! ## The cursor across a node outside flow, the arm read out -/

/-- **`cursor_alias` for any node at a content character.**  `hN`: every flow node the grammar reads where the
separations end stops where the scanner does; `hY`: an implicit key there is that node and blanks. -/
lemma cursor_node {i : String} {s s' : ScannerState} (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true)
    (hC : Cursor i s) (hcp : Hd CP (skipSep (surf i s)))
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      (surf i s).col = topWidth s + 1)
    (hD : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
      levelsOf s = [])
    (hf' : s'.flowLevel = 0) (hp' : (propsOf s').isEmpty = true) (hpk' : parkOf s' = .finished)
    (hN : ∀ n m₀ e, TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → m₀ = surf i s')
    (hY : ∀ u e, TImplicitKey (skipSep (surf i s)) u e → GOpt SSeparateInLine (surf i s') u)
    (hE : ∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width)
    (hL : levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s))
    (hK : ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col) :
    Cursor i s' := by
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  -- behind the step: a finished node's head
  have head' : ∀ {x e}, (Done ((charBefore i s'.offset).any fun c => c == ' ' || c == '\t') (surf i s') x e ∨
      (keyOk s' = true ∧ ColonVal s'.simpleKey.pos.col (surf i s') x e)) → OwedStatement.Head i s' (surf i s') x e := by
    intro x e h
    simp only [OwedStatement.Head, hf', ↓reduceIte, BlockHead, hp', hpk']
    rcases h with h | h
    · exact .left _ _ _ h
    · exact .right _ _ _ h
  -- the alias as a node of the park's production, or as the first key of a mapping it opens
  have landed : ∀ {m e}, Land (surf i s) m e → ∃ e', OwedStatement.Head i s' (surf i s') m e' := by
    rintro m e (⟨n, m₀, hn, hc⟩ | ⟨u, k₁, k₂, hk, -, hcv⟩)
    · obtain rfl := hN _ _ _ hn
      refine ⟨[], head' (.inl ⟨rfl, .inr (.inl hc), ?_⟩)⟩
      rcases comments_stop hc with h | h | ⟨h, h'⟩
      · by_cases hm : m = surf i s'
        · exact .inr (.inr (hm ▸ h))
        · exact .inl hm
      · by_cases hm : m = surf i s'
        · exact .inr (.inl (hm ▸ h))
        · exact .inl hm
      · exact .inr (.inr h')
    · have ho := hY _ _ hk
      cases hcv; rename_i u₁ x₁ x₂ hl hrest
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      exact ⟨_, head' (.inr ⟨hok, by
        rw [hcol]
        exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ hrest⟩)⟩
  -- read by the park's production at the top level's column or right of it: the cut keeps every level
  have land : Land (surf i s) m e₁ → topWidth s ≤ (skipSep (surf i s)).col → Cursor i s' := fun hl hw => by
    obtain ⟨e'', hh⟩ := landed hl
    have hkeep : levelsOf s' = levelsOf s := hL.trans (cut_top _ hw)
    refine ⟨fin, _, TSeq.mk _ _ _ _ _ hh (TSeq.mk _ _ _ e₃ _ ?_ hR), hfin⟩
    rw [hkeep, tails_congr_on _ (hkeep ▸ hE)]; exact hTl
  -- the alias as the next key of an open mapping, where the park's production reads nothing and ends at a
  -- line start: the mapping's level stands at the alias's column, and the cut stops at it or above it
  have tail : skipSep m = skipSep (surf i s) → (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = []) → Cursor i s' := by
    intro hsk hst
    have hcm : Hd CP (skipSep m) := hsk ▸ hcp
    rcases tails_key (levelsOf s) hTl hcm with ⟨rfl, -⟩ |
      ⟨pre, l, post, m₁, m₂, k₁, k₂, k₃, hls, hseq, hind, ⟨u, x₁, x₂, hk, -, hcv⟩, hmt, hpost⟩
    · have h1 := rest_land hR hcm
      rw [skipSep_stop (s := fin) (by simp [SepStop, hfin])] at h1
      obtain ⟨_, _, _, h2, -⟩ := hcm
      rw [h1, h2] at hfin; cases hfin
    · rw [hsk] at hind hk
      have hw : l.width = (skipSep (surf i s)).col := by
        rcases hst with h | h | h
        · have := sindent_col hind; omega
        · have h0 := skipSep_stop (s := m) (by simp [SepStop, h])
          rw [hsk] at h0
          obtain ⟨_, _, _, h2, -⟩ := hcp
          rw [h0] at h2; rw [h2] at h; cases h
        · simp [h] at hls
      obtain ⟨pre', hcut⟩ := cut_keep (k := (skipSep (surf i s)).col) (l := l) (post := post) (by omega) pre
      have hls' : levelsOf s' = pre' ++ l :: post := by rw [hL, hls, hcut]
      have ho := hY _ _ hk
      cases hcv; rename_i u₁ y₁ y₂ hl hval
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      have hkv : ColonVal s'.simpleKey.pos.col (surf i s') m₂ ([] ++ (y₂ ++ k₂)) := by
        rw [hcol, ← hw]; exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ (.mk _ _ _ _ _ hval hmt)
      have hpost' : Tails i s' post m₂ b k₃ := by
        rw [tails_congr_on post fun x hx => hE x (by rw [hls']; simp [hx])]; exact hpost
      have htl : Tails i s' (levelsOf s') m₂ b k₃ := by
        rw [hls']; exact tails_skip pre' (.mk _ _ _ [] _ (levelTail_nil i s' l m₂) hpost')
      exact ⟨fin, _, TSeq.mk _ _ _ _ _ (head' (.inr ⟨hok, hkv⟩)) (TSeq.mk _ _ _ _ _ htl hR), hfin⟩
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp] at hH
  by_cases hfinp : parkOf s = .finished
  · simp only [hfinp, ↓reduceIte] at hH
    cases hH with
    | left _ _ _ h => exact tail (done_skip h).1 ((done_stop h).imp id .inl)
    | right _ _ _ h => exact (colonVal_clash h.2 hcp).elim
  · simp only [hfinp, ↓reduceIte] at hH
    by_cases hb : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key
    · rcases park_at hb hH hcp hv hi with ⟨hc, -⟩ | ⟨hl, hw⟩
      · refine tail (sslComments_skip hc).symm ?_
        rcases comments_stop hc with h | h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inl (h ▸ h')
      · exact land hl hw
    · have hnil : levelsOf s = [] := by
        cases hpk : parkOf s <;> simp_all [Node]
        exact hH.elim
      rcases park_land hp hH hcp hv hi with ⟨h1, -⟩ | hl
      · exact tail h1 (.inr (.inr hnil))
      · exact land hl (by simp [topWidth, hnil])


/-! ## `Owed` along a member's scan -/

/-- **`Owed` at every state of a member's scan**, from the seed and the premise-free step. -/
def OwedAlong : Prop := ∀ i s, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s

/-- The glue: an induction on the scan's path; nothing beyond the seed and the step. -/
lemma owedAlong_of (hS : OwedSeed) (hF : OwedStepFree) : OwedAlong := fun i s m path => by
  induction path with
  | seed => exact hS i m
  | step q h ih => exact hF i _ _ m q ih h

/-- The same from the seed and the open leaves. -/
lemma owedAlong_of_open (hS : OwedSeed) (L : ∀ f a, payment f a = .open → Leaf f a) : OwedAlong :=
  owedAlong_of hS (owedStepFree_of_open L)

/-- The converse: `OwedAlong` is no more than the seed and the step at states of a scan. -/
lemma owedSeed_of_along (h : OwedAlong) : OwedSeed := fun i m => h i _ m .seed

/-- info: 'L4YAML.Tests.Guards.OwedLeafOrder.owedAlong_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms owedAlong_of

/-- info: 'L4YAML.Tests.Guards.OwedLeafOrder.leaf_start_content_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leaf_start_content_of

/-- info: 'L4YAML.Tests.Guards.OwedLeafOrder.cursor_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cursor_node

end L4YAML.Tests.Guards.OwedLeafOrder
