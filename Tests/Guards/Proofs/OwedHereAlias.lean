/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedHereBlock

/-!
# The cursor behind an alias outside flow (item 898)

`cursor_alias` transports the cursor relation across the step that scans an alias outside flow: the derivation
in front reads the alias by the park's production (`park_land`) or by a mapping level's tail (`tails_land`), and
the same derivation is a cursor behind it, at a finished node or at a saved implicit key.

It does NOT pay the `alias` `here` leaf.  The scanner's facts of the step are premises: the two cursor columns
behind an indicator (`park_land`'s), the park and the surface behind the alias, the `?` states kept, and three
premises indexed by what the grammar reads the alias as (`hN`, `hT`, `hK`: the levels kept, the levels cut to the
key's mapping, the saved key).  `Tests/AdversarialInstantiation.lean` (`P898` A1–A4) sweeps their scanner-side
proxies; none is proved, and the leaf also quantifies over flow states.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.IndentStackCover (FrameLevel)

lemma star_cp {q : SurfPos} (hq : q.chars.head? = some '*') : Hd CP q := by
  obtain ⟨cs, col⟩ := q
  cases cs with
  | nil => cases hq
  | cons ch r =>
    obtain rfl : ch = '*' := by simpa using hq
    exact ⟨_, _, _, rfl, ⟨by decide, by decide, by decide, by decide, by simp⟩, by simp [PropP], by decide, by decide,
      by decide, by decide, by decide, by decide⟩

/-- A flow node at a `*` is an alias. -/
lemma alias_of_node {n : Nat} {c : YamlContext} {q m : SurfPos} {e : List Event} (h : TFlowNode n c q m e)
    (hq : q.chars.head? = some '*') : SCNsAliasNode q m := by
  obtain ⟨cs, col⟩ := q
  cases cs with
  | nil => cases hq
  | cons ch r =>
    obtain rfl : ch = '*' := by simpa using hq
    cases h with
    | alias _ _ _ _ _ h => exact h.1
    | content _ _ _ _ _ h => exact (contentHead_not_star (content_head h)).elim
    | propsContent _ _ _ _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | propsEmpty _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- An implicit key at a `*` is an alias and the blanks behind it. -/
lemma alias_of_key {q u : SurfPos} {e : List Event} (h : TImplicitKey q u e) (hq : q.chars.head? = some '*') :
    ∃ m, SCNsAliasNode q m ∧ GOpt SSeparateInLine m u := by
  cases h with
  | jsonKey _ s₁ _ _ hn ho => exact ⟨s₁, alias_of_node hn hq, ho⟩
  | yamlKey _ s₁ _ hp ho =>
    obtain ⟨cs, col⟩ := q
    cases cs with
    | nil => cases hq
    | cons ch r =>
      obtain rfl : ch = '*' := by simpa using hq
      exact (contentHead_not_star (plain_contentHead hp)).elim

/-- Trailing comments end at a line start or at the end. -/
lemma comments_stop {a b : SurfPos} (h : SSLComments a b) : b.col = 0 ∨ b.chars = [] ∨ (b = a ∧ a.col = 0) := by
  have bc : ∀ {x y}, SBComment x y → y.col = 0 ∨ y.chars = [] := by
    intro x y hb
    cases hb with
    | «break» _ _ hb => cases hb <;> exact .inl rfl
    | eof => exact .inr rfl
  have lc : ∀ {x y}, SLComment x y → y.col = 0 ∨ y.chars = [] := by
    intro x y hl
    cases hl with
    | mk _ _ _ _ _ hb => exact bc hb
  have st : ∀ {x y}, GStar SLComment x y → (x.col = 0 ∨ x.chars = []) → y.col = 0 ∨ y.chars = [] := by
    intro x y hg
    induction hg with
    | nil => exact id
    | cons _ _ _ hl _ ih => exact fun _ => ih (lc hl)
  cases h with
  | withComment _ s₁ _ hs hg =>
    have : s₁.col = 0 ∨ s₁.chars = [] := by
      cases hs with
      | withSep _ _ _ _ _ hb => exact bc hb
      | noSep _ hb => exact bc hb
    rcases st hg this with h | h
    · exact .inl h
    · exact .inr (.inl h)
  | startOfLine _ _ hg =>
    rcases st hg (.inl rfl) with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- Behind a finished node nothing but separations is read. -/
lemma done_skip {bl : Bool} {a b : SurfPos} {e : List Event} (h : Done bl a b e) : skipSep b = skipSep a ∧ e = [] := by
  obtain ⟨rfl, h, -⟩ := h
  refine ⟨?_, rfl⟩
  rcases h with rfl | h | ⟨-, m, ht, m', hb, hg⟩
  · rfl
  · exact (sslComments_skip h).symm
  · rw [optText_comment_skip (.some _ _ ht) hb, gstar_slComment_skip hg]

/-- No `:` of an implicit key where the separations end at a content character. -/
lemma colonVal_clash {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e) (hq : Hd CP (skipSep a)) : False := by
  cases h; rename_i hl _
  obtain ⟨⟨m, ho, hc⟩, -⟩ := hl
  cases hc; rename_i r col hv
  have : skipSep a = ⟨':' :: r, col⟩ := by
    cases ho with
    | none => exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
    | some _ hs => rw [sepInLine_skip hs]; exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
  rw [this] at hq
  obtain ⟨_, _, _, heq, hcp⟩ := hq
  cases heq; exact hcp.2.2.2.2.2.2.2 rfl

/-- The tails read the `?` states of the levels' widths only. -/
lemma tails_congr_on {i : String} {s s' : ScannerState} : ∀ ls : List FrameLevel,
    (∀ l ∈ ls, explicitOpen i s' l.width = explicitOpen i s l.width) → Tails i s' ls = Tails i s ls
  | [], _ => rfl
  | l :: r, h => by
    simp only [Tails, LevelTail, h l (by simp), tails_congr_on r fun x hx => h x (by simp [hx])]

/-- **The cursor behind an alias outside flow**, off the cursor in front of it, under the scanner's facts of the
step.  In front: no property, the separations end at the `*`, `park_land`'s two column premises.  Behind: the
state is parked behind a finished node with no property, outside flow, at the alias's end (`ha`), and the levels
it keeps keep their `?` state (`hE`).  Three premises are indexed by what the grammar reads the alias as: the
levels are kept where the park's production reads it (`hN`), cut to the mapping level whose next key it is
(`hT`, at the alias's column), and a simple key is saved at its column where it is a key (`hK`). -/
lemma cursor_alias {i : String} {s s' : ScannerState} (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true)
    (hC : Cursor i s) (hq : (skipSep (surf i s)).chars.head? = some '*')
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      (surf i s).col = topWidth s + 1)
    (hf' : s'.flowLevel = 0) (hp' : (propsOf s').isEmpty = true) (hpk' : parkOf s' = .finished)
    (ha : SCNsAliasNode (skipSep (surf i s)) (surf i s'))
    (hE : ∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width)
    (hN : ∀ m e, Land (surf i s) m e → levelsOf s' = levelsOf s)
    (hT : ∀ pre l post a₀, levelsOf s = pre ++ l :: post → l.isSeq = false →
      SIndent l.width a₀ (skipSep (surf i s)) → levelsOf s' = l :: post ∧ l.width = (skipSep (surf i s)).col)
    (hK : ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col) :
    Cursor i s' := by
  have hcp := star_cp hq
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
    · obtain rfl := alias_det (alias_of_node hn hq) ha
      refine ⟨[], head' (.inl ⟨rfl, .inr (.inl hc), ?_⟩)⟩
      rcases comments_stop hc with h | h | ⟨h, h'⟩
      · by_cases hm : m = surf i s'
        · exact .inr (.inr (hm ▸ h))
        · exact .inl hm
      · by_cases hm : m = surf i s'
        · exact .inr (.inl (hm ▸ h))
        · exact .inl hm
      · exact .inr (.inr h')
    · obtain ⟨q', hq', ho⟩ := alias_of_key hk hq
      obtain rfl := alias_det hq' ha
      cases hcv; rename_i u₁ x₁ x₂ hl hrest
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      exact ⟨_, head' (.inr ⟨hok, by
        rw [hcol]
        exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ hrest⟩)⟩
  have land : Land (surf i s) m e₁ → Cursor i s' := fun hl => by
    obtain ⟨e'', hh⟩ := landed hl
    refine ⟨fin, _, TSeq.mk _ _ _ _ _ hh (TSeq.mk _ _ _ e₃ _ ?_ hR), hfin⟩
    rw [hN _ _ hl, tails_congr_on _ (hN _ _ hl ▸ hE)]; exact hTl
  -- the alias as the next key of an open mapping, where the park's production reads nothing
  have tail : skipSep m = skipSep (surf i s) → Cursor i s' := by
    intro hsk
    have hcm : Hd CP (skipSep m) := hsk ▸ hcp
    rcases tails_land (levelsOf s) hTl hcm with ⟨rfl, -⟩ |
      ⟨pre, l, post, a₀, m₁, m₂, k₁, k₂, k₃, hls, hseq, -, hind, -, ⟨u, x₁, x₂, hk, -, hcv⟩, hmt, hpost, -⟩
    · have h1 := rest_land hR hcm
      rw [skipSep_stop (s := fin) (by simp [SepStop, hfin])] at h1
      obtain ⟨_, _, _, h2, -⟩ := hcm
      rw [h1, h2] at hfin; cases hfin
    · rw [hsk] at hind hk
      obtain ⟨hls', hw⟩ := hT pre l post a₀ hls hseq hind
      obtain ⟨q', hq', ho⟩ := alias_of_key hk hq
      obtain rfl := alias_det hq' ha
      cases hcv; rename_i u₁ y₁ y₂ hl hval
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      have hkv : ColonVal s'.simpleKey.pos.col (surf i s') m₂ ([] ++ (y₂ ++ k₂)) := by
        rw [hcol, ← hw]; exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ (.mk _ _ _ _ _ hval hmt)
      have hpost' : Tails i s' post m₂ b k₃ := by
        rw [tails_congr_on post fun x hx => hE x (by rw [hls']; simp [hx])]; exact hpost
      have hlt : LevelTail i s' l m₂ m₂ [] := by
        by_cases hx : explicitOpen i s' l.width = true
        · simp only [LevelTail, hseq, hx, Bool.false_eq_true, ↓reduceIte]
          exact .mk _ _ _ [] [] (.left _ _ _ ⟨rfl, rfl⟩) (.nil _ _)
        · simp only [LevelTail, hseq, hx, Bool.false_eq_true, ↓reduceIte]
          exact .nil _ _
      have htl : Tails i s' (levelsOf s') m₂ b ([] ++ k₃) := by rw [hls']; exact .mk _ _ _ [] _ hlt hpost'
      exact ⟨fin, _, TSeq.mk _ _ _ _ _ (head' (.inr ⟨hok, hkv⟩)) (TSeq.mk _ _ _ _ _ htl hR), hfin⟩
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp] at hH
  by_cases hfinp : parkOf s = .finished
  · simp only [hfinp, ↓reduceIte] at hH
    cases hH with
    | left _ _ _ h => exact tail (done_skip h).1
    | right _ _ _ h => exact (colonVal_clash h.2 hcp).elim
  · simp only [hfinp, ↓reduceIte] at hH
    rcases park_land hp hH hcp hv hi with ⟨h1, -⟩ | hl
    · exact tail h1
    · exact land hl

end L4YAML.Tests.Guards.OwedHere
