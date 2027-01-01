/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedHereBlock
public import L4YAML.Proofs.Scanner.StepFacts

/-!
# The cursor behind an alias outside flow (items 898, 909)

`cursor_alias` transports the cursor relation across the step that scans an alias outside flow: the derivation
in front reads the alias by the park's production (`park_land`) or by a mapping level's tail (`tails_land`), and
the same derivation is a cursor behind it, at a finished node or at a saved implicit key.

It does NOT pay the `alias` `here` leaf.  The scanner's facts of the step are premises: the two cursor columns
behind an indicator (`park_land`'s), no level open at a state parked at the stream's start, a document marker or a
directive (`hD`), the park and the surface behind the alias, the `?` states kept, the levels cut at the alias's
column (`hL`, what `alias_levels` proves) and the saved key (`hK`).  The leaf also quantifies over flow states
and over states with a property in front.

Item 898 stated the levels by two premises indexed by the grammar's reading, `hN` (kept under every `Land`) and
`hT` (cut to the key's mapping level, at every `SIndent` witness); both are false at states of members
(`&x a:\n  b:\n*x : c`, `&x a:\n- b\n*x : c`, `&x a: *x`).  Item 909 replaced them by `hL` and `hD`, and reads the
column the grammar's production enforces off the derivation (`park_at`, `tails_key`).
`Tests/AdversarialInstantiation.lean` (`P909`) tests each premise by its text.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.StepFacts (cutLevels)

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
lemma colonVal_clash {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e) (hq : Hd PlainP (skipSep a)) : False := by
  cases h; rename_i hl _
  obtain ⟨⟨m, ho, hc⟩, -⟩ := hl
  cases hc; rename_i r col hv
  have : skipSep a = ⟨':' :: r, col⟩ := by
    cases ho with
    | none => exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
    | some _ hs => rw [sepInLine_skip hs]; exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
  rw [this] at hq
  obtain ⟨_, _, _, heq, hcp⟩ := hq
  cases heq; cases hv; rename_i hval _
  exact plainP_ind (.inr (.inl rfl)) hcp ⟨rfl, sepHead_blank (val_sepHead hval (Nat.succ_pos _)) (Nat.succ_pos _)⟩

/-- The tails read the `?` states of the levels' widths only. -/
lemma tails_congr_on {i : String} {s s' : ScannerState} : ∀ ls : List FrameLevel,
    (∀ l ∈ ls, explicitOpen i s' l.width = explicitOpen i s l.width) → Tails i s' ls = Tails i s ls
  | [], _ => rfl
  | l :: r, h => by
    simp only [Tails, LevelTail, h l (by simp), tails_congr_on r fun x hx => h x (by simp [hx])]

/-- A block node read at a content character lands at its indentation or right of it. -/
lemma node_col {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col := by
  rcases node_shape hn h with hc | ⟨hge, -⟩ | hb | ⟨hge, -⟩
  · exact .inl hc
  · exact .inr hge
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hq.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> simp [PlainP, FlowP] at p).elim
    · exact (hq.clash (seq_head_at hi he) fun _ _ => plainP_ind (.inl rfl)).elim
    · exact .inr (by rw [sindent_col hi, c₂]; omega)
  · exact .inr hge

/-- A block-indented production read at a content character lands right of its indicator's column `n`. -/
lemma indented_col {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col := by
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    exact (ind_clash hi (compactSeq_head hs) (.inl rfl) hq).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i x e₁ e₂ he ht
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    exact .inr (by rw [hs₁, sindent_col hi, hcol]; omega)
  | node _ _ _ _ _ hn => exact (node_col (by omega) hn hq).imp id fun h => by omega
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- **The park's production behind an indicator, read at a content character, with its column.**  It reads
nothing but comments, or lands (`Land`) at the top level's column or right of it. -/
lemma park_at {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event}
    (hb : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key)
    (h : Node i s a b e) (hq : Hd PlainP (skipSep a))
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ a.col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      a.col = topWidth s + 1) :
    (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ topWidth s ≤ (skipSep a).col) := by
  have both : (SSLComments a b ∧ e = []) ∨ Land a b e → (SSLComments a b ∧ e = []) ∨ topWidth s ≤ (skipSep a).col →
      (SSLComments a b ∧ e = []) ∨ (Land a b e ∧ topWidth s ≤ (skipSep a).col) := by
    rintro (hc | hl) hw
    · exact .inl hc
    · exact hw.imp id fun hw => ⟨hl, hw⟩
  rcases hb with hpk | hpk | hpk <;> simp only [Node, hpk] at h
  · split at h
    · rename_i hx
      exact both (indented_land (hi (.inr (.inr ⟨hpk, hx⟩))) h hq) (indented_col (hi (.inr (.inr ⟨hpk, hx⟩))) h hq)
    · rename_i hx
      have hcol := hv hpk (by simpa using hx)
      refine both (val_land hcol h hq) ?_
      cases h with
      | left _ _ _ h => exact (node_col hcol h hq).imp id fun h => by omega
      | right _ _ _ h => exact .inl h
  · exact both (indented_land (hi (.inl hpk)) h hq) (indented_col (hi (.inl hpk)) h hq)
  · exact both (indented_land (hi (.inr (.inl hpk))) h hq) (indented_col (hi (.inr (.inl hpk))) h hq)

/-- Behind a finished node the head ends at a line start or at the end. -/
lemma done_stop {bl : Bool} {a b : SurfPos} {e : List Event} (h : Done bl a b e) : b.col = 0 ∨ b.chars = [] := by
  obtain ⟨-, h, h3⟩ := h
  have com : ∀ {x}, SSLComments x b → b.col = 0 ∨ b.chars = [] := by
    intro x hc
    rcases comments_stop hc with h | h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr h
    · exact .inl (h ▸ h')
  rcases h with rfl | h | ⟨-, m, ht, m', hb, hg⟩
  · rcases h3 with h | h | h
    · exact (h rfl).elim
    · exact .inr h
    · exact .inl h
  · exact com h
  · exact com (.withComment _ _ _ (.noSep _ _ hb) hg)

/-- The open levels' tails read at a content character by the mapping level `l`, as `TailKey`, with the
entry's indentation starting where the tails start. -/
def TailAt (i : String) (s : ScannerState) (ls : List FrameLevel) (a b : SurfPos) : Prop :=
  ∃ pre l post m m' e₁ e₂ e₃, ls = pre ++ l :: post ∧ l.isSeq = false ∧ SIndent l.width a (skipSep a) ∧
    (∃ u k₁ k₂, TImplicitKey (skipSep a) u k₁ ∧ e₁ = k₁ ++ k₂ ∧ TSeq (Lift (GLit ':')) (Val l.width) u m k₂) ∧
    TCompactMapTail l.width m m' e₂ ∧ Tails i s post m' b e₃

lemma TailAt.cons {i : String} {s : ScannerState} {ls : List FrameLevel} {a b : SurfPos}
    (l : FrameLevel) (h : TailAt i s ls a b) : TailAt i s (l :: ls) a b := by
  obtain ⟨pre, l', post, m, m', e₁, e₂, e₃, rfl, h⟩ := h
  exact ⟨l :: pre, l', post, m, m', e₁, e₂, e₃, rfl, h⟩

/-- **`tails_land` with the indentation's start**: the levels inside the mapping level read nothing, so its
next entry's indentation starts where the tails start. -/
lemma tails_key {i : String} {s : ScannerState} : ∀ (ls : List FrameLevel) {a b : SurfPos} {e : List Event},
    Tails i s ls a b e → Hd PlainP (skipSep a) → (b = a ∧ e = []) ∨ TailAt i s ls a b
  | [], _, _, _, h, _ => .inl h
  | l :: ls, a, b, e, h, hq => by
    cases h; rename_i a₁ e₁ e₂ hl ht
    have key : ∀ {a' : SurfPos} {e₁ : List Event}, a' = a → TCompactMapTail l.width a' a₁ e₁ → l.isSeq = false →
        (b = a ∧ e₁ ++ e₂ = []) ∨ TailAt i s (l :: ls) a b := by
      rintro a' e₁ rfl hm hseq
      rcases mapTail_land hm hq with ⟨rfl, rfl⟩ | ⟨m, k₁, k₂, hi, -, hk, hm', rfl⟩
      · rcases tails_key ls ht hq with ⟨rfl, rfl⟩ | hk
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (hk.cons l)
      · exact .inr ⟨[], l, ls, m, a₁, k₁, k₂, e₂, rfl, hseq, hi, hk, hm', ht⟩
    unfold LevelTail at hl
    split at hl
    · cases hl with
      | nil =>
        rcases tails_key ls ht hq with h | hk
        · exact .inl (by simpa using h)
        · exact .inr (hk.cons l)
      | cons _ _ s₁ s₂ _ _ _ _ hi hd hn hb => exact (ind_clash hi (dash_dashAt hd hn hb) (.inl rfl) hq).elim
    · rename_i hseq
      split at hl
      · cases hl; rename_i a₂ k₁ k₂ ho hm
        cases ho with
        | left _ _ _ hh =>
          obtain ⟨rfl, rfl⟩ := hh
          simpa using key rfl hm (by simpa using hseq)
        | right _ _ _ hx =>
          obtain ⟨x₁, x₂, hi, hd, hb, -⟩ := hx
          exact (ind_clash hi (colon_ind_blank hd hb) (.inr rfl) hq).elim
      · exact key rfl hl (by simpa using hseq)

/-- A level's tail may read nothing. -/
lemma levelTail_nil (i : String) (s : ScannerState) (l : FrameLevel) (a : SurfPos) : LevelTail i s l a a [] := by
  unfold LevelTail
  split
  · exact .nil _ _
  · split
    · exact .mk _ _ _ [] [] (.left _ _ _ ⟨rfl, rfl⟩) (.nil _ _)
    · exact .nil _ _

/-- Levels on top that read nothing. -/
lemma tails_skip {i : String} {s : ScannerState} {ls : List FrameLevel} {a b : SurfPos} {e : List Event} :
    ∀ pre : List FrameLevel, Tails i s ls a b e → Tails i s (pre ++ ls) a b e
  | [], h => h
  | l :: pre, h => .mk _ _ _ [] _ (levelTail_nil i s l a) (tails_skip pre h)

/-- The cut at a column keeps the levels whose top is not right of it. -/
lemma cut_top {k : Nat} (ls : List FrameLevel) (h : ((ls.head?.map (·.width)).getD 0) ≤ k) :
    cutLevels k ls = ls := by
  cases ls with
  | nil => rfl
  | cons l r =>
    have : ¬ k < l.width := by simpa using h
    simp [cutLevels, List.dropWhile, this]

/-- The cut at a column stops at a level that is not right of it, or above it. -/
lemma cut_keep {k : Nat} {l : FrameLevel} {post : List FrameLevel} (h : l.width ≤ k) : ∀ pre : List FrameLevel,
    ∃ pre', cutLevels k (pre ++ l :: post) = pre' ++ l :: post
  | [] => ⟨[], cut_top _ (by simpa using h)⟩
  | x :: pre => by
    by_cases hx : k < x.width
    · obtain ⟨pre', h'⟩ := cut_keep h pre
      exact ⟨pre', by simpa [cutLevels, List.dropWhile, hx] using h'⟩
    · exact ⟨x :: pre, by simp [cutLevels, hx]⟩

/-- **The cursor behind an alias outside flow**, off the cursor in front of it, under the scanner's facts of the
step.  In front: no property, the separations end at the `*`, `park_land`'s two column premises, and no level
open at a state parked at the stream's start, a `---`, a `...` or a directive (`hD`).  Behind: the state is parked
behind a finished node with no property, outside flow, at the alias's end (`ha`), the levels it keeps keep their
`?` state (`hE`), and its levels are those in front cut at the alias's column (`hL`: `alias_levels` at the
column of `surf_col_*`).  One premise is indexed by what the grammar reads the alias as: a simple key is saved at
its column where it is a key (`hK`).

Item 898 stated the levels by two premises indexed by the grammar's reading (kept under `Land`; cut to the key's
mapping level, at the alias's column); both are false at states of members (`P909` N, T): `Land` and the
indentation they quantify over forget the column the cursor's own derivation enforces.  Here that column is
proved off the derivation (`park_at`, `tails_key`, `done_stop`), and the levels the cut keeps on top of the key's
mapping level read nothing (`tails_skip`). -/
lemma cursor_alias {i : String} {s s' : ScannerState} (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true)
    (hC : Cursor i s) (hq : (skipSep (surf i s)).chars.head? = some '*')
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      (surf i s).col = topWidth s + 1)
    (hD : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
      levelsOf s = [])
    (hf' : s'.flowLevel = 0) (hp' : (propsOf s').isEmpty = true) (hpk' : parkOf s' = .finished)
    (ha : SCNsAliasNode (skipSep (surf i s)) (surf i s'))
    (hE : ∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width)
    (hL : levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s))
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
    rcases tails_key (levelsOf s) hTl (hd_plain hcm) with ⟨rfl, -⟩ |
      ⟨pre, l, post, m₁, m₂, k₁, k₂, k₃, hls, hseq, hind, ⟨u, x₁, x₂, hk, -, hcv⟩, hmt, hpost⟩
    · have h1 := rest_land hR (cp_markerFree hcm)
      rw [skipSep_stop (s := fin) (by simp [SepStop, hfin])] at h1
      obtain ⟨_, _, _, h2, -⟩ := hcm
      rw [h1, h2] at hfin; cases hfin
    · rw [hsk] at hind hk
      have hw : l.width = (skipSep (surf i s)).col := by
        rcases hst with h | h | h
        · have := sindent_col hind; omega
        · have h0 := skipSep_stop (s := m) (by simp [SepStop, h])
          rw [hsk] at h0
          rw [h0, h] at hq; cases hq
        · simp [h] at hls
      obtain ⟨pre', hcut⟩ := cut_keep (k := (skipSep (surf i s)).col) (l := l) (post := post) (by omega) pre
      have hls' : levelsOf s' = pre' ++ l :: post := by rw [hL, hls, hcut]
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
      have htl : Tails i s' (levelsOf s') m₂ b k₃ := by
        rw [hls']; exact tails_skip pre' (.mk _ _ _ [] _ (levelTail_nil i s' l m₂) hpost')
      exact ⟨fin, _, TSeq.mk _ _ _ _ _ (head' (.inr ⟨hok, hkv⟩)) (TSeq.mk _ _ _ _ _ htl hR), hfin⟩
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp] at hH
  by_cases hfinp : parkOf s = .finished
  · simp only [hfinp, ↓reduceIte] at hH
    cases hH with
    | left _ _ _ h => exact tail (done_skip h).1 ((done_stop h).imp id .inl)
    | right _ _ _ h => exact (colonVal_clash h.2 (hd_plain hcp)).elim
  · simp only [hfinp, ↓reduceIte] at hH
    by_cases hb : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key
    · rcases park_at hb hH (hd_plain hcp) hv hi with ⟨hc, -⟩ | ⟨hl, hw⟩
      · refine tail (sslComments_skip hc).symm ?_
        rcases comments_stop hc with h | h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inl (h ▸ h')
      · exact land hl hw
    · have hnil : levelsOf s = [] := by
        cases hpk : parkOf s <;> simp_all [Node]
        exact hH.elim
      rcases park_land hp hH (hd_plain hcp) (cp_markerFree hcp) hv hi with ⟨h1, -⟩ | hl
      · exact tail h1 (.inr (.inr hnil))
      · exact land hl (by simp [topWidth, hnil])

end L4YAML.Tests.Guards.OwedHere
