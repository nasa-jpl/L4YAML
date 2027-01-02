/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedHereFlow

/-!
# The block production read at a content character (item 898)

The shared half of the `here` leaves of the content arms outside flow.  The cursor relation is the park's
production, the open levels' tails and the rest of the stream.  Where the separations at the cursor end at a
content character (`PlainP`: a flow node's or an implicit key's first character, no property, no byte order mark, no `%`;
`CP`, which refuses `-` `.` `?` `:` as well, implies it by `hd_plain`), one of the three reads it:

* `park_land` — the park's production (`Node`) reads nothing, or lands there on a flow node or on the first
  implicit key of a block mapping (`Land`).  Its two column premises are facts of the scanner's cursor behind an
  indicator; they are premises here.
* `tails_land` — the tails read nothing, or a mapping level's next entry starts there with an implicit key
  (`TailKey`).
* `rest_land` — the rest of the stream does not read it.

Grammar only: no scanner step is read here.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf mapTail_of_entries)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- A content character: what a flow node or an implicit key starts at; no property, and none of `-` `.` `%` `?`
`:`, which a marker, a directive or a block indicator may start with. -/
def CP (ch : Char) (r : List Char) : Prop :=
  FlowP ch r ∧ ¬ PropP ch r ∧ ch ≠ '\uFEFF' ∧ ch ≠ '-' ∧ ch ≠ '.' ∧ ch ≠ '%' ∧ ch ≠ '?' ∧ ch ≠ ':'

/-- The plain scalar's head: what a flow node or an implicit key starts at, no property, no `%`.  Unlike `CP` it admits
`-` `.` `?` `:` before a plain character. -/
def PlainP (ch : Char) (r : List Char) : Prop := FlowP ch r ∧ ¬ PropP ch r ∧ ch ≠ '\uFEFF' ∧ ch ≠ '%'

lemma CP.plain {ch : Char} {r : List Char} (h : CP ch r) : PlainP ch r := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩
lemma hd_plain {q : SurfPos} (h : Hd CP q) : Hd PlainP q := h.mono fun _ _ => CP.plain

/-- An implicit key at `q`, its `:` and value, and the other entries of the mapping at `q`'s column. -/
def KeyAt (q b : SurfPos) (e : List Event) : Prop :=
  ∃ u e₁ e₂, TImplicitKey q u e₁ ∧ e = e₁ ++ e₂ ∧
    TSeq (Lift (GLit ':')) (TSeq (Val q.col) (TCompactMapTail q.col)) u b e₂

/-- A block production read at the content character its separations end at: a flow node and its comments,
or the first implicit key of a mapping. -/
def Land (a b : SurfPos) (e : List Event) : Prop :=
  (∃ n m₀, TFlowNode n .flowOut (skipSep a) m₀ e ∧ SSLComments m₀ b) ∨ KeyAt (skipSep a) b e

lemma cp_ns {ch : Char} {r : List Char} (h : CP ch r) : NsP ch r := flowP_ns h.1

/-- No block indicator at a plain head: a `-`, `:` or `?` there has no blank behind it. -/
lemma plainP_ind {d ch : Char} {r : List Char} (hd : d = '-' ∨ d = ':' ∨ d = '?') (p : PlainP ch r)
    (q : IndP d ch r) : False := by
  obtain ⟨rfl, hb⟩ := q
  exact Bool.false_ne_true ((p.1.2.2.2.2 hd).symm.trans hb)

/-- A block value right of column 0 starts at a separation. -/
lemma val_sepHead {w : Nat} {a b : SurfPos} {e : List Event} (h : Val w a b e) (hcol : 1 ≤ a.col) : SepHead a := by
  cases h with
  | left _ _ _ h => exact node_sepHead h hcol
  | right _ _ _ h => exact comments_sepHead' h.1 hcol

lemma question_blank {s : SurfPos} (h : BlockQuestionAt s) : blankHead s.chars = true := by
  obtain ⟨_ | ⟨d, r⟩, col⟩ := s
  · rfl
  · have := h.2
    simp only [List.head?_cons, Option.all_some, isBlankBool, isWhiteSpaceBool, isSpaceBool, isTabBool,
      isLineBreakBool, isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true, beq_iff_eq] at this
    simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq]
    rcases this with (h | h) | (h | h) <;> simp [h]

/-- A mapping entry at a content character starts with an implicit key. -/
lemma entry_key {k : Nat} {x m : SurfPos} {ev : List Event} (h : TBlockMapEntry k x m ev) (hx : Hd PlainP x) :
    ∃ u e₁ e₂, TImplicitKey x u e₁ ∧ ev = e₁ ++ e₂ ∧ TSeq (Lift (GLit ':')) (Val k) u m e₂ := by
  obtain ⟨ch, r, col, rfl, hcp⟩ := hx
  have ind : ∀ {d : Char} {s₁ : SurfPos}, d = '-' ∨ d = ':' ∨ d = '?' → GLit d ⟨ch :: r, col⟩ s₁ →
      blankHead s₁.chars = true → False := fun hd hl hb => by cases hl; exact plainP_ind hd hcp ⟨rfl, hb⟩
  have one : ∀ {s₁ : SurfPos}, GLit ':' ⟨ch :: r, col⟩ s₁ → 1 ≤ s₁.col := fun hl => by cases hl; exact Nat.succ_pos _
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hl hb => exact (ind (.inr (.inr rfl)) hl (question_blank hb)).elim
  | explicitEmpty _ _ _ _ _ hl hb => exact (ind (.inr (.inr rfl)) hl (question_blank hb)).elim
  | implicitKeyNode _ _ s₁ s₂ _ e₁ e₂ hk hl hn =>
    exact ⟨s₁, e₁, e₂, hk, rfl, TSeq.mk (P := Lift (GLit ':')) (Q := Val k) _ _ _ [] _ ⟨hl, rfl⟩ (TAlt.left _ _ _ hn)⟩
  | implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc =>
    exact ⟨s₁, ev, [], hk, by simp, TSeq.mk (P := Lift (GLit ':')) (Q := Val k) _ _ _ [] [] ⟨hl, rfl⟩ (TAlt.right _ _ _ ⟨hc, rfl⟩)⟩
  | emptyKeyNode _ _ _ _ _ hl hn =>
    exact (ind (.inr (.inl rfl)) hl (sepHead_blank (node_sepHead hn (one hl)) (one hl))).elim
  | emptyKeyEmpty _ _ _ _ hl hc =>
    exact (ind (.inr (.inl rfl)) hl (sepHead_blank (comments_sepHead' hc (one hl)) (one hl))).elim

/-- A mapping's entries behind their indentation at a content character: the first key and the rest as a tail. -/
lemma entries_key {k : Nat} {s x m : SurfPos} {ev : List Event} (hi : SIndent k s x) (h : TBlockMapEntries k s m ev)
    (hx : Hd PlainP x) : ∃ u e₁ e₂, TImplicitKey x u e₁ ∧ ev = e₁ ++ e₂ ∧
      TSeq (Lift (GLit ':')) (TSeq (Val k) (TCompactMapTail k)) u m e₂ := by
  cases h with
  | single _ _ s₁ _ _ hi' he =>
    cases sindent_det hi hi'
    obtain ⟨u, e₁, e₂, hk, rfl, hv⟩ := entry_key he hx
    cases hv; rename_i hc hv
    refine ⟨u, e₁, _, hk, ?_, TSeq.mk _ _ _ _ _ hc (TSeq.mk _ _ _ _ [] hv (.nil _ _))⟩
    simp
  | cons _ _ s₁ s₂ _ ev1 ev2 hi' he hl ht =>
    cases sindent_det hi hi'
    obtain ⟨u, e₁, e₂, hk, rfl, hv⟩ := entry_key he hx
    cases hv; rename_i hc hv
    refine ⟨u, e₁, _, hk, ?_, TSeq.mk _ _ _ _ _ hc (TSeq.mk _ _ _ _ _ hv (mapTail_of_entries ht hl))⟩
    simp

/-- **A block node read at a content character.**  Its separations end there, at a flow node or at the first
implicit key of a block mapping; or it is empty. -/
lemma node_land {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Land a b e := by
  rcases node_shape hn h with hc | ⟨-, m₀, hf, hc⟩ | hb | ⟨-, P, e₁, e₂, hp, -⟩
  · exact .inl hc
  · exact .inr (.inl ⟨n, m₀, hf, hc⟩)
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hq.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> simp [PlainP, FlowP] at p).elim
    · exact (hq.clash (seq_head_at hi he) fun _ _ => plainP_ind (.inl rfl)).elim
    · obtain ⟨u, e₁, e₂, hk, rfl, hv⟩ := entries_key hi he hq
      have hcol : (skipSep a).col = n + k := by rw [sindent_col hi, c₂]; omega
      exact .inr (.inr ⟨u, e₁, e₂, hk, rfl, hcol ▸ hv⟩)
  · exact (hq.clash (props_hd hp) fun _ _ p q => p.2.1 q).elim

/-- **A block-indented production read at a content character**, behind an indicator at column `n`. -/
lemma indented_land {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Land a b e := by
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((compactSeq_head hs).mono fun _ _ => indP_ns (by decide)))] at hq
    exact (hq.clash (compactSeq_head hs) fun _ _ => plainP_ind (.inl rfl)).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i x e₁ e₂ he ht
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    rw [hs₁] at hq
    obtain ⟨u, k₁, k₂, hk, rfl, hv⟩ := entry_key he hq
    cases hv; rename_i hc hv
    have hw : s₁.col = n + 1 + m := by rw [sindent_col hi, hcol]
    refine .inr (.inr ?_)
    rw [hs₁]
    refine ⟨u, k₁, _, hk, ?_, TSeq.mk _ _ _ _ _ hc (TSeq.mk _ _ _ _ _ (hw ▸ hv) (hw ▸ ht))⟩
    simp
  | node _ _ _ _ _ hn => exact node_land (by omega) hn hq
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- A block value read at a content character. -/
lemma val_land {w : Nat} {a b : SurfPos} {e : List Event} (hcol : w + 1 ≤ a.col) (h : Val w a b e)
    (hq : Hd PlainP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Land a b e := by
  cases h with
  | left _ _ _ h => exact node_land hcol h hq
  | right _ _ _ h => exact .inl h

/-- A bare document read at a content character. -/
lemma bare_land {a b : SurfPos} {e : List Event} (h : TLBareDocument a b e) (hq : Hd PlainP (skipSep a)) :
    (SSLComments a b ∧ e = []) ∨ Land a b e := by
  cases h with
  | mk _ _ _ hn _ => exact node_land (Nat.zero_le _) hn hq

/-- A document marker where the grammar reads `---` or `...`: the separations end at it. -/
lemma follow_marker {P : Char → List Char → Prop} {p : SurfPos} (f : DocFollow p) (hd : Hd P p) :
    SCForbidden (skipSep p) := by
  obtain ⟨ch, r, col, rfl, -⟩ := hd
  rcases f with h | ⟨h0, hf⟩
  · cases h
  · simp only at h0; subst h0
    rw [(follow_self (.inr ⟨rfl, hf⟩)).1]; exact hf

/-- No document marker at a `CP` character: the marker premise where the head is not a plain scalar's. -/
lemma cp_markerFree {q : SurfPos} (h : Hd CP q) : ¬ SCForbidden q := fun hm => by
  obtain ⟨_, _, _, heq, hc⟩ := h
  cases hm <;> cases heq
  · exact hc.2.2.2.1 rfl
  · exact hc.2.2.2.2.1 rfl

/-- No explicit or directive document starts where the separations end at a content character. -/
lemma optAny_land {a b : SurfPos} {e : List Event} (h : TOpt TLAnyDocument a b e) (hq : Hd PlainP (skipSep a))
    (hm : ¬ SCForbidden (skipSep a)) :
    (skipSep b = skipSep a ∧ e = []) ∨ Land a b e := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some _ _ _ h =>
    cases h with
    | directive _ _ _ h =>
      have hd := dirDoc_hd h
      rw [← pct_dash_stop (hd.mono fun _ _ => Or.inl)] at hd
      exact (hq.clash hd fun _ _ p q => p.2.2.2 q).elim
    | explicit _ _ _ h => exact (hm (follow_marker (explicit_hd h).1 (explicit_hd h).2)).elim
    | bare _ _ _ h =>
      rcases bare_land h hq with ⟨hc, rfl⟩ | hl
      · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
      · exact .inr hl

/-- `Land` from a position with the same separations' end. -/
lemma Land.of_skip {a a' b : SurfPos} {e : List Event} (hs : skipSep a' = skipSep a) (h : Land a' b e) : Land a b e := by
  unfold Land at h ⊢; rwa [hs] at h

/-- **The park's production read at a content character**, outside flow with no property in front.  Behind a
`-`, a `?` or a `?` entry's `:` the cursor is one column past the indicator; behind another `:` it is past the
mapping's column.  The production reads nothing, or lands on a flow node or a mapping's first key. -/
lemma park_land {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event} (hp : (propsOf s).isEmpty = true)
    (h : Node i s a b e) (hq : Hd PlainP (skipSep a)) (hm : ¬ SCForbidden (skipSep a))
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ a.col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      a.col = topWidth s + 1) :
    (skipSep b = skipSep a ∧ e = []) ∨ Land a b e := by
  have fromC : ∀ {a b e}, (SSLComments a b ∧ e = []) ∨ Land a b e → (skipSep b = skipSep a ∧ e = []) ∨ Land a b e := by
    rintro a b e (⟨hc, rfl⟩ | hl)
    · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
    · exact .inr hl
  cases hpk : parkOf s <;> simp only [Node, hpk] at h
  · simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ e₁ e₂ hpre hdoc
    obtain ⟨hpre, rfl⟩ := hpre
    have hs : skipSep a₁ = skipSep a := by
      cases hpre with
      | comments _ _ hc => exact (gstar_slComment_skip hc).symm
      | bom rest col _ hc =>
        rw [skipSep_stop (by simp [SepStop])] at hq
        obtain ⟨_, _, _, heq, hcp⟩ := hq
        cases heq; exact absurd rfl hcp.2.2.1
    rcases optAny_land hdoc (hs ▸ hq) (hs ▸ hm) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr (hl.of_skip hs)
  · rcases body_cases h with hb | hc
    · exact fromC (bare_land hb hq)
    · exact fromC (.inl hc)
  · simp only [hp, ↓reduceIte] at h
    cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hc' hdoc
    obtain ⟨hc', rfl⟩ := hc'
    have hs : skipSep a₂ = skipSep a := ((sslComments_skip hc).trans (gstar_slComment_skip hc')).symm
    rcases optAny_land hdoc (hs ▸ hq) (hs ▸ hm) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr (hl.of_skip hs)
  · cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hd h
    cases h; rename_i a₃ e₃ e₄ he hbody
    have hs : skipSep a₁ = skipSep a := by
      rcases hc with hc | hc
      · exact (gstar_slComment_skip hc).symm
      · exact (sslComments_skip hc).symm
    cases hd with
    | nil =>
      have hx := explicit_hd (.withContent _ _ _ _ he.1 hbody)
      exact (hm (hs ▸ follow_marker hx.1 hx.2)).elim
    | cons _ _ _ _ _ h _ =>
      have hd' := directive_head h.1
      rw [← pct_dash_stop (hd'.mono fun _ _ => Or.inl), hs] at hd'
      exact (hq.clash hd' fun _ _ p q => p.2.2.2 q).elim
  ·
    split at h
    · rename_i hx; exact fromC (indented_land (hi (.inr (.inr ⟨hpk, hx⟩))) h hq)
    · rename_i hx; exact fromC (val_land (hv hpk (by simpa using hx)) h hq)
  · exact fromC (indented_land (hi (.inl hpk)) h hq)
  · exact fromC (indented_land (hi (.inr (.inl hpk))) h hq)
  · exact h.elim
  · exact h.elim

/-- **A block indicator and a flow node's first character do not start at the same place.**  Behind an indentation,
`-`, `:` or `?` before a blank or the end is not where the separations end at a flow node's first character: the
clash is read on the indicator's follower, so it holds at any head that is a `FlowP` (`CP`, `PlainP`). -/
lemma ind_flow_clash {n : Nat} {d : Char} {a s₁ : SurfPos} (hi : SIndent n a s₁) (hl : Hd (IndP d) s₁)
    (hd : d = '-' ∨ d = ':' ∨ d = '?') (hq : Hd FlowP (skipSep a)) : False := by
  obtain ⟨ch, r, col, rfl, rfl, hb⟩ := hl
  rw [sindent_skip hi, skipSep_stop (by rcases hd with rfl | rfl | rfl <;> simp [SepStop])] at hq
  obtain ⟨_, _, _, heq, hf⟩ := hq
  cases heq
  exact Bool.false_ne_true ((hf.2.2.2.2 hd).symm.trans hb)

/-- No `-` or `:` before a blank behind an indentation where the separations end at a content character: the
corollary of `ind_flow_clash` at `PlainP`. -/
lemma ind_clash {n : Nat} {d : Char} {a s₁ : SurfPos} (hi : SIndent n a s₁) (hl : Hd (IndP d) s₁)
    (hd : d = '-' ∨ d = ':') (hq : Hd PlainP (skipSep a)) : False :=
  ind_flow_clash hi hl (hd.imp_right .inl) (hq.mono fun _ _ h => h.1)

/-- The open levels' tails read at a content character by the mapping level `l`: the levels inside it read
nothing, its next entry is indented to the character and starts with an implicit key there. -/
def TailKey (i : String) (s : ScannerState) (ls : List FrameLevel) (a b : SurfPos) (e : List Event) : Prop :=
  ∃ pre l post a₀ m m' e₁ e₂ e₃, ls = pre ++ l :: post ∧ l.isSeq = false ∧ skipSep a₀ = skipSep a ∧
    SIndent l.width a₀ (skipSep a) ∧ LaterColonOk (skipSep a) ∧
    (∃ u k₁ k₂, TImplicitKey (skipSep a) u k₁ ∧ e₁ = k₁ ++ k₂ ∧ TSeq (Lift (GLit ':')) (Val l.width) u m k₂) ∧
    TCompactMapTail l.width m m' e₂ ∧ Tails i s post m' b e₃ ∧ e = e₁ ++ e₂ ++ e₃

lemma TailKey.cons {i : String} {s : ScannerState} {ls : List FrameLevel} {a b : SurfPos} {e : List Event}
    (l : FrameLevel) (h : TailKey i s ls a b e) : TailKey i s (l :: ls) a b e := by
  obtain ⟨pre, l', post, a₀, m, m', e₁, e₂, e₃, rfl, h⟩ := h
  exact ⟨l :: pre, l', post, a₀, m, m', e₁, e₂, e₃, rfl, h⟩

/-- A mapping level's tail read at a content character: nothing, or its next entry's implicit key. -/
lemma mapTail_land {w : Nat} {a b : SurfPos} {e : List Event} (h : TCompactMapTail w a b e) (hq : Hd PlainP (skipSep a)) :
    (b = a ∧ e = []) ∨ ∃ m e₁ e₂, SIndent w a (skipSep a) ∧ LaterColonOk (skipSep a) ∧
      (∃ u k₁ k₂, TImplicitKey (skipSep a) u k₁ ∧ e₁ = k₁ ++ k₂ ∧ TSeq (Lift (GLit ':')) (Val w) u m k₂) ∧
      TCompactMapTail w m b e₂ ∧ e = e₁ ++ e₂ := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons _ _ s₁ s₂ _ ev1 ev2 hi hl he ht =>
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    rw [hs₁] at hq ⊢
    exact .inr ⟨s₂, ev1, ev2, hi, hl, entry_key he hq, ht, rfl⟩

/-- **The open levels' tails read at a content character.**  They read nothing, or a mapping level's next
entry starts there with an implicit key. -/
lemma tails_land {i : String} {s : ScannerState} : ∀ (ls : List FrameLevel) {a b : SurfPos} {e : List Event},
    Tails i s ls a b e → Hd PlainP (skipSep a) → (b = a ∧ e = []) ∨ TailKey i s ls a b e
  | [], _, _, _, h, _ => .inl h
  | l :: ls, a, b, e, h, hq => by
    cases h; rename_i a₁ e₁ e₂ hl ht
    have key : ∀ {a' : SurfPos} {e₁ : List Event}, a' = a → TCompactMapTail l.width a' a₁ e₁ → l.isSeq = false →
        (b = a ∧ e₁ ++ e₂ = []) ∨ TailKey i s (l :: ls) a b (e₁ ++ e₂) := by
      rintro a' e₁ rfl hm hseq
      rcases mapTail_land hm hq with ⟨rfl, rfl⟩ | ⟨m, k₁, k₂, hi, hc, hk, hm', rfl⟩
      · rcases tails_land ls ht hq with ⟨rfl, rfl⟩ | hk
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (by simpa using hk.cons l)
      · exact .inr ⟨[], l, ls, a', m, a₁, k₁, k₂, e₂, rfl, hseq, rfl, hi, hc, hk, hm', ht, rfl⟩
    unfold LevelTail at hl
    split at hl
    · cases hl with
      | nil =>
        rcases tails_land ls ht hq with h | hk
        · exact .inl (by simpa using h)
        · exact .inr (by simpa using hk.cons l)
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

/-- No document suffix where the separations end at a content character. -/
lemma suffixes_land {a b : SurfPos} {e : List Event} (h : TStar TLDocumentSuffix a b e)
    (hm : ¬ SCForbidden (skipSep a)) :
    b = a ∧ e = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ hs => exact (hm (follow_marker (suffix_hd hs).1 (suffix_hd hs).2)).elim

/-- **The rest of the stream reads no content character**: behind the open document's node and its levels'
tails, the separations end at a document marker or at the end. -/
lemma rest_land {a b : SurfPos} {e : List Event} (h : Rest a b e) (hm : ¬ SCForbidden (skipSep a)) :
    skipSep b = skipSep a := by
  cases h; rename_i a₁ e₁ e₂ hs ht
  obtain ⟨rfl, -⟩ := suffixes_land hs hm
  clear hs
  induction ht with
  | nil => rfl
  | cons s₁ s₂ s₃ _ _ hstep _ ih =>
    have h12 : skipSep s₂ = skipSep s₁ := by
      cases hstep with
      | left _ _ _ h =>
        cases h; rename_i hp _
        cases hp; rename_i hs _
        exact (hm (follow_marker (suffix_hd hs).1 (suffix_hd hs).2)).elim
      | right _ _ _ h =>
        cases h; rename_i x _ _ hc h
        cases h; rename_i y _ _ ho hs
        have hx : skipSep x = skipSep s₁ := (gstar_slComment_skip hc.1).symm
        have hy : y = x := by
          cases ho with
          | none => rfl
          | some _ _ _ he =>
            exact (hm (hx ▸ follow_marker (explicit_hd he).1 (explicit_hd he).2)).elim
        subst hy
        rw [(suffixes_land hs (hx ▸ hm)).1, hx]
    rw [ih (h12 ▸ hm), h12]

end L4YAML.Tests.Guards.OwedHere
