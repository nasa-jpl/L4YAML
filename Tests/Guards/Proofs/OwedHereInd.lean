/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedHereAlias

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf mapTail_of_entries)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- `-` (`true`) or `?` (`false`). -/
def ic (d : Bool) : Char := if d then '-' else '?'
def IndTail (d : Bool) (k : Nat) : TRel :=
  if d then TCompactSeqTail k else TSeq (OptT (ExplicitValue k)) (TCompactMapTail k)
/-- The indicator at `q`, its node and the other entries of the collection at `q`'s column. -/
def IndAt (d : Bool) (q b : SurfPos) : Prop :=
  ∃ y e, GLit (ic d) q y ∧
    TSeq (TBlockIndented q.col (if d then .blockIn else .blockOut)) (IndTail d q.col) y b e

lemma ic_ind (d : Bool) : ic d = '-' ∨ ic d = ':' ∨ ic d = '?' := by cases d <;> simp [ic]
lemma ind_ns {d : Bool} {q : SurfPos} (h : Hd (IndP (ic d)) q) : Hd NsP q :=
  h.mono fun _ _ => indP_ns (by cases d <;> exact ⟨by decide, by decide⟩)

lemma seqTail_of_entries {n : Nat} : ∀ {s b : SurfPos} {ev : List Event},
    TBlockSeqEntries n s b ev → TCompactSeqTail n s b ev
  | _, _, _, .single _ s s₁ s₂ _ s' ev1 hi hl hn hb => by
    simpa using TCompactSeqTail.cons n s s₁ s₂ s' s' ev1 [] hi hl hn hb (.nil _ _)
  | _, _, _, .cons _ s s₁ s₂ s₃ s' ev1 ev2 hi hl hn hb ht =>
    .cons n s s₁ s₂ s₃ s' ev1 ev2 hi hl hn hb (seqTail_of_entries ht)

/-- No implicit key starts at an indicator. -/
lemma key_ind {d : Bool} {q u : SurfPos} {e : List Event} (hq : Hd (IndP (ic d)) q) (h : TImplicitKey q u e) : False :=
  hq.clash (Q := FlowP) (by
    cases h with
    | jsonKey _ _ _ _ hf _ => exact flowNode_head hf
    | yamlKey _ _ _ hp _ => exact (contentHead_flowHead (plain_contentHead hp)).mono fun _ _ h => h.1) fun _ _ p f => flow_ind f p (ic_ind d)

/-- A mapping entry at the indicator `?`, with the entries behind it. -/
lemma entry_ind {d : Bool} {k : Nat} {q m b : SurfPos} {e e' : List Event} (hq : Hd (IndP (ic d)) q) (hk : q.col = k)
    (h : TBlockMapEntry k q m e) (ht : TCompactMapTail k m b e') : IndAt d q b := by
  subst hk
  have lit : ∀ {c y}, GLit c q y → c = '?' ∨ c = ':' → c = '?' ∧ d = false := fun hl hc => by
    cases hl; obtain ⟨_, _, _, h, h', -⟩ := hq; cases h; cases d <;> rcases hc with rfl | rfl <;> simp_all [ic]
  cases h with
  | explicit _ _ s₁ s₂ s₃ s₄ _ ev1 ev2 hl _ hb hi hc hv hx =>
    obtain ⟨-, rfl⟩ := lit hl (.inl rfl)
    exact ⟨_, _, hl, .mk _ _ _ _ _ hb (.mk _ _ _ _ _ (.right _ _ _ ⟨_, _, hi, hc, hv, hx⟩) ht)⟩
  | explicitEmpty _ _ _ _ _ hl _ hb =>
    obtain ⟨-, rfl⟩ := lit hl (.inl rfl)
    exact ⟨_, _, hl, .mk _ _ _ _ _ hb (.mk _ _ _ [] _ (.left _ _ _ ⟨rfl, rfl⟩) ht)⟩
  | implicitKeyNode _ _ _ _ _ _ _ hk _ _ => exact (key_ind hq hk).elim
  | implicitKeyEmpty _ _ _ _ _ _ hk _ _ => exact (key_ind hq hk).elim
  | emptyKeyNode _ _ _ _ _ hl _ => exact absurd (lit hl (.inr rfl)).1 (by decide)
  | emptyKeyEmpty _ _ _ _ hl _ => exact absurd (lit hl (.inr rfl)).1 (by decide)

/-- A collection's entries whose first stands at the indicator. -/
lemma entries_ind {d : Bool} {k : Nat} {s q b : SurfPos} {e : List Event} (hq : Hd (IndP (ic d)) q) (hs : s.col = 0)
    (hi : SIndent k s q) (h : TBlockSeqEntries k s b e ∨ TBlockMapEntries k s b e) : IndAt d q b ∧ q.col = k := by
  have hc : q.col = k := by rw [sindent_col hi, hs, Nat.zero_add]
  refine ⟨?_, hc⟩
  rcases h with h | h
  · obtain rfl : d = true := by
      obtain ⟨_, _, _, hx, hy, -⟩ := seq_head_at hi h
      obtain ⟨_, _, _, h, h', -⟩ := hq; rw [hx] at h; cases h; cases d <;> simp_all [ic]
    subst hc
    cases h with
    | single _ _ _ _ _ _ _ hi' hl _ hb => cases sindent_det hi hi'; exact ⟨_, _, hl, .mk _ _ _ _ _ hb (.nil _ _)⟩
    | cons _ _ _ _ _ _ _ _ hi' hl _ hb ht =>
      cases sindent_det hi hi'; exact ⟨_, _, hl, .mk _ _ _ _ _ hb (seqTail_of_entries ht)⟩
  · cases h with
    | single _ _ _ _ _ hi' he => cases sindent_det hi hi'; exact entry_ind hq hc he (.nil _ _)
    | cons _ _ _ _ _ _ _ hi' he hl ht => cases sindent_det hi hi'; exact entry_ind hq hc he (mapTail_of_entries ht hl)

/-- **A block node read at an indicator**: comments, or the collection it opens. -/
lemma node_ind {d : Bool} {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd (IndP (ic d)) (skipSep a)) :
    SSLComments a b ∨ (IndAt d (skipSep a) b ∧ n ≤ (skipSep a).col + 1) := by
  rcases node_shape hn h with hc | ⟨-, m₀, hf, -⟩ | hb | ⟨-, P, _, _, hp, -⟩
  · exact .inl hc.1
  · exact (hq.clash (flowNode_head hf) fun _ _ p f => flow_ind f p (ic_ind d)).elim
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hq.clash (scl_head hs) fun _ _ p q => by
        obtain ⟨rfl, -⟩ := p; cases d <;> rcases q with q | q <;> cases q).elim
    · obtain ⟨h1, h2⟩ := entries_ind hq c₂ hi (.inl he)
      exact .inr ⟨h1, by cases c <;> simp only [seqSpaces] at h2 <;> omega⟩
    · obtain ⟨h1, h2⟩ := entries_ind hq c₂ hi (.inr he)
      exact .inr ⟨h1, by omega⟩
  · exact (hq.clash (props_hd hp) fun _ _ p q => prop_ind q p (ic_ind d)).elim

/-- Behind an indicator at column `n`. -/
lemma indented_ind {d : Bool} {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd (IndP (ic d)) (skipSep a)) :
    SSLComments a b ∨ (IndAt d (skipSep a) b ∧ n ≤ (skipSep a).col) := by
  cases h with
  | compactSeq _ _ k _ s₁ _ _ hi hs =>
    obtain ⟨y, m, e₁, e₂, hl, hb, ht⟩ : ∃ y m e₁ e₂, GLit '-' s₁ y ∧ TBlockIndented (n + 1 + k) .blockIn y m e₁ ∧
        TCompactSeqTail (n + 1 + k) m b e₂ := by cases hs; exact ⟨_, _, _, _, by assumption, by assumption, by assumption⟩
    have hs : skipSep a = s₁ := by cases hl; rw [sindent_skip hi, skipSep_stop (by simp [SepStop])]
    have hw : s₁.col = n + 1 + k := by rw [sindent_col hi, hcol]
    rw [hs] at hq ⊢
    obtain rfl : d = true := by
      cases hl; obtain ⟨_, _, _, h, h', -⟩ := hq; cases h; cases d <;> simp_all [ic]
    exact .inr ⟨⟨_, _, hl, by rw [hw]; exact .mk _ _ _ _ _ hb ht⟩, by omega⟩
  | compactMap _ _ k _ s₁ _ _ hi hs =>
    obtain ⟨m, e₁, e₂, he, ht⟩ : ∃ m e₁ e₂, TBlockMapEntry (n + 1 + k) s₁ m e₁ ∧
        TCompactMapTail (n + 1 + k) m b e₂ := by cases hs; exact ⟨_, _, _, by assumption, by assumption⟩
    have hs : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    have hw : s₁.col = n + 1 + k := by rw [sindent_col hi, hcol]
    rw [hs] at hq ⊢
    exact .inr ⟨entry_ind hq hw he ht, by omega⟩
  | node _ _ _ _ _ hn => exact (node_ind (by omega) hn hq).imp_right fun h => ⟨h.1, by omega⟩
  | empty _ _ _ _ hc => exact .inl hc

end L4YAML.Tests.Guards.OwedHere
