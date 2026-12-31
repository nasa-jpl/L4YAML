import Tests.Guards.Proofs.QuoteReadingAt
import Tests.Guards.Proofs.OwedAliasStep

/-!
# `BlockBare`: the cursor's walk outside flow with no property in front (item 932)

`blockBare` proves the first of the three goals `QuoteReadingAt` is derived from (`quoteReadingAt_of_walks`).  `BlockProp`
and `FlowWalk` stay open, so `QuoteReadingAt` is still derived behind them and no leaf is paid.

The cursor relation is the park's production, the open levels' tails and the rest of the stream.  Where its separations end
at a quote, the park's production reads nothing or a flow node opens there at the open levels' indentation or deeper, or as
an implicit key (`park_opens`); a tail reads it as a mapping's next implicit key (`tails_land`); the rest of the stream does
not read it (`rest_land`).  `Opens.reads` turns the node into the quoted scalar.  The block lemmas of `OwedHereBlock` end in
`Land`, which forgets the node's indentation; a double-quoted scalar on several lines needs it, so they are restated here
with `Opens`.

The indices (Rule 8): `a`, `b`, `x`, `u` are surface positions; `e` the reading's events and `n`, `w` the production's own
indentation (obligations); `i`, `s` the input and the scanner state; `topWidth s`, `parkOf s`, `levelsOf s`, `floor s`,
`surf i s` projections of it.  None ranges over the scan's history; no lemma has a `TraceOf` premise.
-/

namespace L4YAML.Tests.Guards.QuoteReadingAt
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Proofs.StepFacts

/-- a quote -/
def Q (ch : Char) (_ : List Char) : Prop := ch = '"' ∨ ch = '\''

lemma q_cp {ch : Char} {r : List Char} (h : Q ch r) : CP ch r := by
  rcases h with rfl | rfl <;> simp [CP, FlowP, PropP, isNsChar] <;> decide

lemma Opens.mono {n m : Nat} {q : SurfPos} (h : Opens n q) (hm : m ≤ n) : Opens m q := by
  obtain ⟨k, c, y, e, h, hn⟩ := h
  exact ⟨k, c, y, e, h, hn.imp_left (Nat.le_trans hm)⟩

/-- An implicit key at a quote is a flow node read as a key. -/
lemma key_opens {n : Nat} {x u : SurfPos} {e : List Event} (h : TImplicitKey x u e) (hx : Hd Q x) : Opens n x := by
  cases h with
  | jsonKey _ s₁ _ _ hn _ => exact ⟨0, .blockKey, s₁, e, hn, .inr (.inl rfl)⟩
  | yamlKey _ s₁ _ hpl _ =>
    obtain ⟨ch, r, col, rfl, hc⟩ := hx
    exact (plain_not_lit hpl (.mk _ _) (by rcases hc with rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl <;> decide)).elim

/-- `node_land` with the node's indentation kept. -/
lemma node_opens {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd Q (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Opens n (skipSep a) := by
  have hc := hq.mono fun _ _ => q_cp
  rcases node_shape hn h with hc' | ⟨-, m₀, hf, -⟩ | hb | ⟨-, P, e₁, e₂, hp, -⟩
  · exact .inl hc'
  · exact .inr ⟨n, _, m₀, e, hf, .inl (Nat.le_refl _)⟩
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hc.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> simp [CP, FlowP] at p).elim
    · exact (hc.clash (seq_head_at hi he) fun _ _ p q => p.2.2.2.1 q.1).elim
    · obtain ⟨u, e₁, e₂, hk, -, -⟩ := entries_key hi he (hd_plain hc)
      exact .inr (key_opens hk hq)
  · exact (hc.clash (props_hd hp) fun _ _ p q => p.2.1 q).elim

/-- `indented_land` with the node's indentation kept. -/
lemma indented_opens {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd Q (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Opens (n + 1) (skipSep a) := by
  have hc := hd_plain (hq.mono fun _ _ => q_cp)
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    exact (ind_clash hi (compactSeq_head hs) (.inl rfl) hc).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i x e₁ e₂ he ht
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    rw [hs₁] at hq hc ⊢
    obtain ⟨u, k₁, k₂, hk, -, -⟩ := entry_key he hc
    exact .inr (key_opens hk hq)
  | node _ _ _ _ _ hn => exact node_opens (by omega) hn hq
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

lemma val_opens {w : Nat} {a b : SurfPos} {e : List Event} (hcol : w + 1 ≤ a.col) (h : Val w a b e)
    (hq : Hd Q (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Opens (w + 1) (skipSep a) := by
  cases h with
  | left _ _ _ h => exact node_opens hcol h hq
  | right _ _ _ h => exact .inl h

lemma land_opens {a b : SurfPos} {e : List Event} (h : Land a b e) (hq : Hd Q (skipSep a)) : Opens 0 (skipSep a) := by
  rcases h with ⟨n, m₀, hn, -⟩ | ⟨u, e₁, e₂, hk, -, -⟩
  · exact ⟨n, _, m₀, e, hn, .inl (Nat.zero_le _)⟩
  · exact key_opens hk hq

/-- **The park's production read at a quote** (`park_land` with the indentation kept): it reads nothing, or a flow node
opens there at the open levels' indentation or deeper, or as a key. -/
lemma park_opens {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event} (hp : (propsOf s).isEmpty = true)
    (h : Node i s a b e) (hq : Hd Q (skipSep a))
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ a.col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      a.col = topWidth s + 1)
    (hd : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
      levelsOf s = []) :
    (skipSep b = skipSep a ∧ e = []) ∨ Opens (floor s) (skipSep a) := by
  have fromC : (SSLComments a b ∧ e = []) ∨ Opens (topWidth s + 1) (skipSep a) →
      (skipSep b = skipSep a ∧ e = []) ∨ Opens (floor s) (skipSep a) := by
    rintro (⟨hc, rfl⟩ | ho)
    · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
    · exact .inr (ho.mono (by unfold floor; split <;> omega))
  by_cases hdoc : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive
  · have h0 : floor s = 0 := by simp [floor, hd hdoc]
    rcases park_land hp h (hd_plain (hq.mono fun _ _ => q_cp)) (cp_markerFree (hq.mono fun _ _ => q_cp)) hv hi with h | h
    · exact .inl h
    · exact .inr (h0 ▸ land_opens h hq)
  · cases hpk : parkOf s <;> simp only [Node, hpk] at h
    case value =>
      split at h
      · rename_i hx; exact fromC (indented_opens (hi (.inr (.inr ⟨hpk, hx⟩))) h hq)
      · rename_i hx; exact fromC (val_opens (hv hpk (by simpa using hx)) h hq)
    case blockEntry => exact fromC (indented_opens (hi (.inl hpk)) h hq)
    case key => exact fromC (indented_opens (hi (.inr (.inl hpk))) h hq)
    case finished => exact h.elim
    case other => exact h.elim
    all_goals exact (hdoc (by simp [hpk])).elim

/-- The cursor's column behind an indicator, off the scan: `park_land`'s two column premises. -/
lemma park_cols {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0) (hp : propsOf s = []) :
    (parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col) ∧
    (parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      (surf i s).col = topWidth s + 1) := by
  have htw := topWidth_eq path
  have h2 : (surf i s).col = s.col := rfl
  have last : ∀ {k : Park} {t : YamlToken}, parkTok k = some t → parkOf s = k →
      ∃ L v, s.tokens.toList = L ++ [v] ∧ v.val = t ∧ s.col = v.pos.col + 1 := by
    intro k t hk hpk
    obtain ⟨L, v, hl, hv⟩ := park_last path hp hk hpk
    exact ⟨L, v, hl, hv, (offset_behind_indicator path hl (wd := 1) (by rw [hv]; cases k <;> cases hk <;> rfl)).2.2⟩
  refine ⟨fun hk _ => ?_, ?_⟩
  · obtain ⟨L, v, hl, hv, h1⟩ := last (k := .value) rfl hk
    have := surf_col_behind_value path hf hl hv
    rw [htw]; omega
  · rintro (hk | hk | ⟨hk, he⟩)
    · obtain ⟨L, v, hl, hv, h1⟩ := last (k := .blockEntry) rfl hk
      have := surf_col_behind_indicator path hf hl (.inl hv)
      rw [htw]; omega
    · obtain ⟨L, v, hl, hv, h1⟩ := last (k := .key) rfl hk
      have := surf_col_behind_indicator path hf hl (.inr hv)
      rw [htw]; omega
    · obtain ⟨L, v, hl, hv, h1⟩ := last (k := .value) rfl hk
      rcases L4YAML.Proofs.KeySlot.colonAtIndent_of_prefix path hf v
        (by rw [← Array.getLast?_toList, hl]; simp) hv with h3 | h3
      · rw [htw]; omega
      · rw [← htw, explicit_not_implicit he] at h3; cases h3

/-- **`BlockBare`**: outside flow with no property in front, where the cursor's separations end at a quote the grammar
reads that quoted scalar, a double-quoted one at the open levels' indentation. -/
lemma blockBare : BlockBare := by
  intro i s path hC ⟨hf, hp0⟩
  have hp : (propsOf s).isEmpty = true := by simp [hp0]
  have hd : ∀ (q : SurfPos) (c : Char), c = '"' ∨ c = '\'' → q.chars.head? = some c → Hd Q q := by
    rintro ⟨_ | ⟨ch, r⟩, col⟩ c hc hq
    · cases hq
    · obtain rfl : ch = c := by simpa using hq
      exact ⟨_, _, _, rfl, hc⟩
  suffices h : Hd Q (skipSep (surf i s)) → Opens (floor s) (skipSep (surf i s)) from
    ⟨fun hq => (h (hd _ _ (.inl rfl) hq)).reads.1 hq, fun hq => (h (hd _ _ (.inr rfl) hq)).reads.2 hq⟩
  intro hq
  have hcp : Hd CP (skipSep (surf i s)) := hq.mono fun _ _ => q_cp
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  -- the head reads nothing: a tail reads the quote as its next key; the rest of the stream cannot
  have tail : skipSep m = skipSep (surf i s) → Opens (floor s) (skipSep (surf i s)) := fun hsk => by
    rcases tails_land (levelsOf s) hTl (hd_plain (hsk ▸ hcp)) with ⟨rfl, -⟩ |
      ⟨pre, l, post, a₀, m₁, m₂, k₁, k₂, k₃, -, -, -, -, -, ⟨u, x₁, x₂, hk, -, -⟩, -⟩
    · have hr := rest_land hR (cp_markerFree (hsk ▸ hcp))
      obtain ⟨cs, col⟩ := fin
      obtain rfl : cs = [] := hfin
      rw [skipSep_stop (by simp [SepStop]), hsk] at hr
      obtain ⟨ch, r, c, heq, -⟩ := hq
      rw [← hr] at heq; cases heq
    · exact key_opens (hsk ▸ hk) hq
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp] at hH
  split at hH
  · cases hH with
    | left _ _ _ h => exact tail (done_skip h).1
    | right _ _ _ h => exact (colonVal_clash h.2 (hd_plain hcp)).elim
  · obtain ⟨hv, hi⟩ := park_cols path hf hp0
    rcases park_opens hp hH hq hv hi (doc_levels path hp) with ⟨hsk, -⟩ | ho
    · exact tail hsk
    · exact ho

end L4YAML.Tests.Guards.QuoteReadingAt
