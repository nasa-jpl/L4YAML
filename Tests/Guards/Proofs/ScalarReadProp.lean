import Tests.Guards.Proofs.ScalarReadBare
import Tests.Guards.Proofs.BlockPropWalk
import Tests.Guards.Proofs.TailPeel

/-!
# Item 1013 — the property pieces of `ScalarRead`

`propBar` and `propCut` prove `PropBar` and `PropCut` as `ScalarReadSkeleton` states them, from one reading of the head's six
alternatives at `|` or `>` (`prop_head`).  `IndentBar false` is not proved here, so `scalarRead_props` keeps it as a
hypothesis and the leaf `here × blockScalar` stays open.

The indices (Rule 8): `a`, `b`, `x`, `y` are surface positions; `e`, `ev` events and `n`, `c` a production's own
indentation and context (obligations); `i`, `s` the input and the scanner state, read through their projections.
-/

namespace L4YAML.Tests.Guards.ScalarReadSkeleton
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.ScalarReadPrice L4YAML.Tests.Guards.HereBlockPrice
open L4YAML.Tests.Guards.QuoteReadingAt (directive_bare docProp_of_park levels_docProp)
open L4YAML.Tests.Guards.TailPeel (right_of_level)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.PreprocessIndentStable (minContentIndentOf)

/-- Behind a property, at `|` or `>`, the head reads separations only or the park's block node. -/
lemma prop_head {i : String} {s : ScannerState} {b : SurfPos} {e : List Event} (hp : (propsOf s).isEmpty = false)
    (hq : Hd BarP (skipSep (surf i s))) (hH : BlockHead i s (surf i s) b e) : skipSep b = skipSep (surf i s) ∨
      ((∃ c, TBlockNode (nodeN s) c (surf i s) b e) ∧ (parkOf s ≠ .finished ∧ parkOf s ≠ .other) ∧ (nodeN s = topWidth s + 1 ∨
        parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd)) := by
  simp only [BlockHead, hp, Bool.false_eq_true, ↓reduceIte] at hH
  obtain ⟨-, hH⟩ := hH
  have flow : ∀ {n : Nat} {c : YamlContext} {x y : SurfPos} {ev : List Event}, skipSep (surf i s) = skipSep x →
      TFlowNode n c x y ev → False := fun hs hn => by
    have hd := flowNode_head hn
    rw [hs, skipSep_stop (nsP_sepStop (hd.mono fun _ _ => flowP_ns))] at hq
    exact bar_clash hq hd fun _ _ h => ⟨h.2.2.1, h.2.2.2.1⟩
  rcases hH with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact .inl (done_skip h).1
  rcases h with ⟨_, _, _, ⟨a₁, a₂, hs, -, hn, -⟩⟩ | ⟨_, _, _, h⟩
  · exact (flow (sep_skip hs) hn).elim
  rcases h with ⟨_, _, _, ⟨a₁, k, hc, he⟩⟩ | ⟨_, _, _, h⟩
  · rcases he with he | he
    · obtain ⟨x, hi, hd⟩ := seqEntries_first he
      exact (coll_bar (n := 0) (c := .blockIn) hq (.none _) hc hi hd (fun _ _ => indP_ns ⟨by decide, by decide⟩)
        fun _ _ h => by rw [h.1]; decide).elim
    · obtain ⟨x, _, _, hi, hen⟩ := mapEntries_first he
      exact (coll_bar (n := 0) (c := .blockIn) hq (.none _) hc hi (mapEntry_head hen) (fun _ _ => mapP_ns) mapP_bar).elim
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · have doc : nodeN s = 0 → TLBareDocument (surf i s) b e → ∃ c, TBlockNode (nodeN s) c (surf i s) b e :=
      fun h0 h => by cases h with | mk _ _ _ hn _ => exact ⟨_, h0 ▸ hn⟩
    have val : ∀ {c : YamlContext}, nodeN s = topWidth s + 1 →
        TAlt (TBlockNode (topWidth s + 1) c) (Lift SSLComments) (surf i s) b e →
        skipSep b = skipSep (surf i s) ∨ ∃ c, TBlockNode (nodeN s) c (surf i s) b e := fun h0 h => by
      cases h with
      | left _ _ _ h => exact .inr ⟨_, h0 ▸ h⟩
      | right _ _ _ h => exact .inl (sslComments_skip h.1).symm
    cases hpk : parkOf s <;> simp only [PropNode, Node, hpk, hp, Bool.false_eq_true, ↓reduceIte] at h
    case streamStart => exact .inr ⟨doc (by simp [nodeN, hpk]) h, by decide, .inr (.inl rfl)⟩
    case documentStart =>
      rcases body_cases h with hb | hc
      · exact .inr ⟨doc (by simp [nodeN, hpk]) hb, by decide, .inr (.inr (.inl rfl))⟩
      · exact .inl (sslComments_skip hc.1).symm
    case documentEnd => exact .inr ⟨doc (by simp [nodeN, hpk]) h, by decide, .inr (.inr (.inr rfl))⟩
    case directive => simp [directive_bare hpk] at hp
    case value => exact (val (by simp [nodeN, hpk]) h).imp id fun h => ⟨h, by decide, .inl (by simp [nodeN, hpk])⟩
    case blockEntry => exact (val (by simp [nodeN, hpk]) h).imp id fun h => ⟨h, by decide, .inl (by simp [nodeN, hpk])⟩
    case key => exact (val (by simp [nodeN, hpk]) h).imp id fun h => ⟨h, by decide, .inl (by simp [nodeN, hpk])⟩
    case finished => exact h.elim
    case other => exact h.elim
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · obtain ⟨-, h⟩ := h
    cases h; rename_i a₁ e₁ e₂ hs h
    cases h; rename_i a₂ e₂ e₃ hn _
    exact (flow (sepInLine_skip hs.1) hn).elim
  · exact (colonVal_bar h.2 hq).elim

/-- `PropBar`: behind a property the head reads separations only, or the park's node as the scalar. -/
lemma propBar : PropBar := by
  intro i s b e hp hq hH
  rcases prop_head hp hq hH with h | ⟨⟨c, hn⟩, hk, -⟩
  · exact .inl h
  · rcases node_bar hn hq with ⟨hc, -⟩ | hl
    · exact .inl (sslComments_skip hc).symm
    · exact .inr ⟨hl, hk⟩

/-- No scalar read at `|` or `>` ends where separations alone end. -/
lemma bar_skip {n : Nat} {a b : SurfPos} (hq : Hd BarP (skipSep a)) (hc : skipSep b = skipSep a)
    (hB : BarAt n (skipSep a) b) : False := by
  obtain ⟨p, hp, hpb⟩ := hB
  obtain ⟨ch, r, col, e, -⟩ := hq
  rw [e] at hp
  have h1 := (blockScalarStop_suffix hp).1.length_le
  have h2 := (L4YAML.Proofs.SurfaceSpan.sslComments_suffix hpb).length_le
  have h3 : (skipSep b).chars <:+ b.chars := skip_suffix _ _ _
  rw [hc, e] at h3
  have h4 := h3.length_le
  simp only [List.length_cons] at h4; omega

/-- `PropCut`: behind a property the scalar the head reads stands at the top level's column or right of it. -/
lemma propCut : PropCut := by
  intro i s b e path hf hp hq hH hB
  rcases prop_head hp hq hH with h | ⟨⟨c, hn⟩, -, h0 | hk⟩
  · exact (bar_skip hq h hB).elim
  · cases hl : levelsOf s with
    | nil => rfl
    | cons l r =>
      have hw : topWidth s = l.width := by simp [topWidth, hl]
      have hr := right_of_level path hf hp (l := l) (by simp [hl])
      have hcol : (surf i s).col = s.col := rfl
      rw [← hl]
      rcases node_colB (by omega) hn hq with hc | hge
      · exact (bar_skip hq (sslComments_skip hc.1).symm hB).elim
      · exact cut_top _ (by change topWidth s ≤ _; omega)
  · rw [levels_docProp path (docProp_of_park hp hk)]; rfl

/-- `ScalarRead` from `IndentBar false` alone: the one piece the leaf `here × blockScalar` still waits for. -/
lemma scalarRead_indent (I' : IndentBar false) : ScalarRead := scalarRead_props propBar propCut I'

#print axioms prop_head
#print axioms propBar
#print axioms bar_skip
#print axioms propCut
#print axioms scalarRead_indent

end L4YAML.Tests.Guards.ScalarReadSkeleton
