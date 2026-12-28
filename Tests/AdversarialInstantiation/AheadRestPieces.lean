module

public import Tests.AdversarialInstantiation.AheadRestScan
public meta import Tests.AdversarialInstantiation.AheadRestScan

@[expose] public section

/-!
# `SideAheadRest` by route A: the predictions of its two items, and their pieces

The pieces: 1 `NoColon` gives `ColonKey` (`colonKey_of_noColon`, built); 2 `NoColon` rides the scalar's step; 3 it rides a
second property's step; 4 the side's premises give it at a property that saves its key; 5 at a second property; 6 the side.
Predictions, written before any instrument or build of this file.  No statement changes in either item.

First item (pieces 1-3, stop 150):

* P1: pieces 2 and 3 take at most 55 lines, one shared lemma for the step and one reading of each kind of content; with piece 1
  at most 105.
* P2: no premise beyond the scan's path: the indent check and the key flag are down behind a property
  (`park_kind_of_prefix`), so the landing keeps the stack and the key.
* P3: `NoColon` pays the two sides already paid: `sideAheadValue` and `sideAheadSeq`, 176 lines together, are at most 60
  over the pieces, and the library does not grow.
* P4: no side is closed and no pin of `TraceSidesCensus` moves (21 of 25); no `native_decide` site is added.

Second item (pieces 4-6, stop 150):

* Q1: piece 4 has no counterexample over an exhaustive set of short inputs, with `Depth0`, `TFrames0` and `PropColonKey`
  dropped from its premise (they are no Booleans): `NoColon` holds behind every property that saves its key on `KeyOwed`,
  off `PropValueStep` and `PropSeqStep`.
* Q2: of the sides of `KeyOwed` no row has shown at such a property, one is reached: a mapping level's column behind a tab
  (` a: b⏎⇥&x c: d`), paid by the tab.  `SeqTop` is reached only at `PropSeqStep`.  `OpenFinished`, the park at a line's
  start, the landing at or left of the level, a mapping level's column on the park's own line, and the later line are not.
* Q3: a second property on the first one's line has `NoColon` behind it wherever the side asks it, and the first one had it:
  no step has a clear run and `PropRunOwed` with it.
* Q4: pieces 4-6 take at most 140 lines, piece 4 at most 90 of them; the side is closed at every input by a term in
  `TraceSides`' field, 22 of 25, with no hypothesis and no caller's premise.
-/

namespace Tests.AdversarialInstantiation.P1012P
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Tests.AdversarialInstantiation.P1012S

/-- `NoColon` rides a content step on its line that keeps the key's position. -/
lemma noColon_content {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c)
    (h_ok : scanNextToken s = .ok (some t)) (hl : p.line = s.line) (hl' : t.line = p.line)
    (hk : t.simpleKey.pos = p.simpleKey.pos) (h : NoColon s) : NoColon t := by
  obtain ⟨hi, hs⟩ := preprocess_of_line_eq hp hl
  have hk : t.simpleKey.pos = s.simpleKey.pos := by rw [← hs ha]; exact hk
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  have e1 : t.implicitValueLine = s.implicitValueLine := by
    rw [ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2,
      ← StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp]; split <;> rfl
  have e2 : t.docStartLine = s.docStartLine := by
    rw [ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ hc.2.2,
      ← StreamAccum.preprocess_preserves_docStartLine _ _ _ hp]; split <;> rfl
  have e3 : t.indents = s.indents := by
    rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2,
      ← hi ((bundle_of_prefix path).cf.floor hn)]; split <;> rfl
  unfold NoColon at h ⊢
  rw [e1, e2, hl', hl, scanNextToken_input hcorr h_ok, hk]
  exact h.imp_right (·.imp_right (·.imp_left (·.of_eq e3 (by rw [hk]))))

/-- What a base property's step leaves: the key and the line of its landing, the indent check and the key flag down. -/
lemma prop_step {s p t : ScannerState} {c : Char} (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!') :
    t.simpleKey = p.simpleKey ∧ t.line = p.line ∧ t.needIndentCheck = false ∧ t.simpleKeyAllowed = false := by
  have hk := StreamAccum.preprocess_some_peek hp
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  obtain ⟨f1, f2⟩ := dispatchContent_prop_flags (by split <;> exact hk) hc.2.2 hcc
  have f3 := StreamAccum.preprocess_nic_false_of_noflow _ _ _ hp hf
  refine ⟨?_, ?_, by rw [f1]; split <;> exact f3, f2⟩ <;> rcases hcc with rfl | rfl
  · rw [(StreamAccum.dispatchContent_anchor_simpleKey hc.2.2).1, StreamAccum.allowDirectives_update_simpleKey]
  · rw [(StreamAccum.dispatchContent_tag_simpleKey hc.2.2).1, StreamAccum.allowDirectives_update_simpleKey]
  · rw [(PropsRunLineCoupling.dispatchContent_anchor_line_nic (by split <;> exact hk) hc.2.2).1]; split <;> rfl
  · rw [(PropsRunLineCoupling.dispatchContent_tag_line_nic (by split <;> exact hk) hc.2.2).1]; split <;> rfl

/-- Piece 2: `NoColon` behind a property's step gives `PropAheadFree`. -/
lemma aheadFree_of_noColon {input : String} {sp : SurfPos} {s : ScannerState} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false) (h : NoColon s) :
    PropAheadFree sp s := by
  intro p c t hp hc h_ok _ _ hno
  unfold PropOwed at hno
  simp only [not_or, ne_eq, Decidable.not_not, Nat.not_lt] at hno
  obtain ⟨h1, -, h3, h4, h5, hl1, hl2, -, -⟩ := hno
  have hl0 : p.line = s.line := Nat.le_antisymm hl2 (preprocess_line_ge hp)
  refine colonKey_of_noColon ((bundle_of_prefix path).step h_ok) ?_ (noColon_content path hn ha hp hc h_ok hl0 hl1 ?_ h)
  · rw [ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2, ← h0,
      ← StreamAccum.preprocess_preserves_flowLevel _ _ _ hp]; split <;> rfl
  · rw [(StreamAccum.dispatchContent_value_key_facts hc.2.2 h1 h3 h4 h5).1.2.2, StreamAccum.allowDirectives_update_simpleKey]

/-- Piece 3: `NoColon` rides a second property on the first one's line. -/
lemma noColon_prop {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!')
    (h_ok : scanNextToken s = .ok (some t)) (hln : p.line = s.line) (h : NoColon s) : NoColon t :=
  have hk := prop_step h0 hp hc hcc
  noColon_content path hn ha hp hc h_ok hln hk.2.1 (congrArg _ hk.1) h

/-- `sideAheadValue` over the pieces. -/
lemma sideAheadValue' (input : String) : SideAheadValue input := by
  intro sc s' B h0 ⟨p, c, hp, hc, hcc, hv, _⟩
  obtain ⟨-, hl, hn, ha⟩ := prop_step B.2.1 hp hc hcc
  refine aheadFree_of_noColon (B.2.2.1.step B.1) h0 hn ha (.inl ?_)
  rw [ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2, hl, ← hv]
  split <;> rfl

/-- `sideAheadSeq` over the pieces. -/
lemma sideAheadSeq' (input : String) : SideAheadSeq input := by
  intro sc s' B h0 ⟨p, c, hp, hc, hcc, hs, top, ht, hq, htc⟩
  obtain ⟨hk, -, hn, ha⟩ := prop_step B.2.1 hp hc hcc
  refine aheadFree_of_noColon (B.2.2.1.step B.1) h0 hn ha (.inr (.inr (.inl ?_)))
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have hi : s'.indents = p.indents := by
    rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2]; split <;> rfl
  unfold StreamAccum.SeqTopKey
  rw [hi, ht, hk, (preprocess_saved_key_post hs hf hp).2.2]
  simp [hq, htc]

end Tests.AdversarialInstantiation.P1012P
