import Tests.Guards.Proofs.ScalarReadProp
import Tests.Guards.Proofs.IndentOpenStatement

/-!
# Item 1014 — `IndentBar false`, and `ScalarRead`

`ind_open` and `pre_ind` prove `IndOpen` and `PreInd` as `IndentOpenStatement` states them; `indentBar_false` follows in
`indentBar_true`'s shape, `scalarRead` is `ScalarRead` with no hypothesis left, and `here_blockScalar` the leaf it gives.

The indices (Rule 8): `i`, `s`, `p`, `t` are the input and scanner states, read through their projections; `L`, `M`, `l`
token lists and `v`, `x` tokens (projections, `vals s`).  None ranges over the scan's history.
-/

namespace L4YAML.Tests.Guards.ScalarReadSkeleton
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.ScalarReadPrice L4YAML.Tests.Guards.HereBlockPrice
open L4YAML.Tests.Guards.QuoteReadingAt (directive_bare docProp_of_park levels_docProp)
open L4YAML.Tests.Guards.IndentOpen
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.DirectiveRuns (vals toks isDirTok)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.PreprocessIndentStable (minContentIndentOf)

lemma indProp_snoc (L : List YamlToken) (t : YamlToken) : indProp (L ++ [t]) =
    if (t.isNodeProperty || t == .placeholder) = true then indProp L
    else (t == .value || t == .blockEntry || t == .key) := by
  unfold indProp
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  by_cases hc : (t.isNodeProperty || t == .placeholder) = true
  · simp [hc]
  · simp only [hc]; cases t <;> rfl

/-- Where a directive may stand, no block indicator is the last token in front of the properties. -/
lemma allow_ind (L : List YamlToken) : L4YAML.Proofs.DirectiveReplay.allowRun false L = true → indProp L = false := by
  induction L using L4YAML.Proofs.DocStartLive.snoc_induction with
  | h0 => intro _; rfl
  | hs L t ih =>
    intro h; rw [L4YAML.Proofs.DirectiveReplay.allowRun_snoc] at h; rw [indProp_snoc]
    cases t <;> simp_all [L4YAML.Proofs.DirectiveReplay.allowStep, YamlToken.isNodeProperty]

/-- Behind a property, a park at a block indicator is `indProp`. -/
lemma indProp_of_park {s : ScannerState} (hp : (propsOf s).isEmpty = false)
    (hk : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key) : indProp (vals s) = true := by
  have key : indProp (vals s) = match ((s.tokens.toList.reverse.dropWhile fun t =>
      t.val.isNodeProperty || t.val == .placeholder).head?.map (·.val)) with
      | some .value | some .blockEntry | some .key => true
      | _ => false := by
    simp only [indProp, vals, toks, ← List.map_reverse, List.dropWhile_map, List.head?_map]; rfl
  rw [key]
  unfold parkOf at hk
  simp only [hp, Bool.not_false, Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hk
  have hx := List.head?_dropWhile_not (fun t : PT => t.val.isNodeProperty || t.val == YamlToken.placeholder)
    s.tokens.toList.reverse
  generalize List.dropWhile _ s.tokens.toList.reverse = D at hk hx ⊢
  rcases D with _ | ⟨x, R⟩
  · simp at hk
  · simp only [List.head?_cons] at hx
    have hph : (x.val != .placeholder) = true := by simp_all
    simp only [List.filter_cons, hph, ↓reduceIte, List.head?_cons, Option.map_some, Option.getD_some] at hk ⊢
    cases hv : x.val <;> simp_all [isDirective] <;> (try split at hk <;> simp_all)

/-- A preprocessing that leaves a block indicator last in front of the properties closed no level. -/
lemma pre_ind : PreInd := by
  intro s p c hpre h
  obtain ⟨s_u, s_skip, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have h1 : vals s_skip = vals s := by
    simp [vals, L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s s_skip hsk]
  have hi := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s s_skip hsk
  obtain ⟨M, hM, hMb, hsz⟩ : ∃ M, vals s_u = vals s ++ M ∧ (∀ t ∈ M, t = .blockEnd) ∧
      (s_u.indents.size : Int) = s.indents.size - M.length := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [h1], by simp, by simp [hi]⟩
    · obtain ⟨M, hv, hM, hs, -⟩ := L4YAML.Proofs.BlockBalance.unwindIndentsLoop_bal s_skip.indents.size s_skip s_skip.col
      exact ⟨M, by rw [← h1]; exact hv, hM, by rw [← hi]; exact hs⟩
  have hv : indProp (vals s ++ M) = true := by
    have h3 : vals (closeStaleExplicitKey (saveSimpleKey s_u)) = vals (saveSimpleKey s_u) := by simp [vals]
    rw [h3] at h
    rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases s_u with ⟨ht, -⟩ | ⟨ht, -⟩
    · rwa [show vals (saveSimpleKey s_u) = vals s_u by simp [vals, ht], hM] at h
    · rw [show vals (saveSimpleKey s_u) = (vals s_u ++ [.placeholder]) ++ [.placeholder] by simp [vals, toks, ht],
        indProp_snoc, indProp_snoc, hM] at h
      simpa using h
  rcases List.eq_nil_or_concat M with rfl | ⟨M', e, rfl⟩
  · refine ⟨by simpa using hv, ?_⟩
    rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,
      L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents]
    simp at hsz; omega
  · obtain rfl := hMb e (by simp)
    rw [List.concat_eq_append, ← List.append_assoc, indProp_snoc] at hv; simp [YamlToken.isNodeProperty] at hv

open L4YAML.Proofs.StepFacts (back_vals atIndent_of_prefix) in
/-- **Outside flow a level is open behind a block indicator and its properties**, along the scan. -/
lemma ind_open : IndOpen := by
  intro i s path
  induction path with
  | seed =>
    intro hf h
    exfalso; revert h; unfold scanSeed
    split <;> simp [indProp, vals, toks, ScannerState.consumeBOM, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
      ScannerState.emit, ScannerState.mk', YamlToken.isNodeProperty]
  | @step s t q hs ih =>
    intro hf h
    obtain ⟨p, c, hpre, hk⟩ := step_kind hs
    have last : ∀ {l : List YamlToken} {v : YamlToken}, vals t = l ++ [v] → (v.isNodeProperty || v == .placeholder ||
        v == .value || v == .blockEntry || v == .key) = false → False := by
      intro l v hl hv; rw [hl, indProp_snoc] at h; cases v <;> simp_all [YamlToken.isNodeProperty]
    have opn : 0 ≤ t.currentIndent → 1 < t.indents.size := fun h0 => by
      rcases Nat.lt_or_ge 1 t.indents.size with hl | hle
      · exact hl
      · have := (bundle_of_prefix (q.step hs)).base.currentIndent_of_size_le_one hle; omega
    have ind : ∀ {l : List YamlToken} {x : YamlToken}, vals t = l ++ [x] → x = .blockEntry ∨ x = .key →
        1 < t.indents.size := fun hl hx => by
      have hb := back_vals t; rw [hl, List.getLast?_concat] at hb
      obtain ⟨v, hm, hv⟩ := Option.map_eq_some_iff.mp hb
      have := (atIndent_of_prefix (q.step hs) hf v hm (by rcases hx with rfl | rfl <;> rw [hv] <;> rfl)).2.2
        (by rcases hx with rfl | rfl <;> rw [hv] <;> simp)
      exact opn (by omega)
    rcases hk with ⟨-, -, -, hd⟩ | (⟨-, he⟩ | ⟨-, he⟩) | ⟨-, hfi⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p t hd).1 with h1 | ⟨d, h1, hd'⟩
      · have ha : t.allowDirectives = _ := L4YAML.Proofs.DirectiveReplay.allowReplay_of_prefix (q.step hs)
        rw [(L4YAML.Proofs.DirectiveRuns.scanDirective_fields p t hd).2.2,
          L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd] at ha
        rw [allow_ind _ ha.symm] at h; cases h
      · exact (last h1 (by cases d <;> simp_all [L4YAML.Proofs.DirectiveRuns.isDirTok, YamlToken.isNodeProperty])).elim
    · exact (last (by rw [he]; exact (L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).1) rfl).elim
    · exact (last (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p t he).1 rfl).elim
    · exfalso
      rcases OwedStepSplit.flow_elim hfi with h1 | h1 | h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .seqStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _) rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .mapStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _) rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .flowEntry) (c := c) h1 rfl; exact last hl rfl
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .blockEntry) h1 rfl; exact ind hl (.inl rfl)
      · obtain ⟨l, hl⟩ := arm_last (a := .key) h1 rfl; exact ind hl (.inr rfl)
      · exact opn (value_open h1.2 (by
          simp [ScannerState.inFlow, (L4YAML.Proofs.ScannerCorrectness.scanValue_preserves_flowLevel _ _ h1.2).symm.trans hf]))
    · obtain ⟨v, hv, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
      have hl : vals t = vals p ++ [v] := by
        rw [vals, hn, toks, Array.toList_push, List.map_append, List.map_singleton,
          L4YAML.Proofs.PropsAdjacent.adOf_tokens]; rfl
      rcases hv with hv | hv
      · exact (last hl (by cases v <;> simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty])).elim
      · rw [hl, indProp_snoc, hv] at h
        obtain ⟨h', hsz⟩ := pre_ind _ _ _ hpre (by simpa using h)
        have e1 := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre
        have e2 : t.flowLevel = p.flowLevel :=
          (L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc).trans (by split <;> rfl)
        have hi : t.indents = p.indents :=
          (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc).trans (by split <;> rfl)
        rw [hi, hsz]; exact ih (by omega) h'

/-- `IndentBar false`: behind a property the scalar's floor is the node's indentation. -/
lemma indentBar_false : IndentBar false := by
  intro i s p c path hf hp hpre hk ho hcut
  have hb := bundle_of_prefix path
  have hbp := L4YAML.Proofs.IndentStackBase.preprocess_base hpre hb.base
  have hL : levelsOf p = levelsOf s :=
    ((L4YAML.Proofs.StepFacts.levelsPre_step hb hpre).trans (by rw [ite_eq_left hf])).trans hcut
  unfold minContentIndentOf nodeN
  by_cases hi : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key
  · have hsz := ind_open _ _ path hf (indProp_of_park hp hi)
    simp only [hi, ↓reduceIte, topWidth_eq path]
    cases hl : levelsOf s with
    | nil => have := congrArg List.length (levelsOf_eq_nil_iff.mp hl); simp at this; omega
    | cons l ks =>
      have h1 := levelsOf_head_width hb.base hb.mono hl
      have h2 := levelsOf_head_width hbp (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hb.mono) (hL.trans hl)
      omega
  · have hd : parkOf s ≠ .directive := fun h => by simp [directive_bare h] at hp
    simp only [hi, ↓reduceIte, nil_cur hbp (hL.trans (levels_docProp path (docProp_of_park hp
      (by cases hpk : parkOf s <;> simp_all))))]; rfl

/-- `ScalarRead`, with no hypothesis left. -/
lemma scalarRead : ScalarRead := scalarRead_indent indentBar_false

/-- **The leaf's premise assembles with no hypothesis**: `propBar`, `propCut` and `indentBar_false` give `ScalarRead`,
and `leaf_blockScalar` the leaf.  Not a payment: `OwedStepSplit.payment` is upstream of this module and is not moved. -/
lemma here_blockScalar : Leaf .here .blockScalar := leaf_blockScalar (scalarRead_props propBar propCut indentBar_false)

/-- info: 'L4YAML.Tests.Guards.ScalarReadSkeleton.indProp_snoc' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms indProp_snoc
/-- info: 'L4YAML.Tests.Guards.ScalarReadSkeleton.allow_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allow_ind
/-- info: 'L4YAML.Tests.Guards.ScalarReadSkeleton.indProp_of_park' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms indProp_of_park
/-- info: 'L4YAML.Tests.Guards.ScalarReadSkeleton.pre_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pre_ind

#print axioms ind_open
#print axioms indentBar_false
#print axioms scalarRead
#print axioms here_blockScalar

-- No `sorryAx`: the standard three and `native_decide` call sites inherited from the library, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``indProp_snoc, ``allow_ind, ``indProp_of_park, ``pre_ind, ``ind_open, ``indentBar_false, ``scalarRead,
      ``here_blockScalar] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
        (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
      throwError "{n}: axioms {ax}"

end L4YAML.Tests.Guards.ScalarReadSkeleton
