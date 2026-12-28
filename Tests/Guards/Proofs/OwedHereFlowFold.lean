/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedHereFlow
public import Tests.Guards.Proofs.ContFold

/-!
# The cursor behind a `,`, on the fold (experiment, branch `feature/state-as-token-fold`)

`cursor_flowEntry` again, the same statement, with the levels, the flow start and the open `?` read off
`ContFold.cont` instead of the append lemmas `levels_append`, `flowStart_append`, `explicit_append`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHereFold
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge (ScannerSurfCorr)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.ContFold

/-- Inside flow an opener stands. -/
lemma opener_of_flow {s : ScannerState} (hF : L4YAML.Proofs.FlowReplay.FlowReplay s) (hf : 0 < s.flowLevel) :
    flowStart.outer (realToks s).reverse 0 [] ≠ [] := fun h0 => by
  have h1 := outer_of_stack s.tokens.toList (by simpa [realToks, List.filter_reverse] using h0)
  have h2 := hF.1
  rw [L4YAML.Proofs.FlowReplay.flowReplay, ← Array.foldl_toList, h1] at h2
  have h3 := hF.2
  have : s.flowStack.size = 0 := by simpa using congrArg List.length h2
  omega

/-- **The cursor behind a `,`**, off the cursor in front of it. -/
lemma cursor_flowEntry' {i : String} {s p s' : ScannerState} {c : Char} (path : ScanPrefix i s) (hO : Owed i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : scanFlowEntry (adOf p) = .ok s') : Cursor i s' := by
  have hlv := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre
  obtain ⟨rfl, hin⟩ := flowEntry_at h hpre ha
  have hf : 0 < s.flowLevel := by rw [← hlv]; simpa [ScannerState.inFlow] using hin
  have hs := scanFlowEntry_shape ha
  have had : (adOf p).tokens = p.tokens ∧ (adOf p).offset = p.offset ∧ (adOf p).flowLevel = p.flowLevel ∧
      (adOf p).indents = p.indents ∧ (adOf p).flowStack = p.flowStack ∧ (adOf p).currentPos = p.currentPos := by
    unfold adOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- the surface: the `,` where the separations end
  obtain ⟨sp, hc⟩ := StreamBridge.corr_of_prefix path
  obtain ⟨sq, hcq, hsk⟩ := land_skip hc hpre
  have hpi : p.input = i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcq] at hpk
  obtain ⟨cs, col⟩ := sq
  obtain ⟨r, rfl⟩ : ∃ r, cs = ',' :: r := by
    cases cs with
    | nil => cases hpk
    | cons x r => exact ⟨r, by simpa using hpk⟩
  rw [skipSep_stop (s := ⟨',' :: r, col⟩) (by simp [SepStop])] at hsk
  have hch : charAt i p.offset ≠ some '?' := by
    have h3 : charAt i p.offset = (surf i p).chars.head? := rfl
    rw [h3, surf_of_corr hpi hcq]; simp
  have hcr : ScannerSurfCorr s' ⟨r, col + 1⟩ := by
    have hlt : p.offset < p.inputEnd := by
      rcases Nat.lt_or_ge p.offset p.inputEnd with h | h
      · exact h
      · have := L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcq
        simp [ScannerState.peek?, Nat.not_lt.2 h] at this
    have hcq' : ScannerSurfCorr ((adOf p).emit .flowEntry) ⟨',' :: r, ((adOf p).emit .flowEntry).col⟩ := by
      have : ScannerSurfCorr ((adOf p).emit .flowEntry) ⟨',' :: r, col⟩ :=
        L4YAML.Proofs.StructureCoupling.corr_of_emit _ (by unfold adOf; split <;> exact ⟨hcq.1, hcq.2, hcq.3, hcq.4, hcq.5, hcq.6⟩)
      exact this.col_eq ▸ this
    have := L4YAML.Proofs.CouplingBridge.advance_non_newline_corr _ _ _ hcq'
      (by unfold adOf; split <;> exact hlt) (by decide) (by decide)
    have hcol : ((adOf p).emit .flowEntry).col = col := by
      rw [show ((adOf p).emit .flowEntry).col = p.col by unfold adOf; split <;> rfl]; exact hcq.col_eq.symm
    rw [hcol] at this; rw [hs]; exact ⟨this.1, this.2, this.3, this.4, this.5, this.6⟩
  -- the tokens: placeholders and the `,`
  obtain ⟨l, hl, hl'⟩ := toks_preprocess_flow hf hpre
  have ht : s'.tokens.toList = s.tokens.toList ++ (l ++ [⟨p.currentPos, .flowEntry, p.currentPos⟩]) := by
    rw [hs]; simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit, had, hl]
  have hP : ∀ t ∈ l ++ [(⟨p.currentPos, .flowEntry, p.currentPos⟩ : PT)], Plain i t := by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨h1, h2⟩ := hl' t ht
      exact ⟨.inl h1, h2 ▸ hch⟩
    · obtain rfl := List.mem_singleton.1 ht
      exact ⟨.inr rfl, hch⟩
  have hr : realToks s' = ⟨p.currentPos, .flowEntry, p.currentPos⟩ :: realToks s := by
    have : l.reverse.filter isReal = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht; rw [isReal, (hl' t (by simpa using ht)).1]; decide
    simp only [realToks, ht, List.reverse_append, List.filter_append, this, List.reverse_singleton]
    rfl
  have hst : s'.flowStack = s.flowStack :=
    (L4YAML.Proofs.ScannerFlowStack.scanFlowEntry_preserves_flowStack _ _ ha).trans
      (had.2.2.2.2.1.trans (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hpre))
  have hfl : s'.flowLevel ≠ 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ ha, had.2.2.1, hlv]; omega
  -- the fold: one run of plain tokens
  obtain ⟨hlv', hfs', hex⟩ := plain_run i s.tokens.toList _ hP
  have hls : levelsOf s' = levelsOf s := by
    rw [levels_eq i (L4YAML.Proofs.IndentReplay.indentReplay_of_prefix (.step path h)).2, levels_eq i hO.indents.2, ht, hlv']
  have htw : topWidth s' = topWidth s := by simp only [topWidth, hls]
  have hfs : flowStart s' = flowStart s := by
    rw [flowStart_eq i s' (opener_of_flow (L4YAML.Proofs.FlowReplay.flowReplay_of_prefix (.step path h)) (by omega)),
      flowStart_eq i s (opener_of_flow hO.flow hf), ht, hfs']
  -- the relation
  obtain ⟨fin, ev, hC, hfin⟩ := hO.here
  rw [surf_of_corr (input_of_prefix path) hc] at hC
  cases hC; rename_i m e₁ e₂ hH hT
  have hlast : (realToks s').head?.map (·.val) = some .flowEntry := by rw [hr]; rfl
  have hH' : ∃ e, OwedStatement.Head i s' ⟨r, col + 1⟩ m e := by
    simp only [OwedStatement.Head, Nat.pos_iff_ne_zero.1 hf, hfl, ↓reduceIte, FlowHead, hls, htw, hst, hfs] at hH ⊢
    cases hH with
    | left _ _ _ hH =>
      cases hH; rename_i hI hE
      exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (flowInner_comma hsk hlast hI).choose_spec hE)⟩
    | right _ _ _ hH =>
      cases hH; rename_i hI hE
      exact ⟨_, .right _ _ _ (.mk _ _ _ _ _ (flowInner_comma hsk hlast hI).choose_spec hE)⟩
  obtain ⟨e, hH'⟩ := hH'
  refine ⟨fin, e ++ e₂, ?_, hfin⟩
  rw [surf_of_corr (input_of_prefix (.step path h)) hcr, hls,
    tails_congr (s := s) (s' := s') fun w => by rw [(explicit_eq i s' w).2, (explicit_eq i s w).2, ht, (hex w).2]]
  exact .mk _ _ _ _ _ hH' hT

end L4YAML.Tests.Guards.OwedHereFold
