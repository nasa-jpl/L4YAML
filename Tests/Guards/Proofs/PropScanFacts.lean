/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.PropWalkPrice
import Tests.Guards.Proofs.DoubleQuotedBare
import Tests.Guards.Proofs.LeadingChar

/-!
# Item 963 — `PropFacts` and `PropExtent` of the `anchor` and `tag` arms

The scanner's facts of a property's step (`PropWalkPrice.PropBehind`) and the extent of its property, for both arms.
Capstone: 7.7 `parse_iff_grammar`, through `scans`, `OwedStepFree`, `Leaf .here a` and item 954's `hereLeaf_prop_of`.
Neither spends membership.  Rows: `Tests/AdversarialInstantiation/PropFactsRows.lean`.
-/

namespace L4YAML.Tests.Guards.PropScanFacts
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix adOf corr_of_prefix step_kind scanSeed)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.PropWalkPrice
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.StreamAccum (NextIsSep)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.DirectiveRuns (vals toks)

/-! ## The last token of a scan -/

/-- The last token is no placeholder and no directive, and behind a property no simple key is allowed. -/
def Real (s : ScannerState) : Prop := ∃ t ∈ (vals s).getLast?, t ≠ .placeholder ∧ isDirective t = false ∧
  (t.isNodeProperty = true → s.simpleKeyAllowed = false)

lemma Real.of_vals {s : ScannerState} {L : List YamlToken} {t : YamlToken} (h : vals s = L ++ [t])
    (ht : t ≠ .placeholder ∧ isDirective t = false ∧ (t.isNodeProperty = true → s.simpleKeyAllowed = false)) : Real s := ⟨t, by simp [h], ht⟩

lemma Real.of_push {s : ScannerState} {a : Array PT} {q : PT} (h : s.tokens = a.push q)
    (hq : q.val ≠ .placeholder ∧ isDirective q.val = false ∧
      (q.val.isNodeProperty = true → s.simpleKeyAllowed = false)) : Real s := ⟨q.val, by simp [vals, toks, h], hq⟩

/-- A step leaves a directive pending or a token that is neither a placeholder nor a directive. -/
lemma real_step {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) : s'.directivesPresent = true ∨ Real s' := by
  obtain ⟨p, c, hpre, hk⟩ := step_kind h
  rcases hk with ⟨-, -, -, hd⟩ | (⟨hat, rfl⟩ | ⟨hat, he⟩) | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, hnd, hc⟩
  · exact .inl (L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd)
  · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).1 ⟨nofun, rfl, nofun⟩)
  · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p s' he).1 ⟨nofun, rfl, nofun⟩)
  · rcases L4YAML.Proofs.StepFacts.flow_elim hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
    · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanFlowSequenceStart_vals _) ⟨nofun, rfl, nofun⟩)
    · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _) ⟨nofun, rfl, nofun⟩)
    · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanFlowMappingStart_vals _) ⟨nofun, rfl, nofun⟩)
    · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _) ⟨nofun, rfl, nofun⟩)
    · exact .inr (.of_vals (L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ hx) ⟨nofun, rfl, nofun⟩)
  · replace hb : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s') := hb
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
    · exact .inr (.of_push (L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hx) ⟨nofun, rfl, nofun⟩)
    · exact .inr (.of_push (L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hx) ⟨nofun, rfl, nofun⟩)
    · exact .inr (.of_vals (L4YAML.Proofs.DirectiveRuns.scanValue_vals _ _ hx) ⟨nofun, rfl, nofun⟩)
  · replace hc : scanNextToken_dispatchContent (adOf p) c = .ok s' := hc
    by_cases ha : c = '&'
    · subst ha; obtain ⟨n, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hc
      exact .inr (.of_push hn ⟨nofun, rfl, fun _ => (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey hc).2⟩)
    by_cases hb : c = '!'
    · subst hb; obtain ⟨a, b, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hc
      exact .inr (.of_push hn ⟨nofun, rfl, fun _ => (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey hc).2⟩)
    obtain ⟨t, ht, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hc ha hb
    exact .inr (.of_push hn (by cases t <;> simp_all [YamlToken.isNodeBody, isDirective, YamlToken.isNodeProperty]))

/-- Along a scan with no directive pending. -/
lemma real_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) (hd : s.directivesPresent = false) :
    Real s := by
  cases path with
  | seed => exact ⟨.streamStart, by
      unfold scanSeed; split <;>
        simp [vals, toks, ScannerState.consumeBOM, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens,
          ScannerState.emit, ScannerState.mk'], nofun, rfl, nofun⟩
  | step _ h => exact (real_step h).resolve_left (by simp [hd])

/-! ## The run and the park behind a property with no block end in front of it -/

/-- Placeholders and then a property on top of the tokens: the run is one longer and the park is the one in front,
where the last token in front is real with no property in front. -/
lemma run_park {s s' : ScannerState} {S : List PT} {v : PT} (h : s'.tokens.toList = s.tokens.toList ++ S ++ [v])
    (hS : ∀ t ∈ S, t.val = .placeholder) (hv : v.val.isNodeProperty = true)
    (hr : (propsOf s).isEmpty = true → Real s) : parkOf s' = parkOf s ∧ propsOf s' = v :: propsOf s := by
  have hS' : ∀ t ∈ S.reverse, (t.val.isNodeProperty || t.val == .placeholder) = true := fun t ht => by
    simp [hS t (List.mem_reverse.1 ht)]
  have hf : S.reverse.filter (·.val.isNodeProperty) = [] := List.filter_eq_nil_iff.2 fun t ht => by
    simp [hS t (List.mem_reverse.1 ht), YamlToken.isNodeProperty]
  have hp : propsOf s' = v :: propsOf s := by
    simp only [propsOf, h, List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons,
      hv, Bool.true_or, ↓reduceIte, List.filter_cons]
    rw [List.takeWhile_append_of_pos hS', List.filter_append, hf, List.nil_append]
  refine ⟨?_, hp⟩
  have hd : ∀ R : List PT, (v :: (S.reverse ++ R)).dropWhile
      (fun t => t.val.isNodeProperty || (t.val == .placeholder && true)) =
        R.dropWhile (fun t => t.val.isNodeProperty || (t.val == .placeholder && true)) := fun R => by
    rw [List.dropWhile_cons_of_pos (by simp [hv]), List.dropWhile_append_of_pos (by simpa using hS')]
  cases hE : (propsOf s).isEmpty with
  | false =>
    unfold parkOf
    simp only [hp, hE, h, List.reverse_append, List.reverse_singleton, List.singleton_append, List.isEmpty_cons,
      Bool.not_false, hd, ↓reduceIte, Bool.false_and, Bool.and_false, Bool.false_eq_true]
  | true =>
    obtain ⟨t, ht, h1, h2, -⟩ := hr hE
    obtain ⟨L, u, hl, rfl⟩ : ∃ L u, s.tokens.toList = L ++ [u] ∧ u.val = t := by
      simp only [vals, toks, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact ⟨_, u, (List.getLast?_eq_some_iff.mp hu).choose_spec, rfl⟩
    have h3 : u.val.isNodeProperty = false := by
      cases hx : u.val.isNodeProperty with
      | false => rfl
      | true => simp [propsOf, hl, hx] at hE
    have h4 : (u.val == .placeholder) = false := by simpa using h1
    have hb : (v :: (S.reverse ++ u :: L.reverse)).dropWhile
        (fun t => t.val.isNodeProperty || (t.val == .placeholder && true)) = u :: L.reverse := by
      rw [hd, List.dropWhile_cons_of_neg (by simp [h3, h4])]
    unfold parkOf
    simp only [hp, hE, h, hl, List.reverse_append, List.reverse_singleton, List.isEmpty_cons,
      Bool.not_false, Bool.not_true, List.nil_append, List.cons_append, hb]
    simp [h3, h4, h2, h1]

/-! ## The tokens a property's step adds -/

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (frameOf frameOf_cases) in
/-- Popping the top indentation entry behind a block end closes a level. -/
lemma pop_short (s : ScannerState) (h : 1 < s.indents.size) :
    (levelsOf { s.emit .blockEnd with indents := (s.emit .blockEnd).indents.pop,
                                      pendingKeys := (s.emit .blockEnd).pendingKeys.pop }).length <
      (levelsOf s).length := by
  have hf : frameOf (s.emit .blockEnd).tokens = frameOf s.tokens := by
    funext e; unfold frameOf
    have := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.walk_push s.tokens ⟨s.currentPos, .blockEnd, s.currentPos⟩ e.column
    simp_all [ScannerState.emit]
  have hsz : 1 < s.indents.toList.length := by simpa using h
  unfold levelsOf
  simp only [L4YAML.Proofs.PreprocessIndentStable.emit_indents, Array.toList_pop, hf]
  generalize s.indents.toList = l at hsz
  match l, hsz with
  | a :: l', hsz =>
    have hne : l' ≠ [] := by rintro rfl; simp at hsz
    rw [List.dropLast_cons_of_ne_nil hne]
    have h1 : (a :: l').drop 1 = l'.dropLast ++ [l'.getLast hne] := by simp [List.dropLast_concat_getLast]
    rw [h1]
    rcases frameOf_cases s.tokens (l'.getLast hne) with h | h <;> simp [h] <;> omega

/-- An unwind that emits a token closes a level. -/
lemma unwind_short (col : Int) (fuel : Nat) : ∀ s : ScannerState,
    (levelsOf (unwindIndentsLoop s col fuel)).length ≤ (levelsOf s).length ∧
      ((unwindIndentsLoop s col fuel).tokens = s.tokens ∨
        (levelsOf (unwindIndentsLoop s col fuel)).length < (levelsOf s).length) := by
  induction fuel with
  | zero => exact fun s => ⟨by simp [unwindIndentsLoop], .inl (by simp [unwindIndentsLoop])⟩
  | succ n ih =>
    intro s
    unfold unwindIndentsLoop
    split
    · rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have h1 := pop_short s hg.2
      have h2 := (ih { s.emit .blockEnd with indents := (s.emit .blockEnd).indents.pop,
                                             pendingKeys := (s.emit .blockEnd).pendingKeys.pop }).1
      exact ⟨Nat.le_trans h2 (Nat.le_of_lt h1), .inr (Nat.lt_of_le_of_lt h2 h1)⟩
    · exact ⟨Nat.le_refl _, .inl rfl⟩

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf_congr levelsOf_dispatchContent) in
/-- The tokens a content step adds: block ends, placeholders, then its token, none in front of the cursor; and
no block end where the levels are kept. -/
lemma prop_added {c : Char} {v : PT} {s p s' : ScannerState} (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : scanNextToken_dispatchContent (adOf p) c = .ok s') (htok : s'.tokens = (adOf p).tokens.push v) :
    ∃ E S : List PT, s'.tokens.toList = s.tokens.toList ++ E ++ S ++ [v] ∧
      (∀ t ∈ E, t.val = .blockEnd ∧ t.pos.offset = p.offset) ∧
      (∀ t ∈ S, t.val = .placeholder ∧ t.pos.offset = p.offset) ∧ (levelsOf s' = levelsOf s → E = []) := by
  have hwalk : ∀ k, sameIndentSequenceOpen p.tokens k = sameIndentSequenceOpen s.tokens k := fun k =>
    L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hpre
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hkt := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s k hsk
  have hki := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s k hsk
  have huo : u.offset = (closeStaleExplicitKey (saveSimpleKey u)).offset := by
    simp [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_offset, saveSimpleKey]
    split <;> (try split) <;> rfl
  have hwu : ∀ j, sameIndentSequenceOpen u.tokens j = sameIndentSequenceOpen k.tokens j := by
    rcases hu with rfl | rfl
    · exact fun _ => rfl
    · exact (L4YAML.Proofs.StepFacts.levelsOf_unwindLoop_cut k.col _ k).2
  have hl : levelsOf s' = levelsOf u :=
    (levelsOf_dispatchContent hc).trans ((levelsOf_congr (by unfold adOf; split <;> rfl) fun _ => by
      unfold adOf; split <;> rfl).trans (levelsOf_congr (by
        rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,
          L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents]) fun j => by
        rw [hwalk j, hwu j, hkt]))
  have hk : levelsOf k = levelsOf s := levelsOf_congr hki fun j => by rw [hkt]
  obtain ⟨E, hE, hE', hE0⟩ : ∃ E : List PT, u.tokens.toList = s.tokens.toList ++ E ∧
      (∀ t ∈ E, t.val = .blockEnd ∧ t.pos.offset = u.offset) ∧ (levelsOf u = levelsOf s → E = []) := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [hkt], nofun, fun _ => rfl⟩
    · obtain ⟨E, h1, h2⟩ := unwind_added k.col k.indents.size k
      refine ⟨E, by rw [← hkt]; exact h1, fun t ht => by
        rw [show ({ unwindIndents k k.col with needIndentCheck := false } : ScannerState).offset = k.offset from
          L4YAML.Proofs.ScannerCorrectness.unwindIndents_offset_eq _ _]; exact h2 t ht, fun h => ?_⟩
      rcases (unwind_short k.col k.indents.size k).2 with h3 | h3
      · have : k.tokens.toList = k.tokens.toList ++ E := by rw [← h1]; exact congrArg _ h3.symm
        simpa using this
      · rw [← hk] at h
        have h4 : levelsOf ({ unwindIndents k k.col with needIndentCheck := false } : ScannerState) =
          levelsOf (unwindIndentsLoop k k.col k.indents.size) := rfl
        rw [h4] at h; rw [h] at h3; omega
  obtain ⟨S, hS, hS'⟩ : ∃ S : List PT, (saveSimpleKey u).tokens.toList = u.tokens.toList ++ S ∧
      ∀ t ∈ S, t.val = .placeholder ∧ t.pos.offset = u.offset := by
    unfold saveSimpleKey
    split
    · exact ⟨[], by simp, nofun⟩
    · split
      · exact ⟨[⟨u.currentPos, .placeholder, u.currentPos⟩, ⟨u.currentPos, .placeholder, u.currentPos⟩], by simp,
          fun t ht => by simp at ht; subst ht; exact ⟨rfl, rfl⟩⟩
      · exact ⟨[], by simp, nofun⟩
  have hat : (adOf (closeStaleExplicitKey (saveSimpleKey u))).tokens = (saveSimpleKey u).tokens := by
    unfold adOf; split <;> simp
  exact ⟨E, S, by rw [htok, Array.toList_push, hat, hS, hE], fun x hx => ⟨(hE' x hx).1, by
    rw [(hE' x hx).2, huo]⟩, fun x hx => ⟨(hS' x hx).1, by rw [(hS' x hx).2, huo]⟩,
    fun h => hE0 (hl.symm.trans h)⟩

/-! ## The key saved in front of a property -/

/-- Outside flow with no property in front, a simple key is allowed where the step lands on a character of a
node that is no `:` (`LeadingChar.content_allowed`, whose `CP` refuses `&` and `!`). -/
lemma prop_allowed {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hns : isNsChar c ∧ c ≠ '#') (hcol : c ≠ ':') : p.simpleKeyAllowed = true := by
  rcases armed_of_prefix path hf with h | h | ⟨t, ht, h⟩
  · exact L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono h hpre
  · rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p _ hpre, hdp] at h
    cases h
  obtain ⟨L, v, hl, rfl⟩ : ∃ L v, s.tokens.toList = L ++ [v] ∧ v.val = t := by
    simp only [vals, toks, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.mp hv
    exact ⟨L, v, hL, rfl⟩
  rcases h with h | ⟨hcol, hfin⟩
  · simp [propsOf, hl, h] at hp
  obtain ⟨-, hpk⟩ := park_finished hl hfin
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hs : surf i s = sp := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr
  have hnf : p.inFlow = false := by
    simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  obtain ⟨sp_mid, sp_ws, sp_prep, hd, hws, -, hcp, hor, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  have hpeek := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre
  have hscol : sp.col = s.col := by rw [← hs]; rfl
  rcases hd with ⟨-, -, -, hre⟩ | ⟨rfl, -⟩
  · exact (hre (by omega) hnf).2.2.1
  obtain rfl : sp_prep = sp_ws := hor.resolve_right (by rw [hpeek]; simp)
  obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars p sp_prep _ hcp hpeek
  have hsp : skipSep (surf i s) = sp_prep := by
    rw [← hland]
    exact L4YAML.Tests.Guards.OwedHere.surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans hi) hcp
  have hstar : ∀ {x : SurfPos} {ch : Char}, x.chars.head? = some ch → ch ≠ ' ' → ch ≠ '\t' → ch ≠ c →
      GStar SSWhite x sp_prep → False := by
    intro x ch hx h1 h2 h3 hg
    cases hg with
    | nil => rw [hr] at hx; cases hx; exact h3 rfl
    | cons _ _ _ hw => cases hw <;> cases hx <;> simp at h1 h2
  obtain ⟨fin, ev, hC, -⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp, hpk] at hH
  cases hH with
  | right _ _ _ h =>
    generalize surf i s = a at h hsp
    obtain ⟨-, h⟩ := h
    cases h; rename_i hl _
    obtain ⟨⟨m', ho, hc⟩, -⟩ := hl
    cases hc; rename_i r' col' hv
    have : skipSep a = ⟨':' :: r', col'⟩ := by
      cases ho with
      | none => exact skipSep_stop (s := ⟨':' :: r', col'⟩) (by simp [SepStop])
      | some _ hs => rw [sepInLine_skip hs]; exact skipSep_stop (s := ⟨':' :: r', col'⟩) (by simp [SepStop])
    rw [hsp] at this; rw [this] at hr; cases hr; exact (hcol rfl).elim
  | left _ _ _ h =>
    rw [hs] at h
    obtain ⟨-, h, h3⟩ := h
    rcases h with rfl | h | ⟨-, m₁, ht, -⟩
    · rcases h3 with h3 | h3 | h3
      · exact (h3 rfl).elim
      · cases hws with
        | nil => rw [hr] at h3; cases h3
        | cons _ _ _ hw => cases hw <;> simp at h3
      · omega
    · exact (comments_whites_clash h (by omega) hws ⟨c, r, sp_prep.col, by rw [← hr], hns⟩).elim
    · cases ht
      exact (hstar (ch := '#') rfl (by decide) (by decide) (Ne.symm hns.2) hws).elim

/-! ## `PropFacts` -/

/-- Preprocessing lands on the cursor's content, where the step's character stands. -/
lemma land_at {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hsep : ∀ r col, SepStop ⟨c :: r, col⟩) :
    ∃ q, ScannerSurfCorr p q ∧ at_ i s = q ∧ q.chars.head? = some c := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, hsk⟩ := land_skip hcorr hpre
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hq] at hpk
  refine ⟨q, hq, ?_, hpk⟩
  obtain ⟨cs, col⟩ := q
  cases cs with
  | nil => cases hpk
  | cons x r =>
    obtain rfl : x = c := by simpa using hpk
    show skipSep (surf i s) = _
    rw [surf_of_corr (input_of_prefix path) hcorr, hsk, skipSep_stop (hsep _ _)]

/-- The facts behind a step that pushes one property at the cursor behind preprocessing. -/
lemma behind {c : Char} {v : PT} {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hC : Cursor i s)
    (hs : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : scanNextToken_dispatchContent (adOf p) c = .ok s') (htok : s'.tokens = (adOf p).tokens.push v)
    (hv : v.val.isNodeProperty = true) (hvp : v.pos = (adOf p).currentPos) (hns : isNsChar c ∧ c ≠ '#')
    (hsep : ∀ r col, SepStop ⟨c :: r, col⟩) (hcc : c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '%') (hkey : s'.simpleKey = (adOf p).simpleKey) (hline : s'.line = (adOf p).line) :
    PropBehind i s s' := by
  obtain ⟨E, S, hl, hE, hS, hE0⟩ := prop_added hpre hc htok
  have hfa : (adOf p).flowLevel = p.flowLevel ∧ (adOf p).flowStack = p.flowStack ∧ (adOf p).offset = p.offset ∧
      (adOf p).simpleKey = p.simpleKey ∧ (adOf p).line = p.line := by unfold adOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpf := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre
  have hfl : s'.flowLevel = s.flowLevel := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc, hfa.1, hpf]
  have hpi : p.input = i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)
  obtain ⟨q, hq, hat, hpk⟩ := land_at path hpre hsep
  have hch : charAt i p.offset ≠ some '?' := by
    have h3 : charAt i p.offset = (surf i p).chars.head? := rfl
    rw [h3, surf_of_corr hpi hq, hpk]; simp [hcc.2.1]
  have hM : Marks i (E ++ S ++ [v]) := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · rw [(hE t ht).1, (hE t ht).2]; exact ⟨nofun, nofun, nofun, hch⟩
    · rw [(hS t ht).1, (hS t ht).2]; exact ⟨nofun, nofun, nofun, hch⟩
    · refine ⟨?_, ?_, ?_, by rw [hvp]; exact (show (adOf p).currentPos.offset = p.offset from hfa.2.2.1) ▸ hch⟩ <;> intro h <;>
        rw [h] at hv <;> cases hv
  have hex := explicit_append (i := i) (s := s) (s' := s') (by rw [hl]; simp) hM
  have hlev := L4YAML.Proofs.StepFacts.levels_content_of_prefix path hpre hc
  have hdp : p.directivesPresent = false := by
    refine content_no_directive hs hpre hcc.2.2 fun t ht => ?_
    obtain rfl : v.val = t := by simpa [vals, toks, htok] using ht
    constructor <;> intro h <;> rw [h] at hv <;> cases hv
  have hd : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p _ hpre, hdp]
  refine ⟨hfl, ?_, by simp [propsOf, hl, hv], fun h => ?_, (hex _).1, fun w => (hex w).2, fun hf => ?_, fun hf => ?_,
    fun hf hb u e r col hk hu => ?_, fun hf hb hln hok => ?_⟩
  · rw [L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack _ _ _ hc, hfa.2.1,
      L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hpre]
  · obtain rfl := hE0 h
    obtain ⟨h1, h2⟩ := run_park (S := S) (by simpa using hl) (fun t ht => (hS t ht).1) hv fun _ => real_of_prefix path hd
    exact ⟨h1, v, h2⟩
  · rw [hat, hlev, ite_eq_left hf, hq.col_eq]
  · have hlv : levelsOf s' = levelsOf s := by rw [hlev, ite_eq_right hf]
    obtain rfl := hE0 hlv
    have hr' : realToks s' = v :: realToks s := by
      have : S.reverse.filter isReal = [] := by
        rw [List.filter_eq_nil_iff]; intro t ht; rw [isReal, (hS t (by simpa using ht)).1]; decide
      have hvr : isReal v = true := by
        cases hx : v.val <;> simp [hx, YamlToken.isNodeProperty] at hv <;> simp [isReal, hx]
      simp [realToks, hl, List.filter_append, this, hvr]
    refine ⟨hlv, open_append (l := S ++ [v]) (by simpa using hl) fun t ht => ?_, flowStart_append hr' ?_ fun h0 => ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · simp [plainTok, (hS t ht).1]
      · obtain rfl := List.mem_singleton.1 ht
        cases hx : t.val <;> simp [hx, YamlToken.isNodeProperty] at hv <;> simp [plainTok, hx]
    · cases hx : v.val <;> simp [hx, YamlToken.isNodeProperty] at hv <;>
        simp [noBracket, L4YAML.Proofs.FlowReplay.isBracket, hx]
    · have h1 := outer_of_stack s.tokens.toList (by simpa [realToks, List.filter_reverse] using h0)
      have h2 := (owed_flow path).1
      rw [L4YAML.Proofs.FlowReplay.flowReplay, ← Array.foldl_toList, h1] at h2
      have h3 := (owed_flow path).2
      have : s.flowStack.size = 0 := by simpa using congrArg List.length h2
      omega
  · have hnf : p.inFlow = false := by simp [ScannerState.inFlow, hpf, hf]
    have ha : p.simpleKeyAllowed = true := by
      rcases hb with hb | hb
      · exact prop_allowed path hf hb hC hpre hdp ((surf_of_corr hpi hq).trans hat.symm) hns hcc.1
      · obtain ⟨u₀, k, hsk, hsave, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
        refine L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_of_walk hsk
          (L4YAML.Proofs.StaleCursorFloor.skipToContent_allowed_of_line_ne hsk
            (by simpa [ScannerState.inFlow] using hf) fun h => hb ?_) hpre
        rw [hline, hfa.2.2.2.2, hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
          L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line, ← h]
        rcases hu with rfl | rfl
        · rfl
        · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
    obtain ⟨u₀, w, -, hsave, -⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
    have hfu : u₀.inFlow = false := by
      rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow u₀,
        ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← hsave]; exact hnf
    have hau : u₀.simpleKeyAllowed = true := by
      cases h_s : u₀.simpleKeyAllowed with
      | true => rfl
      | false =>
        rw [hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
          L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at ha
        exact absurd ha (by simp)
    have hsv : p.simpleKey.possible = true ∧ p.simpleKey.pos = p.currentPos := by
      rw [hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_currentPos]
      unfold saveSimpleKey
      rw [ite_eq_right (by simp [hfu]), ite_eq_left hau]
      exact ⟨rfl, rfl⟩
    rw [keyOk, hkey, hfa.2.2.2.1, hsv.1, hsv.2, hline, hfa.2.2.2.2, hat, hq.col_eq]
    exact ⟨by simp [ScannerState.currentPos], rfl⟩
  · have hsa : s.simpleKeyAllowed = false := by
      obtain ⟨t, ht, h1, -, h3⟩ := real_of_prefix path hd
      refine h3 ?_
      obtain ⟨L, x, hL, rfl⟩ : ∃ L x, s.tokens.toList = L ++ [x] ∧ x.val = t := by
        simp only [vals, toks, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ht
        obtain ⟨x, hx, rfl⟩ := ht
        exact ⟨_, x, (List.getLast?_eq_some_iff.mp hx).choose_spec, rfl⟩
      cases hx : x.val.isNodeProperty with
      | true => rfl
      | false => simp [propsOf, hL, hx, h1] at hb
    have hk := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_of_line_eq hpre
      (by rw [← hfa.2.2.2.2, ← hline, hln])).2 hsa
    rw [keyOk, hkey, hfa.2.2.2.1, hk, hln]; exact ⟨hok, rfl⟩

/-- `PropFacts` at an anchor. -/
lemma propFacts_anchor : PropFacts .anchor := by
  rintro i s s' p c path hC hs hpre ⟨rfl, hc⟩
  obtain ⟨name, htok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hc
  have hpk := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_peek p).trans
    (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre)
  exact behind path hC hs hpre hc htok rfl rfl (by decide) (fun _ _ => by simp [SepStop]) (by decide)
    (L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey hc).1
    (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpk hc).1

/-- `PropFacts` at a tag. -/
lemma propFacts_tag : PropFacts .tag := by
  rintro i s s' p c path hC hs hpre ⟨rfl, hc⟩
  obtain ⟨hd, sf, htok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hc
  have hpk := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_peek p).trans
    (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre)
  exact behind path hC hs hpre hc htok rfl rfl (by decide) (fun _ _ => by simp [SepStop]) (by decide)
    (L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey hc).1
    (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpk hc).1

/-! ## `PropExtent` -/

/-- `PropExtent` at an anchor: the grammar's anchor ends where the scanner's does. -/
lemma propExtent_anchor : PropExtent .anchor := by
  rintro i s s' p c path hC hs hpre ⟨rfl, hc⟩ x hx -
  obtain ⟨q, hq, hat, -⟩ := land_at path hpre fun _ _ => by simp [SepStop]
  have hca : ScannerSurfCorr (adOf p) q := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq
  obtain ⟨sp', hg, -, hc'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchorProp_prod _ _ hca
    ((L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_peek p).trans
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre)) hc
  have hi : s'.input = i := by
    rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanNextToken_input (corr_of_prefix path).choose_spec hs]
    exact input_of_prefix path
  rw [surf_of_corr hi hc']; rw [hat] at hx
  rcases hx with hx | hx
  · exact anchor_det hx hg
  · obtain ⟨_, _, rfl⟩ := anchor_head hg
    obtain ⟨_, _, h⟩ := tag_head hx
    cases h

/-- `PropExtent` at a tag: the grammar's tag that stops off `!` and `<` ends where the scanner's does. -/
lemma propExtent_tag : PropExtent .tag := by
  rintro i s s' p c path hC hs hpre ⟨rfl, hc⟩ x hx hstop
  obtain ⟨q, hq, hat, -⟩ := land_at path hpre fun _ _ => by simp [SepStop]
  have hca : ScannerSurfCorr (adOf p) q := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq
  obtain ⟨sp', hg, -, hc'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tagProp_prod _ _ hca
    ((L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_peek p).trans
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre)) hc
  have hi : s'.input = i := by
    rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanNextToken_input (corr_of_prefix path).choose_spec hs]
    exact input_of_prefix path
  rw [surf_of_corr hi hc']; rw [hat] at hx
  rcases hx with hx | hx
  · obtain ⟨_, _, rfl⟩ := tag_head hg
    obtain ⟨_, _, h⟩ := anchor_head hx
    cases h
  · refine tag_det hx hg hstop ?_
    have hn := L4YAML.Proofs.StreamAccum.dispatchContent_tag_next hc
    rw [NextIsSep, L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hc'] at hn
    obtain ⟨cs, col⟩ := sp'
    cases cs with
    | nil => trivial
    | cons y r =>
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp [isBlankBool] at hn <;> revert hn <;> decide

end L4YAML.Tests.Guards.PropScanFacts

