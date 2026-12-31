/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Scanner.DirectiveReplay
public import L4YAML.Proofs.Scanner.StepFacts

@[expose] public section Blanket

/-! # The two transports into the right-of-level producers (capstone 7.7, leg `scans`)

Right of the level the preprocess keeps the stack, so it leaves the token array or pushes one save's
two placeholders; behind a property the directives flag is down.  Hence a full run before the preprocess
is `PropExcess` behind it (`propExcess_of_propFull`) and a last property is `AliasOnProp`
(`aliasOnProp_of_propLast`).  Both are false at or left of the level, where the unwind's closes stand
behind the run.  Adversarial rows: `P937` in `Tests/AdversarialInstantiation/ContentTransportsRows.lean`. -/

set_option autoImplicit false

namespace L4YAML.Proofs.Serialization.TraceOf.ContentTransports

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- Behind a property the directives flag is down. -/
lemma allow_false_of_propLast {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (h : PropLast sc) : sc.allowDirectives = false := by
  obtain ⟨t, hb, ht⟩ := h
  obtain ⟨ts, p, hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
  rw [hts, Array.back?_push] at hb
  obtain rfl := Option.some.inj hb
  have hr : sc.allowDirectives = allowRun false (toks ts ++ [p.val]) := by
    rw [allowReplay_of_prefix path, vals, hts]; simp [toks]
  rw [hr, allowRun_snoc]
  cases hv : p.val <;> simp_all [allowStep, YamlToken.isNodeProperty]

/-- Right of the level, at a property's character, the preprocess popped no level. -/
lemma indents_eq_of_right {sc p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess sc = .ok (some (p, c))) (hr : p.currentIndent < (p.col : Int))
    (hc : c = '&' ∨ c = '!' ∨ c = '*') : p.indents = sc.indents := by
  rcases preprocess_indents_or_boundary hpre with h | h | h
  · exact h
  · omega
  · have hp := preprocess_some_peek hpre
    rcases L4YAML.Proofs.ScalarProduction.atDocumentBoundary_peek p h with h' | h' <;>
      rw [hp] at h' <;> rcases hc with rfl | rfl | rfl <;> simp at h'

/-- `prevRealIdx?` walks back over a run of placeholders to the real token in front of it. -/
lemma prevRealIdx?_behind {a : Array (Positioned YamlToken)} {pre : List (Positioned YamlToken)}
    {t : Positioned YamlToken} (ht : t.val ≠ .placeholder) :
    ∀ (r rest : List (Positioned YamlToken)), a.toList = pre ++ t :: (r.reverse ++ rest) →
      (∀ m ∈ r, m.val = .placeholder) →
      prevRealIdx? a (pre.length + 1 + r.length) = some pre.length ∧ a[pre.length]! = t := by
  intro r
  induction r with
  | nil =>
    intro rest ha _
    have hget : a[pre.length]! = t := by
      obtain ⟨l⟩ := a; simp only at ha; subst ha; simp
    refine ⟨?_, hget⟩
    show (if a[pre.length]!.val == .placeholder then prevRealIdx? a pre.length else some pre.length) = _
    rw [hget]; simp [ht]
  | cons m r ih =>
    intro rest ha hm
    obtain ⟨h1, h2⟩ := ih (m :: rest) (by rw [ha]; simp) (fun x hx => hm x (by simp [hx]))
    refine ⟨?_, h2⟩
    have hl : (pre ++ t :: r.reverse).length = pre.length + 1 + r.length := by simp; omega
    have hget : a[pre.length + 1 + r.length]! = m := by
      obtain ⟨l⟩ := a; simp only at ha; subst ha; simp
      rw [show pre ++ t :: (r.reverse ++ m :: rest) = (pre ++ t :: r.reverse) ++ m :: rest by simp, ← hl,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [List.length_cons, ← Nat.add_assoc]
    show (if a[pre.length + 1 + r.length]!.val == .placeholder then
      prevRealIdx? a (pre.length + 1 + r.length) else _) = _
    rw [hget, hm m (by simp)]; simpa using h1

/-- **A full run before the preprocess is `PropExcess` behind it, right of the level.** -/
lemma propExcess_of_propFull {input : String} {sc p : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (hpre : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hr : p.currentIndent < (p.col : Int)) (hc : c = '&' ∨ c = '!') (hf : PropFull sc) :
    PropExcess sc p c := by
  obtain ⟨ts, t₁, mid, t₂, hts, h1, h2, hm⟩ := hf
  have hne : ∀ t : Positioned YamlToken, t.val.isNodeProperty = true → t.val ≠ .placeholder :=
    fun t h h' => by rw [h'] at h; cases h
  have hl : PropLast sc := ⟨t₂, by
    rw [show sc.tokens = (ts ++ t₁ :: mid).toArray.push t₂ from Array.toList_inj.mp (by simp [hts]),
      Array.back?_push], h2⟩
  obtain ⟨tl, htl, hp⟩ : ∃ tl : List (Positioned YamlToken), (∀ m ∈ tl, m.val = .placeholder) ∧
      p.tokens.toList = ts ++ t₁ :: (mid ++ t₂ :: tl) := by
    rcases preprocess_tokens_of_indents_eq hpre (indents_eq_of_right hpre hr (hc.elim .inl fun h => .inr (.inl h))) with h | ⟨q, hq, h⟩
    · exact ⟨[], by simp, by rw [h, hts]⟩
    · exact ⟨[q, q], by simp [hq], by rw [h]; simp [hts]⟩
  obtain ⟨ha, ha'⟩ := prevRealIdx?_behind (a := p.tokens) (pre := ts ++ t₁ :: mid) (hne t₂ h2) tl.reverse []
    (by rw [hp]; simp) (by simpa using htl)
  obtain ⟨hb, hb'⟩ := prevRealIdx?_behind (a := p.tokens) (pre := ts) (hne t₁ h1) mid.reverse (t₂ :: tl)
    (by rw [hp]; simp) (by simpa using hm)
  have hk : (ts ++ t₁ :: mid).length = ts.length + 1 + mid.length := by simp; omega
  have hsz : p.tokens.size = ts.length + 1 + mid.length + 1 + tl.length := by
    rw [← Array.length_toList, hp]; simp; omega
  rw [List.length_reverse, hk] at ha
  rw [hk] at ha'
  rw [List.length_reverse] at hb
  exact ⟨allow_false_of_propLast path hl, hc, _, _, by rw [hsz]; exact ha, by rw [ha']; exact h2, hb,
    by rw [hb']; exact h1⟩

/-- **A last property before the preprocess is `AliasOnProp` behind it, right of the level.** -/
lemma aliasOnProp_of_propLast {input : String} {sc p : ScannerState}
    (path : ScanPrefix input sc) (hpre : scanNextToken_preprocess sc = .ok (some (p, '*')))
    (hr : p.currentIndent < (p.col : Int)) (hl : PropLast sc) : AliasOnProp sc p '*' := by
  refine ⟨allow_false_of_propLast path hl, rfl, ?_⟩
  obtain ⟨t, hb, ht⟩ := hl
  obtain ⟨ts, t', hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
  rw [hts, Array.back?_push] at hb
  obtain rfl := Option.some.inj hb
  have hne : (t'.val == YamlToken.placeholder) = false := by
    cases hv : t'.val <;> simp_all [YamlToken.isNodeProperty]
  refine ⟨t', ?_, ht⟩
  rcases preprocess_tokens_of_indents_eq hpre (indents_eq_of_right hpre hr (.inr (.inr rfl))) with h | ⟨q, hq, h⟩
  · rw [h, hts]; simp [lastRealTokenBefore?, hne]
  · rw [h, hts]; simp [lastRealTokenBefore?, Array.getElem_push, getElem!_pos, hq]
    rw [push_getElem!_below _ (by simp; omega), push_getElem!_below _ (by simp), push_getElem!_top]

/-- **A second property of the kind is `PropDup` behind the preprocess, right of the level.** -/
lemma propDup_of_last {input : String} {sc p : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (hpre : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hr : p.currentIndent < (p.col : Int))
    (h : (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)) : PropDup sc p c := by
  obtain ⟨t, hb, hp, hk⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val.isNodeProperty = true ∧
      ((c = '&' ∧ t.val.isAnchorProperty = true) ∨ (c = '!' ∧ t.val.isTagProperty = true)) := by
    rcases h with ⟨rfl, t, hb, ht⟩ | ⟨rfl, t, hb, ht⟩
    · exact ⟨t, hb, by cases hv : t.val <;> simp_all [YamlToken.isAnchorProperty, YamlToken.isNodeProperty],
        .inl ⟨rfl, ht⟩⟩
    · exact ⟨t, hb, by cases hv : t.val <;> simp_all [YamlToken.isTagProperty, YamlToken.isNodeProperty],
        .inr ⟨rfl, ht⟩⟩
  obtain ⟨ts, t', hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hb; cases hb)
  rw [hts, Array.back?_push] at hb
  obtain rfl := Option.some.inj hb
  have hc : c = '&' ∨ c = '!' ∨ c = '*' := by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  obtain ⟨tl, htl, hpt⟩ : ∃ tl : List (Positioned YamlToken), (∀ m ∈ tl, m.val = .placeholder) ∧
      p.tokens.toList = ts.toList ++ t' :: tl := by
    rcases preprocess_tokens_of_indents_eq hpre (indents_eq_of_right hpre hr hc) with h | ⟨q, hq, h⟩
    · exact ⟨[], by simp, by rw [h, hts]; simp⟩
    · exact ⟨[q, q], by simp [hq], by rw [h, hts]; simp⟩
  obtain ⟨ha, ha'⟩ := prevRealIdx?_behind (a := p.tokens) (pre := ts.toList)
    (fun h' => by rw [h'] at hp; cases hp) tl.reverse [] (by rw [hpt]; simp) (by simpa using htl)
  have hsz : p.tokens.size = ts.toList.length + 1 + tl.length := by
    rw [← Array.length_toList, hpt]; simp; omega
  rw [List.length_reverse] at ha
  exact ⟨allow_false_of_propLast path ⟨t', by rw [hts, Array.back?_push], hp⟩, _, by rw [hsz]; exact ha,
    by rw [ha']; exact hk⟩

/-- **The landing behind a dangling property is `PropOpen` with the directives flag down.** -/
lemma propOpen_down_of_stayProp {input : String} {sc s' p : ScannerState} {c : Char}
    (B : BaseStep input sc s') (hpre : scanNextToken_preprocess sc = .ok (some (p, c)))
    (h : StayProp sc) : PropOpen p ∧ sc.allowDirectives = false := by
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, _, _, _, h_ls⟩ := id B.2.2.2.2.1
  exact ⟨propOpen_of_stayProp B.1 B.2.1 hpre h_corr h_ls h, allow_false_of_propLast B.2.2.1 h.1⟩

/-- A content step's character is no `#`. -/
lemma contentStep_ne_hash {p s' : ScannerState} {c : Char} (h_c : ContentStep p s' c) : c ≠ '#' := by
  rintro rfl
  have h := h_c.2.2
  unfold scanNextToken_dispatchContent at h
  simp [CharPredicates.canStartPlainScalarBool, CharPredicates.isIndicatorBool] at h

/-- **No content step right of the level under-runs a floor**: the park is armed, so the landing is
left of the floor (`underRun_col`). -/
lemma not_underRun_of_right {input : String} {sc s' p : ScannerState} {c : Char} {m : Nat}
    {sp_scan sp_prep sp_mid : SurfPos} (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hpre : scanNextToken_preprocess sc = .ok (some (p, c))) (h_c : ContentStep p s' c)
    (hr : p.currentIndent < (p.col : Int))
    (hfl : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m) (h₁ : ScannerSurfCorr sc sp_scan)
    (h₂ : ScannerSurfCorr p sp_prep) (hssl : SSLComments sp_scan sp_mid) (hz : sp_mid.col = 0)
    (hu : L4YAML.Proofs.FlowIndexLift.WhiteRunUnderRun m sp_mid sp_prep) : False := by
  have h_arm : 0 < sc.col ∨ sc.currentIndent < 0 := by
    rcases armed_of_prefix path h0 with h | h | h
    · rw [hfl.1] at h; cases h
    · exact .inl h
    · exact .inr h
  have h_lt := underRun_col hfl h₁ h₂ hssl hz hu hpre (contentStep_ne_hash h_c) h_arm
  rcases preprocess_indents_or_underIndent hpre
      (fun ⟨h, hb⟩ => by rw [h_c.not_boundary h] at hb; cases hb) with h | h
  · have := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h
    unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h_lt
    omega
  · omega

/-- **With the directives flag up the landing is right of the level**: no level is open. -/
lemma right_of_directives {input : String} {sc s' p : ScannerState} {c : Char}
    (B : BaseStep input sc s') (hpre : scanNextToken_preprocess sc = .ok (some (p, c)))
    (h_dir : sc.allowDirectives = true) : p.currentIndent < (p.col : Int) := by
  obtain ⟨_, _, sp, _, _, _, _, _, _, _, h_e, h_base, _, _⟩ := id B.2.2.2.2.1
  have h_nil := levelsOf_eq_nil_iff.mp (h_e h_dir)
  have h_sz : sc.indents.size ≤ 1 := by
    have := congrArg List.length h_nil
    simp only [List.length_drop, Array.length_toList, List.length_nil] at this
    omega
  have := (L4YAML.Proofs.IndentStackBase.preprocess_base hpre h_base).currentIndent_of_size_le_one
    (by rw [preprocess_indents_of_size_le_one h_sz hpre]; exact h_sz)
  omega

/-- **A landing at or left of the level stands on a level's column**: behind the preprocess the
level is at or left of the landing (`preprocess_colfloor`). -/
lemma level_of_left {input : String} {sc p : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hpre : scanNextToken_preprocess sc = .ok (some (p, c)))
    (h_left : (p.col : Int) ≤ p.currentIndent) :
    (p.indents.any fun e => e.column == (p.col : Int)) = true := by
  have b := bundle_of_prefix path
  have h_le := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpre b.cf b.base).floor
    (L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
      (by unfold ScannerState.inFlow; rw [h0]; rfl) hpre)
  have h_eq : p.currentIndent = (p.col : Int) := by omega
  have h_pos : 0 < p.indents.size := by
    rcases Nat.eq_zero_or_pos p.indents.size with h | h
    · have : p.currentIndent = -1 := by
        unfold ScannerState.currentIndent; rw [Array.eq_empty_of_size_eq_zero h]; rfl
      omega
    · exact h
  rw [L4YAML.Proofs.IndentStackMono.currentIndent_eq_last h_pos] at h_eq
  exact Array.any_eq_true.mpr ⟨p.indents.size - 1, by omega, by simp [h_eq]⟩

/-- **A park that ends in a property has it on the cursor's line, the cursor right of the level**
(item 951): only a content step at `&` or `!` leaves a property last. -/
lemma propPark_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (h0 : sc.flowLevel = 0) {t : Positioned YamlToken} (hb : sc.tokens.back? = some t)
    (hp : t.val.isNodeProperty = true) : t.pos.line = sc.line ∧ sc.currentIndent < (sc.col : Int) := by
  have hl : PropLast sc := ⟨t, hb, hp⟩
  have ha := allow_false_of_propLast path hl
  cases path with
  | seed =>
    have h_dir : (scanSeed input).allowDirectives = true := by
      unfold scanSeed
      split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals rfl
      · rfl
    rw [h_dir] at ha; cases ha
  | @step p0 _ hp0 h_ok =>
    obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
    have hB := bundle_of_prefix hp0
    have hfl : q.flowLevel = p0.flowLevel :=
      L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
    have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hq
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
    · rw [(scanDirective_fields _ _ hd).2.2,
        L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd] at ha
      cases ha
    · rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
      · exact absurd hl (not_propLast_docStart q)
      · obtain ⟨ends, de, htk, -, hde⟩ :=
          L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
        have : sc.tokens = (q.tokens.toList ++ ends).toArray.push de := Array.toList_inj.mp (by simp [htk])
        rw [this, Array.back?_push] at hb
        obtain rfl := Option.some.inj hb
        rw [hde] at hp; cases hp
    · by_cases hpl : p0.flowLevel = 0
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hpl)
        omega
      · exact absurd hl (nodeLast_of_flowClose hf (by rw [adOf_flowLevel, hfl]; omega) h0).not_propLast
    · exact absurd hl (TPendingNode.not_propLast_dispatchBlock hi.2)
    · by_cases hpr : c = '&' ∨ c = '!'
      · have hpk' : (adOf q).peek? = some c := by rw [adOf_peek]; exact hpk
        have hfc := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
        have h_nf : q.inFlow = false := by
          unfold ScannerState.inFlow; rw [← adOf_flowLevel q, ← hfc, h0]; rfl
        obtain ⟨tk, -, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hc.2.2 hpr
        rw [hpush, Array.back?_push] at hb
        obtain rfl := Option.some.inj hb
        have h_line : sc.line = (adOf q).line := by
          rcases hpr with rfl | rfl
          · exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpk' hc.2.2).1
          · exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpk' hc.2.2).1
        have h_col := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hpr hpk' hc.2.2
        have h_ind := L4YAML.Proofs.PreprocessIndentStable.dispatchContent_props_indents hpr hc.2.2
        have h_fl := (L4YAML.Proofs.ColFloor.preprocess_colfloor hq hB.cf hB.base).floor
          (L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ hq h_nf)
        have h_ci : sc.currentIndent = q.currentIndent := by
          unfold ScannerState.currentIndent; rw [h_ind, show (adOf q).indents = q.indents by unfold adOf; split <;> rfl]
        have h_cq : (adOf q).col = q.col := by unfold adOf; split <;> rfl
        have h_lq : (adOf q).line = q.line := by unfold adOf; split <;> rfl
        refine ⟨?_, by omega⟩
        show (adOf q).currentPos.line = sc.line
        rw [h_line]; rfl
      · exact absurd hl (nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast

/-- A preprocess that stays on its line does not go left: with `preprocess_line_ge`, a landing left of
the cursor is on a strictly later line. -/
lemma preprocess_col_ge_of_line_eq {sc p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c))) (h_line : p.line = sc.line) :
    sc.col ≤ p.col := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hl_u : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  have hc_u : s_u.col = s_skip.col := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ColFloor.unwindIndents_col _ _
  have hl : s_skip.line = sc.line := by
    rw [← hl_u, ← h_line, h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have := L4YAML.Proofs.StaleCursorFloor.skipToContent_col_ge_of_line_eq h_skip hl
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,
    L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col, hc_u]
  exact this

/-- **With no `RealPrev` behind the preprocess, its last real token is the park's last property**
(item 951): the preprocess adds block ends, which are `RealPrev`, and placeholders. -/
lemma prevLast_of_preprocess {sc p : ScannerState} {c : Char} {t : Positioned YamlToken}
    (hpre : scanNextToken_preprocess sc = .ok (some (p, c))) (hb : sc.tokens.back? = some t)
    (hp : t.val.isNodeProperty = true) (hnr : ¬ RealPrev p) :
    ∃ i, prevRealIdx? p.tokens p.tokens.size = some i ∧ p.tokens[i]! = t := by
  obtain ⟨X, ⟨E, hX, hE, hE0⟩, hsh⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_tokens hpre
  obtain ⟨Y, x, rfl⟩ := Array.eq_push_of_size_ne_zero (xs := X) (by
    intro h
    have h' := congrArg List.length hX
    rw [Array.eq_empty_of_size_eq_zero h] at h'
    have : sc.tokens = #[] := by
      apply Array.eq_empty_of_size_eq_zero; simp [toks, vals] at h'; omega
    rw [this] at hb; cases hb)
  have hx : x = t ∨ x.val = .blockEnd := by
    by_cases he : E = []
    · left; rw [← hE0 he, Array.back?_push] at hb; exact Option.some.inj hb
    · right
      have h1 : (toks (Y.push x)).getLast? = some x.val := by simp [toks]
      rw [hX, List.getLast?_append, List.getLast?_eq_some_getLast he] at h1
      exact hE _ (Option.some.inj h1 ▸ List.getLast_mem he)
  have hne : x.val ≠ .placeholder := by
    rcases hx with rfl | h <;> intro h'
    · rw [h'] at hp; cases hp
    · rw [h'] at h; cases h
  obtain ⟨tl, htl, hpt⟩ : ∃ tl : List (Positioned YamlToken), (∀ m ∈ tl, m.val = .placeholder) ∧
      p.tokens.toList = Y.toList ++ x :: tl := by
    rcases hsh with ⟨h, -⟩ | ⟨q, h, hq, -⟩
    · exact ⟨[], by simp, by rw [h]; simp⟩
    · exact ⟨[q, q], by simp [hq], by rw [h]; simp⟩
  obtain ⟨hi, hi'⟩ := prevRealIdx?_behind (a := p.tokens) (pre := Y.toList) hne tl.reverse []
    (by rw [hpt]; simp) (by simpa using htl)
  have hsz : p.tokens.size = Y.toList.length + 1 + tl.reverse.length := by
    rw [← Array.length_toList, hpt]; simp; omega
  rw [← hsz] at hi
  rcases hx with rfl | h
  · exact ⟨_, hi, hi'⟩
  · exact absurd ⟨_, hi, by rw [hi', h]; rfl⟩ hnr

/-- **At or left of the level behind a park that ends in a property, the property is on an earlier
line** (item 951). -/
lemma propAbove_of_left {input : String} {sc p : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hpre : scanNextToken_preprocess sc = .ok (some (p, c))) (hleft : (p.col : Int) ≤ p.currentIndent)
    (hl : PropLast sc) (hnr : ¬ RealPrev p) : PropAbove p := by
  obtain ⟨t, hb, hp⟩ := hl
  have b := bundle_of_prefix path
  obtain ⟨h_tl, h_lvl⟩ := propPark_of_prefix path h0 hb hp
  have h_ci := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le hpre b.mono b.base
  have h_ge := preprocess_line_ge hpre
  have h_lt : sc.line < p.line := by
    rcases Nat.lt_or_ge sc.line p.line with h | h
    · exact h
    · have := preprocess_col_ge_of_line_eq hpre (by omega)
      omega
  obtain ⟨i, h_i, h_t⟩ := prevLast_of_preprocess hpre hb hp hnr
  exact ⟨i, h_i, by rw [h_t]; exact hp, by rw [h_t, h_tl]; exact h_lt⟩

/-- **`SideContentRest` at every input** (item 951): a content step behind no node is owed nothing.
Right of the level each class is one of the fold's producers; at or left of it, `PropAbove`. -/
lemma sideContentRest (input : String) : SideContentRest input := by
  intro sc s' p c B h0' h_pre hG _ h_c h_nl hO
  have path := B.2.2.1
  rcases hO with ⟨h_right, hR, -, h_npd, h_npo, h_npe, h_nap⟩ | ⟨h_left, h_dir | ⟨h_nr, h_ncp⟩ | h_no⟩
  · rcases hR with ⟨_, _, _, _, _, _, hn | hsp⟩ | hU' | ⟨hc, hpl, hx⟩
    · exact h_nl hn
    · exact h_npo (propOpen_down_of_stayProp B h_pre hsp)
    · obtain ⟨m, sp_scan, sp_prep, sp_mid, -, -, -, hfl, -, h₁, h₂, hssl, h0, hu⟩ := id hU'
      exact not_underRun_of_right path B.2.1 h_pre h_c h_right hfl h₁ h₂ hssl h0 hu
    · have h_al : c = '*' → False := fun h => by
        subst h; exact h_nap (aliasOnProp_of_propLast path h_pre h_right hpl)
      rcases hx with rfl | hfull | ⟨rfl, ha⟩ | ⟨rfl, ht⟩ | hle | hpu
      · exact h_al rfl
      · rcases hc with hc | hc | hc
        · exact h_npe (propExcess_of_propFull path h_pre h_right (.inl hc) hfull)
        · exact h_npe (propExcess_of_propFull path h_pre h_right (.inr hc) hfull)
        · exact h_al hc
      · exact h_npd (propDup_of_last path h_pre h_right (.inl ⟨rfl, ha⟩))
      · exact h_npd (propDup_of_last path h_pre h_right (.inr ⟨rfl, ht⟩))
      · omega
      · obtain ⟨m, sp_scan, sp_prep, sp_mid, hfl, h₁, h₂, hssl, h0, hu⟩ := id hpu
        exact not_underRun_of_right path B.2.1 h_pre h_c h_right hfl h₁ h₂ hssl h0 hu
  · have := right_of_directives B h_pre h_dir
    omega
  · obtain ⟨h_sz, h_ph⟩ := lastReal_of_prefix path
      ((L4YAML.Proofs.ScanStrictCoupling.preprocess_some_directivesPresent h_pre).symm.trans h_c.1)
    have hb : sc.tokens.back? = some sc.tokens[sc.tokens.size - 1]! := by
      rw [Array.back?_eq_getElem?, getElem!_pos _ _ (by omega), Array.getElem?_eq_getElem (by omega)]
    cases h : sc.tokens[sc.tokens.size - 1]!.val.isNodeProperty with
    | true => exact h_ncp (propAbove_of_left path B.2.1 h_pre h_left ⟨_, hb, h⟩ h_nr)
    | false => exact h_nr (preprocess_realPrev (RealLast.prev ⟨_, hb, h_ph, h⟩) h_pre)
  · rw [level_of_left path B.2.1 h_pre h_left] at h_no
    cases h_no

/-! ### Behind a property no `:` confirms an earlier key: `SideAheadRest` (item 1017)

`stand`: what a base state stands behind.  `not_runOwed`: a second property on the first one's line is off `PropRunOwed`.
`noColon_saved`: a property that saves its key leaves `NoColon`.  `noColon_of_owed`: so does every property the side asks about. -/

section AheadRest
open L4YAML.Proofs
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- White space keeps the line. -/
lemma line_of_whites {s p : ScannerState} {a b : SurfPos} (h₁ : ScannerSurfCorr s a) (h₂ : ScannerSurfCorr p b)
    (h_in : p.input = s.input) (hw : GStar SSWhite a b) : p.line = s.line := by
  obtain ⟨ws, hc, hb, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hw
  obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
  rw [(h₁.line_col pre hpre).2.2.2.1, (h₂.line_col (pre ++ ws) (by rw [h_in, hpre, hc, List.append_assoc])).2.2.2.1]
  clear hc hpre h₁ h₂ hw
  induction ws using chars_snoc_induction with
  | h0 => simp
  | hs l x ih =>
    rw [← List.append_assoc, lineBreaks_snoc, ih fun c hc => hb c (by simp [hc])]
    rcases hb x (by simp) with rfl | rfl <;> simp

/-- White space with a tab in it before the landing is the scanner's own finding. -/
lemma tabLoop_of_whites {p : ScannerState} {a b : SurfPos} (h₂ : ScannerSurfCorr p b) (hw : GStar SSWhite a b)
    (hs : a.chars <:+ p.input.toList) (ht : ∀ ws, a.chars = ws ++ b.chars → '\t' ∈ ws) :
    ScannerState.hasTabInPrecedingWhitespaceLoop p.input p.offset p.offset = true := by
  obtain ⟨ws, hc, hb, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hw
  obtain ⟨q, hq⟩ := hs
  obtain ⟨pre, hpre, ho⟩ := h₂.input_prefix
  obtain rfl : pre = q ++ ws := List.append_cancel_right (bs := b.chars) (by rw [← hpre, ← hq, hc, List.append_assoc])
  rw [← ho]
  exact L4YAML.Proofs.TabIndentBridge.hasTabLoop_of_run _ _ q ws b.chars hpre hb (ht ws hc) (by
    rw [listByteSize_append]; have := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le ws; omega)

/-- The property `s` stands behind: the step that pushed it. -/
def PropStep (input : String) (r s : ScannerState) : Prop :=
  ScanPrefix input r ∧ scanNextToken r = .ok (some s) ∧ r.flowLevel = 0 ∧
    ∃ p c, scanNextToken_preprocess r = .ok (some (p, c)) ∧ ContentStep p s c ∧ (c = '&' ∨ c = '!')

/-- What stands behind a state of a scan outside flow, no directive pending: a node, a property's step, or, a key allowed, a
block indicator (its value's line stamped, or an entry's), `---` on its line, or a state no content follows on its line. -/
lemma stand {input : String} {s : ScannerState} (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hd : s.directivesPresent = false) :
    (NodeLast s ∧ (s.col = 0 → s.simpleKeyAllowed = true)) ∨ (∃ r, PropStep input r s) ∨ (¬ PropLast s ∧ s.simpleKeyAllowed = true ∧
      ((0 < s.col ∧ s.currentIndent < (s.col : Int) ∧
          (s.implicitValueLine = some s.line ∨ EntryLast s ∧ s.allowDirectives = false)) ∨
        (0 < s.col ∧ s.docStartLine = some s.line) ∨
        (s.allowDirectives = true ∧
          ∀ a, ScannerSurfCorr s a → a.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.LineTailSuffix a.chars))) := by
  have hB := L4YAML.Proofs.StepFacts.behind_of_prefix path
  have hA := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0
  have hD : s.allowDirectives = true → ¬ PropLast s := fun h hl => by
    rw [allow_false_of_propLast path hl] at h; cases h
  cases path with
  | seed =>
    have h : (StreamBridge.scanSeed input).allowDirectives = true ∧ (StreamBridge.scanSeed input).simpleKeyAllowed = true ∧
        (StreamBridge.scanSeed input).col = 0 := by
      unfold StreamBridge.scanSeed; split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals simp_all [ScannerState.emit, ScannerState.mk']
      · exact ⟨rfl, rfl, rfl⟩
    exact .inr (.inr ⟨hD h.1, h.2.1, .inr (.inr ⟨h.1, fun a ha => .inl (ha.col_eq.trans h.2.2)⟩)⟩)
  | @step r _ hr h =>
    obtain ⟨p, c, hp, hk⟩ := step_kind h
    have hfl : (adOf p).flowLevel = r.flowLevel :=
      (adOf_flowLevel p).trans (L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp)
    rcases hk with ⟨-, -, -, h'⟩ | (⟨-, rfl⟩ | ⟨-, h'⟩) | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, -, h'⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent h'] at hd; cases hd
    · obtain ⟨ends, ds, ht, -, hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
      have := hB.1 ds (by rw [← Array.getLast?_toList, ht]; simp) 3 (by rw [hv]; rfl)
      exact .inr (.inr ⟨not_propLast_docStart p, rfl, .inr (.inl ⟨by omega, L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine p⟩)⟩)
    · have h1 := (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields _ _ h').2.2.1
      exact .inr (.inr ⟨hD h1, L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed h', .inr (.inr ⟨h1, fun a ha =>
        .inr ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix ha.end_eq h').to_surface ha)⟩)⟩)
    · rcases Nat.eq_zero_or_pos r.flowLevel with hz | hz
      · have := flow_dispatch_open h' (hfl.trans hz); omega
      · exact .inl ⟨nodeLast_of_flowClose h' (by rw [hfl]; exact hz) h0, fun hc => by have := close_step_col h hz h0; omega⟩
    · have ho : ∃ v, s.tokens.back? = some v ∧ (v.val = .blockEntry ∨ v.val = .key ∨ v.val = .value) := by
        rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h'.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ h]; exact ⟨_, Array.back?_push .., .inl rfl⟩
        · rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ h]; exact ⟨_, Array.back?_push .., .inr (.inl rfl)⟩
        · rw [TPendingNode.scanValue_tokens _ _ h]; exact ⟨_, Array.back?_push .., .inr (.inr rfl)⟩
      obtain ⟨v, hv, hk⟩ := ho
      have hb := hB.1 v hv 1 (by rcases hk with h | h | h <;> rw [h] <;> rfl)
      have ha := hA v hv (by rcases hk with h | h | h <;> rw [h] <;> rfl)
      refine .inr (.inr ⟨TPendingNode.not_propLast_dispatchBlock h'.2, ha.1, .inl ⟨by omega, by omega, ?_⟩⟩)
      by_cases hi : s.implicitValueLine = some s.line
      · exact .inl hi
      · exact .inr ⟨⟨v, hv, hk.imp_right (·.imp_right (⟨·, hi⟩))⟩,
          (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h'.2).trans
            (adOf_allowDirectives p)⟩
    · have hr0 : r.flowLevel = 0 := by
        rw [← hfl, ← h0]; exact (L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h'.2.2).symm
      by_cases hc : c = '&' ∨ c = '!'
      · exact .inr (.inl ⟨r, hr, h, hr0, p, c, hp, h', hc⟩)
      · exact .inl ⟨nodeLast_of_content h'.2.2 (fun h => hc (.inl h)) fun h => hc (.inr h), lineStart_of_content hr0 hp h'⟩

/-- A landing behind a property's step that saves no key keeps its line and the tokens. -/
lemma land_of_prop {input : String} {r s p : ScannerState} {c : Char} (hS : PropStep input r s) (h0 : s.flowLevel = 0)
    (hd : s.directivesPresent = false) (hp : scanNextToken_preprocess s = .ok (some (p, c))) (ha : p.simpleKeyAllowed = false) :
    p.line = s.line ∧ p.tokens = s.tokens := by
  obtain ⟨pr, h, hr0, q, d, hq, hc, hdc⟩ := hS
  obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hc hdc
  have hz := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
    ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hc.2.2
  obtain ⟨a, hca⟩ := corr_of_prefix (pr.step h)
  obtain ⟨_, _, _, h | ⟨-, h1, -, h2, -⟩, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s a p c hca hp
  · have := (h.2.2.2 (by rw [hca.col_eq]; omega) (by
      unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1
    rw [ha] at this; cases this
  · obtain ⟨t, ht, hv⟩ := propLast_of_prop hc.2.2 hdc
    exact ⟨(h1 hn (lastReal_of_step h hd)).1, (h2 hn hk).2.1⟩

/-- Behind a property's step on its line no second one is on `PropRunOwed`: the scanner refused it. -/
lemma not_runOwed {input : String} {r s p t : ScannerState} {c : Char} (hS : PropStep input r s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c)
    (hcc : c = '&' ∨ c = '!') (ha : p.simpleKeyAllowed = false) : ¬ PropRunOwed s p c := by
  have hdp := fun {s p : ScannerState} {c : Char} => L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p c
  obtain ⟨hln, htk⟩ := land_of_prop hS h0 ((hdp hp).symm.trans hc.1) hp ha
  obtain ⟨pr, h, hr0, q, d, hq, hs, hdc⟩ := hS
  have path := pr.step h
  have hz := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
    ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hs.2.2
  have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  have hc2 : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have hatk : (adOf p).tokens = s.tokens := by rw [← htk]; unfold adOf; split <;> rfl
  have hal : (adOf p).line = s.line := by rw [← hln]; unfold adOf; split <;> rfl
  obtain ⟨v, hv, hvp⟩ := propLast_of_prop hs.2.2 hdc
  have hvl := (propPark_of_prefix path h0 hv hvp).1
  have hlr := L4YAML.Proofs.PropsAdjacent.lastReal_of_back hv (L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty hvp)
  rintro (h | h | h | ⟨ts, t₁, t₂, h, h1, h2⟩ | ⟨rfl, w, hw, hwp⟩ | ⟨rfl, w, hw, hwp⟩)
  · omega
  · omega
  · obtain ⟨a, hca⟩ := corr_of_prefix path
    obtain ⟨b, hcb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a hca p c hp
    have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
    have he : s.peek? = p.peek? := by unfold ScannerState.peek?; rw [hca.end_eq, hcb.end_eq, hin, h]
    have hn : L4YAML.Proofs.StreamAccum.NextIsSep s := by
      rcases hdc with rfl | rfl
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_anchor_next hs.2.2
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_tag_next hs.2.2
    unfold L4YAML.Proofs.StreamAccum.NextIsSep at hn
    rw [he, hpk] at hn
    rcases hcc with rfl | rfl <;> revert hn <;> simp <;> decide
  · obtain ⟨t', -, ht'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hs.2.2 hdc
    have hqt : q.tokens.toList = ts ++ [t₁] := by
      have h4 := congrArg (List.dropLast ∘ Array.toList) ht'
      simp only [Function.comp, h, Array.toList_push, List.dropLast_concat] at h4
      rw [show ts ++ [t₁, t₂] = (ts ++ [t₁]) ++ [t₂] by simp, List.dropLast_concat] at h4
      rw [h4]; split <;> rfl
    obtain ⟨X, ⟨E, hE, hb, hX⟩, ⟨hqX, hqa⟩ | ⟨w, hqX, hw, -⟩⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_tokens hq
    rotate_left
    · have := congrArg List.getLast? (hqX ▸ hqt)
      simp at this; rw [← this, hw] at h1; cases h1
    have hr : r.tokens.back? = some t₁ := by
      rcases List.eq_nil_or_concat E with rfl | ⟨E', e, rfl⟩
      · rw [← hX rfl, ← hqX, ← Array.getLast?_toList, hqt]; simp
      · have h7 := congrArg List.getLast? hE
        rw [← hqX] at h7
        simp [L4YAML.Proofs.DirectiveRuns.toks, hqt] at h7
        rw [h7, hb e (by simp)] at h1; cases h1
    have hqf : q.inFlow = false := by
      unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, hr0]; rfl
    have hrd := (hdp hq).symm.trans hs.1
    rcases stand pr hr0 hrd with ⟨hN, -⟩ | ⟨_, hS'⟩ | ⟨hN, -⟩
    · exact hN.not_propLast ⟨_, hr, h1⟩
    · have hl1 := (propPark_of_prefix pr hr0 hr h1).1
      have hl2 := (land_of_prop hS' hr0 hrd hq (hqa hqf)).1
      have hl3 := (prop_step hr0 hq hs hdc).2.1
      have hf : propertyRunFull (adOf p) = false := by
        rcases hcc with rfl | rfl
        · exact L4YAML.Proofs.StreamAccum.propertyRunFull_false_of_anchor_dispatch hc2
        · exact L4YAML.Proofs.StreamAccum.propertyRunFull_false_of_tag_dispatch hc2
      have hT : s.tokens = (ts ++ [t₁, t₂]).toArray := by rw [← h]
      obtain rfl : v = t₂ := by rw [hT] at hv; simpa using hv.symm
      have n1 := L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty h1
      have n2 := L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty h2
      unfold propertyRunFull at hf
      rw [hatk, hal, hT] at hf
      simp [prevRealIdx?, n1, n2, h1, h2, hvl, hl1, ← hl2, hl3] at hf
    · exact hN ⟨_, hr, h1⟩
  · obtain rfl := Option.some.inj (hv.symm.trans hw)
    exact (L4YAML.Proofs.PropsAdjacent.hasAnchor_guard (by rw [hatk]; exact hlr)
      (L4YAML.Proofs.StreamAccum.propertyRunHasAnchor_false_of_dispatch hc2) hwp).2 (by rw [hal]; exact hvl)
  · obtain rfl := Option.some.inj (hv.symm.trans hw)
    exact (L4YAML.Proofs.PropsAdjacent.hasTag_guard (by rw [hatk]; exact hlr)
      (L4YAML.Proofs.StreamAccum.propertyRunHasTag_false_of_dispatch hc2) hwp).2 (by rw [hal]; exact hvl)

/-- A key saved on `KeyOwed` at a content step on its line, no block scalar: one of the four facts holds at the landing.
    `hF` is the one arm the proof does not close, a `:` behind a node on its line; `KeySide` refutes it by `NodeLineKeyOn`. -/
lemma noColon_saved {input : String} {sp : SurfPos} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ContentStep p t c) (n3 : c ≠ '|') (n4 : c ≠ '>') (hln : t.line = p.line) (ha : p.simpleKeyAllowed = true)
    (hbare : scanNextToken_checkBareDocument p = .ok ()) (hK : KeyOwed sp s p t c)
    (hF : c = ':' → NodeLast s → p.line = s.line → s.col ≠ 0 → NoColon p) :
    NoColon p := by
  have hB := bundle_of_prefix path
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp hB.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp hB.mono
  have hle := (L4YAML.Proofs.ColFloor.preprocess_colfloor hp hB.cf hB.base).floor
    (L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ hp hf)
  have hko := preprocess_saved_key_offset_post ha hf hp
  have hkc := (preprocess_saved_key_post ha hf hp).2.2
  have hst := stand path h0 hd
  have tab : ∀ {a b}, ScannerSurfCorr p b → GStar SSWhite a b → a.chars <:+ p.input.toList →
      (∀ ws, a.chars = ws ++ b.chars → '\t' ∈ ws) → NoColon p := fun h₂ hw hs ht =>
    .inr (.inr (.inr (by rw [hko]; exact tabLoop_of_whites h₂ hw hs ht)))
  -- a landing on the top level's column
  have lev : (p.col : Int) ≤ p.currentIndent →
      NoColon p ∨ (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := fun hl => by
    have hsz : 1 < p.indents.size := Classical.byContradiction fun h => by
      have := hb.currentIndent_of_size_le_one (by omega); omega
    have hbk : p.indents.back? = some p.indents[p.indents.size - 1] := by
      rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem]
    have he := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (s := p) (by omega)
    obtain ⟨ks, hk⟩ := levelsOf_top hsz hbk
    generalize p.indents[p.indents.size - 1] = e at hbk he hk
    have hec : e.column = (p.col : Int) := by omega
    cases hq : e.isSequence with
    | true => exact .inl (.inr (.inr (.inl (by unfold StreamAccum.SeqTopKey; rw [hbk]; simp [hq, hec, hkc]))))
    | false =>
      unfold frameOf at hk
      split at hk
      · exact .inr (.inr ⟨ks, by rw [hk]; simp [FrameLevel.ofEntry, hq, hec]⟩)
      · exact .inr (.inl ⟨ks, by rw [hk]; simp [FrameLevel.ofEntry, hq, hec]⟩)
  -- white space from the park
  have run : KeyWhiteRun s p → (CompactGuard s p ∨ (p.col : Int) ≤ p.currentIndent) → NoColon p := by
    rintro ⟨a, b, l, h₁, h₂, hwh, ⟨rfl, hz⟩ | ⟨-, hsf, sa, sb, w1, ht, hh, w2⟩⟩ hg
    rotate_left
    · refine tab h₂ hwh (hsf.trans ?_) fun ws hws => ?_
      · obtain ⟨pre, h, -⟩ := h₁.input_prefix
        exact ⟨pre, by rw [hin, h]⟩
      · obtain ⟨u1, e1, -, -⟩ := whites_bytes w1
        obtain ⟨u2, e2, -, -⟩ := whites_bytes w2
        have e3 : sa.chars = '\t' :: sb.chars := by
          cases ht with
          | space => simp at hh
          | tab => rfl
        obtain rfl : ws = u1 ++ '\t' :: u2 := List.append_cancel_right (bs := b.chars) (by rw [← hws, e1, e3, e2]; simp)
        simp
    have hl := line_of_whites h₁ h₂ hin hwh
    have hpk := StreamAccum.preprocess_some_peek hp
    have hhd := LineOpenGuard.head_of_peek h₂ hpk
    have hcg := ContentTransports.preprocess_col_ge_of_line_eq hp hl
    rcases hst with ⟨hN, -⟩ | ⟨r, pr, -, hr0, q, d, hq, hs, hdc⟩ | ⟨-, -, ⟨h1, h2, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩
    · obtain ⟨hw', h'⟩ := LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
      have := h' (((nodeRest_of_prefix path h0 hN h₁).resolve_left hz).across_whites hwh hhd hw')
      subst this
      exact hF rfl hN hl (by rw [← h₁.col_eq]; exact hz)
    · obtain ⟨k1, k2, -, k4⟩ := prop_step hr0 hq hs hdc
      have k5 := (preprocess_of_line_eq hp hl).2 k4
      obtain ⟨m1, m2, m3⟩ := preprocess_saved_key_post ha hf hp
      have k6 := LineOpenGuard.dispatchContent_props_col_lt hdc
        ((adOf_peek q).trans (StreamAccum.preprocess_some_peek hq)) hs.2.2
      have k7 : (adOf q).col = q.col := by unfold adOf; split <;> rfl
      have k8 := (ColFloor.preprocess_colfloor hq (bundle_of_prefix pr).cf (base_of_prefix pr)).key
      rw [← k1, ← k5] at k8
      rcases k8 m1 with h | h <;> omega
    · have hn : ¬ (p.col : Int) ≤ p.currentIndent := fun h => by
        have := PreprocessIndentStable.currentIndent_of_indents_eq ((preprocess_of_line_eq hp hl).1 (by omega)); omega
      rcases h with h | ⟨hE, had⟩
      · exact .inl (by rw [StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp, h, hl])
      · rcases hg.resolve_right hn had hE (fun ⟨_, h⟩ => hn (by have := levelsOf_head_width hb hm h; simp at this; omega)) with h | h
        · omega
        · obtain ⟨pre, ws, rest, hi, hb1, hb2, htb⟩ := h
          obtain ⟨q1, e1, o1⟩ := h₁.input_prefix
          obtain ⟨q2, e2, o2⟩ := h₂.input_prefix
          refine tab h₂ hwh ⟨q1, by rw [hin, e1]⟩ fun v hv => ?_
          obtain rfl := CursorReplay.prefix_unique ((List.append_assoc ..).symm.trans (hi.symm.trans e1)) (hb1.trans o1.symm)
          have e3 := CursorReplay.prefix_unique (hi.symm.trans ((congrArg String.toList hin.symm).trans e2)) (hb2.trans o2.symm)
          obtain rfl : ws = v := List.append_cancel_left (as := pre) (List.append_cancel_right (bs := b.chars) (by
            rw [e3, ← e2, hin, e1, hv, List.append_assoc]))
          exact htb
    · exact .inr (.inl (by rw [StreamAccum.preprocess_preserves_docStartLine _ _ _ hp, h, hl]))
    · exact (((h _ h₁).resolve_left hz).no_content_across_whites hwh hhd (LineOpenGuard.dispatchContent_ok_charFacts hc.2.2).1
        (ColFloor.preprocess_not_break hp) (contentStep_ne_hash hc)).elim
  -- behind a node, a level's column
  have node : NodeLast s → (p.col : Int) ≤ p.currentIndent := fun hN => by
    cases hx : p.indents.any fun e => e.column == (p.col : Int) with
    | true =>
      obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp hx
      have := hm.le_currentIndent _ (Array.getElem_mem hi)
      simp at h; omega
    | false => exact (StreamAccum.bareDocument_refutes_landing hbare hp
        (StreamAccum.notBoundary_of_col0 hc.not_boundary) hf ha hB.base hx hN.completedTail.1).elim
  have top : ∀ {l ks}, levelsOf p = l :: ks → l.width = p.col → (p.col : Int) ≤ p.currentIndent := fun h h' => by
    have := levelsOf_head_width hb hm h; omega
  rcases hK with h | h | ⟨-, h | ⟨-, ⟨⟨_, h⟩, hw⟩ | ⟨hnm, hns, h⟩ | ⟨⟨_, h⟩, hw⟩⟩⟩
  · exact absurd h n3
  · exact absurd h n4
  · exact absurd hln h
  · exact run hw (.inr (top h rfl))
  · have lev' := fun h => (lev h).resolve_right (fun h => h.elim hnm hns)
    rcases h with (⟨_, _, _, _, _, _, hN | hS⟩ | ⟨a, hca, hz, had⟩ | ⟨hw, hg⟩ | ⟨-, -, h⟩) | h
    · exact lev' (node hN)
    · have := dangling_check_of_step h_ok hp
      unfold scanNextToken_checkDanglingNode at this
      rw [ha] at this
      cases hx : danglingNodePos? s with
      | none => exact absurd hx hS.2.1
      | some _ => rw [hx] at this; cases this
    · rcases hst with ⟨hN, -⟩ | ⟨r, -, -, hr0, q, d, hq, hs, hdc⟩ | ⟨-, -, h | h | h⟩
      · exact lev' (node hN)
      · have := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
          ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hs.2.2
        rw [← hca.col_eq, hz] at this; omega
      · rw [← hca.col_eq] at h; omega
      · rw [← hca.col_eq] at h; omega
      · rw [had] at h; cases h.1
    · exact run hw (.inl hg)
    · exact absurd h hnm
    · exact lev' h
  · exact run hw (.inr (top h rfl))

/-- A property's step passed §9.2's bare-document check. -/
lemma bare_of_prop {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!') (ht0 : t.flowLevel = 0) (h0 : s.flowLevel = 0) :
    scanNextToken_checkBareDocument p = .ok () := by
  have hl := propLast_of_prop hc.2.2 hcc
  obtain ⟨p', c', hp', hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by simpa using hp'.symm.trans hp
  rcases hk with ⟨h, -⟩ | (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hG, hb, -⟩
  · subst h; simp at hcc
  · subst h; exact absurd hl (not_propLast_docStart _)
  · have := allow_false_of_propLast (path.step h_ok) hl
    rw [(DirectiveRuns.scanDocumentEnd_fields _ _ h).2.2.1] at this; cases this
  · have := flow_dispatch_open h ((adOf_flowLevel _).trans ((StreamAccum.preprocess_preserves_flowLevel _ _ _ hp).trans h0))
    omega
  · exact absurd hl (TPendingNode.not_propLast_dispatchBlock h.2)
  · exact (content_step_parts h_ok hp hG hb).1

/-- Every property's step the side asks leaves one of the four facts behind it. -/
lemma noColon_of_owed {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    ∀ {p t : ScannerState} {c : Char}, s.flowLevel = 0 → scanNextToken s = .ok (some t) →
      scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c → (c = '&' ∨ c = '!') →
      KeyOwed ⟨input.toList, 0⟩ s p t c → (PropStepClear input s → PropRunOwed s p c) → NoColon t := by
  have saved : ∀ {s p t : ScannerState} {c : Char}, ScanPrefix input s → s.flowLevel = 0 → scanNextToken s = .ok (some t) →
      scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c → (c = '&' ∨ c = '!') →
      KeyOwed ⟨input.toList, 0⟩ s p t c → p.simpleKeyAllowed = true → NoColon t := by
    intro s p t c path h0 h_ok hp hc hcc hK ha
    obtain ⟨k1, k2, -, -⟩ := prop_step h0 hp hc hcc
    have ht0 : t.flowLevel = 0 := (ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2).trans
      ((adOf_flowLevel p).trans ((StreamAccum.preprocess_preserves_flowLevel _ _ _ hp).trans h0))
    have h := noColon_saved path h0 h_ok hp hc (by rcases hcc with rfl | rfl <;> decide) (by rcases hcc with rfl | rfl <;> decide)
      (prop_step h0 hp hc hcc).2.1 ha (bare_of_prop path h_ok hp hc hcc ht0 h0) hK (fun h => by subst h; simp at hcc)
    have e1 : t.implicitValueLine = p.implicitValueLine :=
      (ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2).trans (adOf_ivl p)
    have e2 : t.docStartLine = p.docStartLine := by
      rw [ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ hc.2.2]; split <;> rfl
    have e3 : t.indents = p.indents := by
      rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2]; split <;> rfl
    obtain ⟨a, hca⟩ := corr_of_prefix path
    unfold NoColon at h ⊢
    rw [e1, e2, k2, scanNextToken_input hca h_ok, k1, ← TabIndentBridge.preprocess_input hp]
    exact h.imp_right (·.imp_right (·.imp_left (·.of_eq e3 (by rw [k1]))))
  induction path with
  | seed =>
    intro p t c h0 h_ok hp hc hcc hK _
    exact saved .seed h0 h_ok hp hc hcc hK (StreamAccum.preprocess_simpleKeyAllowed_mono (by
      unfold StreamBridge.scanSeed; split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals rfl
      · rfl) hp)
  | @step r s hr h ih =>
    intro p t c h0 h_ok hp hc hcc hK hR
    have path := hr.step h
    by_cases ha : p.simpleKeyAllowed = true
    · exact saved path h0 h_ok hp hc hcc hK ha
    have ha' : p.simpleKeyAllowed = false := by simpa using ha
    have hd := (ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
    rcases stand path h0 hd with ⟨hN, hz⟩ | ⟨r', hS⟩ | ⟨-, h', -⟩
    · obtain ⟨a, hca⟩ := corr_of_prefix path
      have hnz : a.col ≠ 0 := fun h => ha (StreamAccum.preprocess_simpleKeyAllowed_mono (hz (hca.col_eq.symm.trans h)) hp)
      obtain ⟨_, _, _, h | ⟨rfl, -⟩, hw, -, hcb, he | he, -⟩ :=
        StreamAccum.preprocess_some_ssl_comments_anyCol s a p c hca hp
      · exact absurd (h.2.2.2 hnz (by
          unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1 ha
      · exact absurd (h.2.2.2 hnz (by
          unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1 ha
      · subst he
        obtain ⟨hw', h'⟩ := LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
        have := h' (((nodeRest_of_prefix path h0 hN hca).resolve_left hnz).across_whites hw
          (LineOpenGuard.head_of_peek hcb (StreamAccum.preprocess_some_peek hp)) hw')
        subst this; simp at hcc
      · rw [StreamAccum.preprocess_some_peek hp] at he; cases he
    · have hno := not_runOwed hS h0 hp hc hcc ha'
      have hln := (land_of_prop hS h0 hd hp ha').1
      obtain ⟨pr, h2, hr0, q, d, hq, hs, hdc⟩ := hS
      obtain rfl := hr.pred_unique pr h h2
      obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hs hdc
      refine noColon_prop path h0 hn hk hp hc hcc h_ok hln (ih hr0 h hq hs hdc ?_ fun hcl => ?_)
      · exact Classical.byContradiction fun hx => hno (hR (.first hr h hr0 hq hs hdc hx))
      · exact Classical.byContradiction fun hx => hno (hR (.more hcl hr h hr0 hq hs hdc hx))
    · exact absurd (StreamAccum.preprocess_simpleKeyAllowed_mono h' hp) ha

/-- **`SideAheadRest` at every input** (item 1017; `a: &x !t b: c`): the property the side asks about leaves `NoColon`, and behind
`NoColon` no `:` confirms an earlier key. -/
lemma sideAheadRest (input : String) : SideAheadRest input := by
  intro sc s' B h0 _ _ hK p c t hp hc h_ok ha hl hno
  obtain ⟨r, pr, h, hr0, q, d, hq, hs, hdc⟩ : ∃ r, PropStep input r s' := by
    rcases stand (B.2.2.1.step B.1) h0 ((ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1)
      with ⟨h, -⟩ | h | ⟨h, -⟩
    · exact absurd hl h.not_propLast
    · exact h
    · exact absurd hl h
  obtain rfl := B.2.2.1.pred_unique pr B.1 h
  obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hs hdc
  obtain ⟨k1, k2⟩ := hK q d hq hs hdc
  exact aheadFree_of_noColon (pr.step h) h0 hn hk (noColon_of_owed pr hr0 h hq hs hdc k1 k2) p c t hp hc h_ok ha hl hno

end AheadRest

end L4YAML.Proofs.Serialization.TraceOf.ContentTransports

end Blanket
