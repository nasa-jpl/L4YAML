/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Scanner.DirectiveReplay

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

end L4YAML.Proofs.Serialization.TraceOf.ContentTransports

end Blanket
