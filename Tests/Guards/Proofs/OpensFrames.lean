/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.OpensCarrier

/-!
# Item 1060 — the three frames of `Opens` and the joint induction, on two named premises

Capstone: `parse_iff_grammar`, through `Owed.start` at the two close arms.  An opener pushes one start and keeps
the outer ones (`same_open`), a closer pops one (`same_close`, with `closer_level` read off the dispatcher), any
other step keeps them (`same_keep`).  `owedAlong_of_carried` carries `Opens` beside `Owed`.  Named premises of
this item: `KeyInAlong` and `KeepTokens`; `OpenStart` is the opener item's.  Nothing is paid here.
-/

namespace L4YAML.Tests.Guards.OpensCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)

/-! ## A3 the three frames, on the tokens -/

/-- A real token stands in front of an open flow collection (from the library's `FlowReplay`). -/
lemma real_of_flow {s : ScannerState} (hF : L4YAML.Proofs.FlowReplay.FlowReplay s) (hz : 0 < s.flowStack.size) :
    s.tokens.toList.filter isReal ≠ [] := by
  intro hn
  have hb : ∀ v ∈ L4YAML.Proofs.DirectiveRuns.vals s, L4YAML.Proofs.FlowReplay.isBracket v = false := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    have hq : isReal t = false := by simpa using List.filter_eq_nil_iff.1 hn t ht
    cases hv : t.val
    all_goals first | rfl | simp [isReal, hv] at hq
  have h0 := L4YAML.Proofs.FlowReplay.replayL_append [] _ hb
  rw [List.nil_append, ← L4YAML.Proofs.FlowReplay.flowReplay_eq, ← hF.1] at h0
  rw [← Array.length_toList, h0] at hz
  cases hz

/-- The state in front of the dispatch has the tokens, less placeholders, and the flow of the state before. -/
lemma front {s p : ScannerState} {c : Char} (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    (∃ N, (adOf p).tokens.toList = s.tokens.toList ++ N ∧ ∀ t ∈ N, isReal t = false) ∧
    (adOf p).flowStack = s.flowStack ∧ (adOf p).flowLevel = s.flowLevel := by
  have h1 := L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack s p c hpre
  have h2 := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre
  refine ⟨by rw [(L4YAML.Tests.Guards.OwedHere.toks_ad p).1]; exact OwedStart.toks_preprocess hpre, ?_, ?_⟩ <;>
    (unfold adOf; split <;> assumption)

/-- The scanner takes a closer inside flow only (read off the dispatcher). -/
lemma closer_level {a : Arm} (hc : a ∈ closers) {s s' p : ScannerState} {c : Char}
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') : (adOf p).flowLevel ≠ 0 := by
  intro hz
  obtain ⟨w, hw, hwc⟩ : ∃ w, L4YAML.Proofs.DirectiveRuns.vals s' = L4YAML.Proofs.DirectiveRuns.vals (adOf p) ++ [w] ∧
      (w = .flowSequenceEnd ∨ w = .flowMappingEnd) := by
    simp only [closers, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> subst ha
    · exact ⟨_, L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _, .inl rfl⟩
    · exact ⟨_, L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _, .inr rfl⟩
  have hl : ∀ {l : List YamlToken} {v}, L4YAML.Proofs.DirectiveRuns.vals s' = l ++ [v] → v = w := fun hv => by
    simpa using ((List.append_inj' (hw.symm.trans hv) rfl).2).symm
  have no : ∀ (b : Arm) (v : YamlToken), b.last = some v → b.At p c s' → False := fun b v hv hb => by
    obtain ⟨l, e⟩ := arm_last hb hv
    rw [hl e] at hv
    rcases hwc with rfl | rfl <;> cases b <;> simp [Arm.last] at hv
  obtain ⟨p', c', hpre', harm⟩ := L4YAML.Tests.Guards.PositionalStepProofs.step_arms h
  rw [hpre] at hpre'; cases hpre'
  rcases harm with hs | hf | hb | ⟨hs, hcn⟩
  · rcases L4YAML.Tests.Guards.PositionalStepProofs.structural_elim hs with h1 | h1 | h1
    · exact no .docStart _ rfl h1
    · exact no .docEnd _ rfl h1
    · have hv' : L4YAML.Proofs.DirectiveRuns.vals s' = L4YAML.Proofs.DirectiveRuns.vals p ++ [w] := by
        rw [hw]; unfold adOf; split <;> rfl
      rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' h1).1 with hd | ⟨d, hd, hd'⟩
      · rw [hd] at hv'; simpa using congrArg List.length hv'
      · rw [hl hd] at hd'; rcases hwc with rfl | rfl <;> cases hd'
  · unfold scanNextToken_dispatchFlowIndicators at hf
    replace hf := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hf
    simp only [bind, Except.bind, pure, Except.pure] at hf
    repeat' split at hf
    all_goals first
      | (simp at hf; done)
      | (simp_all; done)
      | (simp only [Except.ok.injEq, Option.some.injEq] at hf; subst hf
         first
           | exact no .seqStart _ rfl rfl
           | exact no .mapStart _ rfl rfl)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
    · exact no .blockEntry _ rfl h1
    · exact no .key _ rfl h1
    · exact no .value _ rfl h1
  · obtain ⟨tk, htk, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hcn
    have e := hl (l := L4YAML.Proofs.DirectiveRuns.vals (adOf p)) (v := tk) (by
      simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, hpush])
    subst e
    rcases hwc with rfl | rfl <;> simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at htk

/-- A token that opens or closes a flow collection. -/
def br (t : PT) : Bool := L4YAML.Proofs.FlowReplay.isBracket t.val

lemma walk_br : ∀ (Y : List PT) (d : Nat), walk (Y.filter br) d = walk Y d
  | [], _ => rfl
  | t :: r, d => by
    have ih := walk_br r
    cases hv : t.val <;> simp [List.filter_cons, br, L4YAML.Proofs.FlowReplay.isBracket, walk, hv, ih]

lemma walk_mono : ∀ (Y : List PT) (d e n : Nat), walk Y d = some e → walk Y (d + n) = some (e + n)
  | [], d, e, n, h => by simp only [walk, Option.some.injEq] at h ⊢; omega
  | t :: r, d, e, n, h => by
    unfold walk at h ⊢
    cases hv : t.val <;> simp only [hv] at h ⊢
    all_goals first
      | (split at h
         · cases h
         · rw [if_neg (by omega), show d + n - 1 = d - 1 + n by omega]; exact walk_mono r _ e n h)
      | (rw [show d + n + 1 = d + 1 + n by omega]; exact walk_mono r _ e n h)
      | exact walk_mono r _ e n h

/-- The first token of a scan prefix is real, and no saved key is at it. -/
lemma first_real {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    ∃ t r, s.tokens.toList = t :: r ∧ isReal t = true := by
  induction path with
  | seed =>
    obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
    exact ⟨t, [], by simp [ht], by simp [isReal, hv]⟩
  | @step s s' q h ih =>
    obtain ⟨t, r, ht, hr⟩ := ih
    obtain ⟨h0, -, hk⟩ := L4YAML.Tests.Guards.StartRestSplit.first_token q
    have h1 := L4YAML.Proofs.ScannerCorrectness.scanNextToken_adds_tokens _ _ h
    have e := L4YAML.Proofs.ScannerCorrectness.scanNextToken_preserves_prefix _ _ h 1 h0 hk 0 (by omega)
    have e0 : s.tokens[0] = t := by simp [← Array.getElem_toList, ht]
    refine ⟨t, s'.tokens.toList.tail, ?_, hr⟩
    rw [← e0, ← e, ← Array.getElem_toList]
    exact (List.cons_head_tail (List.ne_nil_of_length_pos (by simp; omega))).symm.trans (by simp [List.head_eq_getElem])

/-- **Named premise** (the scanner side of the keep frame, per arm): a step that is no bracket keeps the tokens in
front of the live key's slot, the brackets, and the flow. -/
def KeepTokens : Prop := ∀ a, a ∉ openers → a ∉ closers → ∀ (i : String) (s s' p : ScannerState) (c : Char),
  ScanPrefix i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
    ∃ j, s'.tokens.toList.take j = s.tokens.toList.take j ∧
      (j = s.tokens.size ∨ (s.simpleKey.possible = true ∧ j = s.simpleKey.tokenIndex)) ∧
      s'.tokens.toList.filter br = s.tokens.toList.filter br ∧
      s'.flowStack = s.flowStack ∧ s'.flowLevel = s.flowLevel

/-- A3a: a step that is no bracket: each open collection has the start it had. -/
lemma same_keep (hT : KeepTokens) {a : Arm} (ho : a ∉ openers) (hc : a ∉ closers) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hK : KeyIn s) :
    s'.flowStack.size = s.flowStack.size ∧
    ∀ k, k < s.flowStack.size → Same (closeN (k + 1) s) (closeN (k + 1) s') := by
  obtain ⟨j, hj, hjk, hb, hs, hl⟩ := hT a ho hc i s s' p c path h hpre ha
  refine ⟨by rw [hs], fun k hk => ?_⟩
  obtain ⟨t, r, ht, hr⟩ := first_real path
  have hj1 : 1 ≤ j := by
    rcases hjk with rfl | ⟨hp, rfl⟩
    · simp [← Array.length_toList, ht]
    · exact (L4YAML.Tests.Guards.StartRestSplit.first_token path).2.2.1 hp
  have es : s.tokens.toList = s.tokens.toList.take j ++ s.tokens.toList.drop j := (List.take_append_drop _ _).symm
  have es' : s'.tokens.toList = s.tokens.toList.take j ++ s'.tokens.toList.drop j := by
    rw [← hj]; exact (List.take_append_drop _ _).symm
  have hbr : (s'.tokens.toList.drop j).filter br = (s.tokens.toList.drop j).filter br := by
    have := hb; rw [es', List.filter_append] at this
    conv at this => rhs; rw [es, List.filter_append]
    exact List.append_cancel_left this
  have rv : ∀ L : List PT, ((L.filter isReal).reverse).filter br = (L.filter br).reverse := fun L => by
    rw [List.filter_reverse, List.filter_filter]; congr 2; funext u
    cases hv : u.val <;> simp [br, isReal, L4YAML.Proofs.FlowReplay.isBracket, hv]
  obtain ⟨e, he⟩ : ∃ e, walk (realFrom s j) (k + 1) = some e := by
    have h1 : walk (realFrom s j) 1 ≠ none := by
      rcases hjk with rfl | ⟨hp, rfl⟩
      · rw [realFrom, List.drop_eq_nil_of_le (by simp)]; simp [walk]
      · exact hK.1 hp
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1
    exact ⟨e + k, by simpa [Nat.add_comm] using walk_mono _ 1 e k he⟩
  have he' : walk (realFrom s' j) (k + 1) = some e := by
    rw [← he, ← walk_br (realFrom s' j), ← walk_br (realFrom s j)]; simp only [realFrom]; rw [rv, rv, hbr]
  have tg : ∀ x : ScannerState, x.tokens.toList = s.tokens.toList.take j ++ x.tokens.toList.drop j →
      walk (realFrom x j) (k + 1) = some e → target (closeN (k + 1) x) =
        ((afterNode ((s.tokens.toList.take j).reverse.filter isReal) e).dropWhile (·.val.isNodeProperty)).length := by
    intro x ex hw
    have : realToks x = realFrom x j ++ (s.tokens.toList.take j).reverse.filter isReal := by
      conv => lhs; rw [realToks, ex]
      simp [realFrom, List.filter_reverse]
    rw [target_closed, this, afterNode_walk _ _ _ _ (by omega) hw]
  obtain ⟨C, c1, -, -, c4, c5⟩ := closeN_fields (k + 1) s
  obtain ⟨D, d1, -, -, d4, d5⟩ := closeN_fields (k + 1) s'
  refine same_split (A := s.tokens.toList.drop j ++ C) (B := s'.tokens.toList.drop j ++ D)
    (by rw [c1, ← List.append_assoc, List.take_append_drop]) (by rw [d1, ← List.append_assoc, ← es']) ?_
    (tg s es he) (tg s' es' he') (by rw [c5, d5, hl]) (Array.toList_inj.1 (by rw [c4, d4, hs]))
  rw [ht]; obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp [hr]

/-- A3b: an opener: one more, the outer ones kept. -/
lemma same_open {a : Arm} (ho : a ∈ openers) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') :
    s'.flowStack.size = s.flowStack.size + 1 ∧
    ∀ k, k < s.flowStack.size → Same (closeN (k + 1) s) (closeN (k + 2) s') := by
  obtain ⟨⟨N, hN, hNr⟩, fs, fl⟩ := front hpre
  obtain ⟨t, b, ht, hv, hs, hl⟩ : ∃ (t : PT) (b : Bool), s'.tokens.toList = (adOf p).tokens.toList ++ [t] ∧
      (t.val = .flowSequenceStart ∨ t.val = .flowMappingStart) ∧ s'.flowStack = (adOf p).flowStack.push b ∧
      s'.flowLevel = (adOf p).flowLevel + 1 := by
    simp only [openers, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> subst ha
    · exact ⟨_, true, by simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]; rfl,
        .inl rfl, by simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
        by simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]⟩
    · exact ⟨_, false, by simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]; rfl,
        .inr rfl, by simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
        by simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]⟩
  rw [fs] at hs; rw [fl] at hl; rw [hN] at ht
  refine ⟨by simp [hs], fun k hk => ?_⟩
  obtain ⟨C, c1, -, -, c4, c5⟩ := closeN_fields (k + 1) s
  obtain ⟨D, d1, -, -, d4, d5⟩ := closeN_fields (k + 2) s'
  have hr : realToks s' = t :: realToks s := by
    rw [L4YAML.Tests.Guards.OwedHere.realToks_append (List.append_assoc _ _ _ ▸ ht)]
    have : N.reverse.filter isReal = [] := List.filter_eq_nil_iff.2 fun u hu => by simp [hNr u (List.mem_reverse.1 hu)]
    have hr : isReal t = true := by rcases hv with e | e <;> simp [isReal, e]
    simp [List.filter_append, this, hr]
  refine same_split (P := s.tokens.toList) (e := k + 1) c1 (by rw [d1, ht, List.append_assoc, List.append_assoc])
    (real_of_flow (L4YAML.Proofs.FlowReplay.flowInv_of_prefix path).1 (by omega)) (target_closed k s) ?_
    (by rw [c5, d5, hl]; omega) ?_
  · rw [target_closed (k + 1) s', hr]
    conv => lhs; unfold afterNode
    have e : ¬ ((k + 1 + 1 - 1 == 0) = true) := by simp
    rcases hv with e' | e' <;> simp only [e', e, if_false] <;> rfl
  · apply Array.toList_inj.1
    rw [c4, d4, hs]
    simp only [Array.toList_push, Array.size_push]
    rw [List.take_append_of_le_length (by simp)]
    congr 1; omega

/-- A3c: a closer: one fewer, the outer ones kept; the state behind is the innermost one closed. -/
lemma same_close {a : Arm} (hc : a ∈ closers) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') :
    s'.flowStack.size + 1 = s.flowStack.size ∧ Same (closeTop s) s' ∧
    ∀ k, k < s'.flowStack.size → Same (closeN (k + 2) s) (closeN (k + 1) s') := by
  obtain ⟨⟨N, hN, hNr⟩, fs, fl⟩ := front hpre
  have hz := closer_level hc h hpre ha
  have hF := (L4YAML.Proofs.FlowReplay.flowInv_of_prefix path).1
  obtain ⟨t, ht, hv, hs, hl⟩ : ∃ t : PT, s'.tokens.toList = (adOf p).tokens.toList ++ [t] ∧
      (t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd) ∧ s'.flowStack = (adOf p).flowStack.pop ∧
      s'.flowLevel = (adOf p).flowLevel - 1 := by
    simp only [closers, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> subst ha
    · exact ⟨_, by simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]; rfl,
        .inl rfl, by simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
        by simp only [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]; split <;> omega⟩
    · exact ⟨_, by simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]; rfl,
        .inr rfl, by simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
        by simp only [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]; split <;> omega⟩
  rw [fs] at hs; rw [fl] at hl hz; rw [hN] at ht
  have hsz : s'.flowStack.size + 1 = s.flowStack.size := by rw [hs, Array.size_pop, ← hF.2]; omega
  have all : ∀ k, k < s.flowStack.size → Same (closeN (k + 1) s) (closeN k s') := fun k hk => by
    obtain ⟨C, c1, -, -, c4, c5⟩ := closeN_fields (k + 1) s
    obtain ⟨D, d1, d2, d3, d4, d5⟩ := closeN_fields k s'
    have e : (N ++ [t] ++ D).reverse.filter isReal = D.reverse ++ [t] := by
      have h1 : N.reverse.filter isReal = [] := List.filter_eq_nil_iff.2 fun u hu => by simp [hNr u (List.mem_reverse.1 hu)]
      have h2 : D.reverse.filter isReal = D.reverse := List.filter_eq_self.2 fun u hu => by
        rcases d3 u (List.mem_reverse.1 hu) with e | e <;> simp [isReal, e]
      have h3 : isReal t = true := by rcases hv with e | e <;> simp [isReal, e]
      simp [List.filter_append, h1, h2, h3]
    refine same_split (P := s.tokens.toList) (e := k + 1) c1 (by rw [d1, ht, List.append_assoc, List.append_assoc])
      (real_of_flow hF (by omega)) (target_closed k s) ?_ (by rw [c5, d5, hl]; omega) ?_
    · refine target_closers (E := N ++ ([t] ++ D)) (by rw [d1, ht, List.append_assoc, List.append_assoc]) ?_ ?_
      · rw [← List.append_assoc, e]; simp [d2]
      · rw [← List.append_assoc, e]; intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact d3 u (List.mem_reverse.1 hu)
        · rw [List.mem_singleton.1 hu]; exact hv
    · apply Array.toList_inj.1
      rw [c4, d4, hs]
      simp only [Array.toList_pop, Array.size_pop, List.dropLast_eq_take, List.take_take, Array.length_toList]
      congr 1; omega
  exact ⟨hsz, all 0 (by omega), fun k hk => all (k + 1) (by omega)⟩

/-! ## A4 the seed -/
lemma opens_seed (i : String) : Opens i (scanSeed i) := by
  intro k hk
  have h := (L4YAML.Proofs.FlowReplay.flowInv_of_prefix (input := i) .seed).1.1
  obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
  have hz : (scanSeed i).flowStack.toList = [] := by
    simpa [L4YAML.Proofs.FlowReplay.flowReplay, ht, hv, L4YAML.Proofs.FlowReplay.flowStep] using h
  rw [← Array.length_toList, hz] at hk
  cases hk

/-! ## The two named premises of this item (the opener's own start; nothing at a closer but the carried fact) -/

/-- **The opener's start** (the second item, on `open_rest`). -/
def OpenStart : Prop := ∀ a ∈ openers, ∀ (i : String) (s s' p : ScannerState) (c : Char),
  (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s → scanNextToken s = .ok (some s') →
  scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  ∃ s₀, rewind i (closeTop s') = some s₀ ∧ Cursor i s₀

/-! ## Glue -/

lemma opens_keep (hT : KeepTokens) {a : Arm} (ho : a ∉ openers) (hc : a ∉ closers) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hK : KeyIn s) (hP : Opens i s) :
    Opens i s' := by
  obtain ⟨hz, hs⟩ := same_keep hT ho hc path h hpre ha hK
  intro k hk
  exact start_congr (hs k (hz ▸ hk)) (hP k (hz ▸ hk))

lemma opens_open (hOp : OpenStart) {a : Arm} (ho : a ∈ openers) {i : String} {s s' p : ScannerState} {c : Char}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (hO : Owed i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hP : Opens i s) : Opens i s' := by
  obtain ⟨hz, hs⟩ := same_open ho path h hpre ha
  intro k hk
  cases k with
  | zero => exact hOp a ho i s s' p c m path hO h hpre ha
  | succ k => exact start_congr (hs k (by omega)) (hP k (by omega))

lemma opens_pop {a : Arm} (hc : a ∈ closers) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hP : Opens i s) : Opens i s' := by
  obtain ⟨hz, -, hs⟩ := same_close hc path h hpre ha
  intro k hk
  exact start_congr (hs k hk) (hP (k + 1) (by omega))

/-- **The two open `start` leaves on the carried fact**: the start behind a closer is the innermost start. -/
lemma close_start {a : Arm} (hc : a ∈ closers) {i : String} {s s' p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hP : Opens i s) :
    Field.start.Holds i s' := by
  obtain ⟨hz, h0, -⟩ := same_close hc path h hpre ha
  intro _
  exact start_congr h0 (hP 0 (by omega))

lemma opens_step (hT : KeepTokens) (hOp : OpenStart) {i : String} {s s' p : ScannerState} {c : Char} {a : Arm}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (hO : Owed i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hK : KeyIn s) (hP : Opens i s) :
    Opens i s' := by
  by_cases ho : a ∈ openers
  · exact opens_open hOp ho m path hO h hpre ha hP
  · by_cases hc : a ∈ closers
    · exact opens_pop hc path h hpre ha hP
    · exact opens_keep hT ho hc path h hpre ha hK hP

/-- **`Owed` along a scan, jointly with the carried fact**: the open leaves but the two close `start` cases. -/
lemma owedAlong_of_carried (hS : OwedSeed) (hK : KeyInAlong) (hT : KeepTokens) (hOp : OpenStart)
    (L : ∀ f a, payment f a = .open → (f, a) ∉ fromHere → Leaf f a) :
    ∀ i s, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s ∧ Opens i s := fun i s m path => by
  induction path with
  | seed => exact ⟨hS i m, opens_seed i⟩
  | step q h ih =>
    obtain ⟨hO, hP⟩ := ih
    obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
    have leaf : ∀ f, f ≠ .start ∨ a ∉ closers → Field.Holds f i _ := fun f hne => by
      by_cases hp : payment f a = .open
      · refine L f a hp ?_ i _ _ p c m q hO h hpre ha
        rcases hne with hne | hne
        · cases f <;> first | exact absurd rfl hne | (cases a <;> decide)
        · cases a <;> first | exact absurd (by decide) hne | (cases f <;> decide)
      · exact leaf_of_paid f a hp i _ _ p c m q hO h hpre ha
    refine ⟨⟨leaf .indents (.inl (by decide)), leaf .flow (.inl (by decide)), leaf .here (.inl (by decide)), ?_⟩,
      opens_step hT hOp m q hO h hpre ha (hK _ _ q) hP⟩
    by_cases hc : a ∈ closers
    · exact close_start hc q h hpre ha hP
    · exact leaf .start (.inr hc)

-- Axiom guard on every proved side: the standard three only, checked name by name.
open Lean Elab Command in
run_cmd do
  for n in [``start_congr, ``closeN_fields, ``afterNode_closers, ``target_closers, ``target_closed,
      ``afterNode_walk, ``node_in, ``afterNode_lt, ``same_split, ``real_of_flow, ``front, ``closer_level,
      ``walk_br, ``walk_mono, ``first_real, ``same_keep, ``same_open, ``same_close, ``opens_seed,
      ``opens_keep, ``opens_open, ``opens_pop, ``close_start, ``opens_step] do
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "{n}: axioms {ax}"

-- The joint induction: no `sorryAx`; the standard three and `native_decide` call sites inherited through
-- `leaf_of_paid`.
open Lean Elab Command in
run_cmd do
  let ax ← liftCoreM (collectAxioms ``owedAlong_of_carried)
  unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
      (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
    throwError "owedAlong_of_carried: axioms {ax}"

end L4YAML.Tests.Guards.OpensCarrier
