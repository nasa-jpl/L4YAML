/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedAliasStep
public import Tests.Guards.Proofs.OwedHereInd

@[expose] public section

namespace L4YAML.Tests.Guards.HereBlockPrice
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Tests.Guards.OwedHere (ic IndTail)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- The levels below the one a `-` (`d`) or a block `?` at column `k` stands in: those in front no wider than `k`, a
sequence at `k` dropped, and a mapping at `k` dropped at a `?`. -/
def below (d : Bool) (k : Nat) (ls : List FrameLevel) : List FrameLevel :=
  let c := match cutLevels k ls with
    | l :: r => if l.isSeq && l.width == k then r else l :: r
    | [] => []
  if d then c else match c with
    | l :: r => if !l.isSeq && l.width == k then r else l :: r
    | [] => []

def indArm (d : Bool) : Arm := if d then .blockEntry else .key

/-- **The fact left at `here × blockEntry` (`d = true`) and at the block side of `here × key` (`d = false`)**: where the
cursor relation holds in front of the step, the indicator's node, its collection's other entries, the levels below
and the rest of the stream read the input from behind the indicator. -/
def IndRead (d : Bool) : Prop := ∀ i s s' p, (∃ ev, TraceOf i ev) → ScanPrefix i s → s.flowLevel = 0 → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, ic d)) → (indArm d).At p (ic d) s' →
  ∃ fin ev, TSeq (TBlockIndented p.col (if d then .blockIn else .blockOut)) (TSeq (TSeq (IndTail d p.col)
    (Tails i s (below d p.col (levelsOf s)))) Rest) (surf i s') fin ev ∧ fin.chars = []

lemma tails_congr {i : String} {s s' : ScannerState} : ∀ {ls : List FrameLevel},
    (∀ l ∈ ls, l.isSeq = false → explicitOpen i s' l.width = explicitOpen i s l.width) → Tails i s' ls = Tails i s ls
  | [], _ => rfl
  | l :: ls, h => by
    have h1 : LevelTail i s' l = LevelTail i s l := by
      unfold LevelTail; cases hl : l.isSeq
      · simp [h l (by simp) hl]
      · rfl
    have h2 : Tails i s' ls = Tails i s ls := tails_congr fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [Tails, h1, h2]

/-- The levels behind the step. -/
lemma ind_levels {d : Bool} {s p s' : ScannerState} (hb : ScanBundle s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, ic d))) (hc : IndicatorStep p s' (ic d)) :
    levelsOf s' = ⟨p.col, d, false⟩ :: below d p.col (levelsOf s) := by
  have hdq : ic d = '-' ∨ ic d = '?' := by cases d <;> simp [ic]
  have hbd : (ic d == '-') = d := by cases d <;> rfl
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre, hf]; rfl
  have hL : levelsOf p = cutLevels p.col (levelsOf s) := (levelsPre_step hb hpre).trans (by rw [ite_eq_left hf])
  have hbp := L4YAML.Proofs.IndentStackBase.preprocess_base hpre hb.base
  have hmp := L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hb.mono
  unfold below; rw [← hL]
  by_cases hr : p.currentIndent < (p.col : Int)
  · have h1 := levelsOf_open_of_right hpre hc hdq hnf hb.base hb.mono hr
    have h2 : levelsOf p = levelsOf s := levelsOf_congr (by
      rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent
        (h_nb := L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (hc.not_boundary hpre)) hpre with h | h
      · exact h
      · omega) fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hpre
    rw [h1, hbd, ← h2]
    cases hl : levelsOf p with
    | nil => cases d <;> rfl
    | cons l r =>
      have hw : l.width ≠ p.col := by have := levelsOf_head_width hbp hmp hl; omega
      cases d <;> simp [hw]
  · cases hl : levelsOf p with
    | nil =>
      have h0 := levelsOf_eq_nil_iff.mp hl
      have : p.currentIndent = -1 := by
        have hsz := hbp.size_pos
        have h1 : p.indents.size = 1 := by have := congrArg List.length h0; simp at this; omega
        unfold L4YAML.Proofs.IndentStackBase.SentinelBase at hbp
        unfold ScannerState.currentIndent
        rw [Array.back?_eq_getElem?, h1, hbp]
      omega
    | cons l r =>
      have hw : l.width = p.col := by
        have h1 := levelsOf_head_width hbp hmp hl
        have h2 : decide (p.col < l.width) = false := by
          have := List.head?_dropWhile_not (fun x : FrameLevel => decide (p.col < x.width)) (levelsOf s)
          unfold cutLevels at hL
          rw [← hL, hl] at this; simpa using this
        have h3 : l.width ≤ p.col := by simpa using h2
        omega
      obtain ⟨e, hsz, hback, hhd⟩ := levelsOf_head hl
      obtain ⟨top, rest, hrev, hback', -⟩ := stack_split hmp hsz
      obtain rfl : e = top := by rw [hback] at hback'; exact Option.some.inj hback'
      have hfr : levelsOf p = frameOf p.tokens e ++ rest.flatMap (frameOf p.tokens) := by
        unfold levelsOf; rw [hrev]; rfl
      cases d
      · have hs := L4YAML.Proofs.StreamAccum.seqTop_refuted_at_question hc.2 (by split <;> exact hnf)
        rw [L4YAML.Proofs.StreamAccum.atSequenceIndent_disp] at hs
        have hw' := levelsOf_head_width hbp hmp hl
        obtain ⟨e', he', hes⟩ := L4YAML.Proofs.StreamAccum.mapTop_of_atSequenceIndent_false hbp (by omega) hs
        obtain rfl : e = e' := by rw [hback] at he'; exact Option.some.inj he'
        have hoe : FrameLevel.ofEntry e = ⟨e.column.toNat, false, false⟩ := by simp [FrameLevel.ofEntry, hes]
        rcases frameOf_cases p.tokens e with h | h <;> rw [h, hoe] at hfr hhd <;>
          simp only [List.head?_cons, Option.some.injEq] at hhd <;> subst hhd <;>
          simp only at hw <;> rw [hw] at hfr
        · have := levelsOf_stayTop hc hdq hnf (by omega) hbp hmp (.inr ⟨rfl, hfr⟩)
          rw [this, ← hl, hfr]; simp [ic]
        · have := levelsOf_stayTop hc hdq hnf (by omega) hbp hmp (.inl hfr)
          rw [this, ← hl, hfr]; simp [ic]
      · have hp : l.pend = false := by
          rcases frameOf_cases p.tokens e with h | h <;> rw [h] at hhd <;> cases hhd <;> rfl
        obtain ⟨w, q, z⟩ := l
        simp only at hw hp; subst hw hp
        cases q
        · rw [levelsOf_dash_at_map hc hnf (by omega) hmp hl, hl]; simp
        · rw [levelsOf_stayTop hc hdq hnf (by omega) hbp hmp (.inl hl)]; simp [ic]

/-- What the step pushes: block ends, placeholders and at most the collection's start, then the indicator's token. -/
lemma ind_tokens {d : Bool} {s p s' : ScannerState} (hpre : scanNextToken_preprocess s = .ok (some (p, ic d)))
    (hf : p.inFlow = false) (ha : (indArm d).At p (ic d) s') :
    ∃ (N : List PT) (v : PT), s'.tokens.toList = s.tokens.toList ++ N ++ [v] ∧
      v.val = (if d then .blockEntry else .key) ∧ v.pos.col = p.col ∧ v.pos.offset = p.offset ∧ s.offset ≤ p.offset ∧
      ∀ t ∈ N, t.val ≠ .key ∧ t.val ≠ .value ∧ s.offset ≤ t.pos.offset := by
  let q : ScannerState := if d then pushSequenceIndent (adOf p) (adOf p).col else pushMappingIndent (adOf p) (adOf p).col
  have hfa : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hq : (q.tokens = (adOf p).tokens ∨ ∃ t, (t = .blockSequenceStart ∨ t = .blockMappingStart) ∧
      q.tokens = (adOf p).tokens.push ⟨(adOf p).currentPos, t, (adOf p).currentPos⟩) ∧ q.currentPos = (adOf p).currentPos := by
    cases d <;> simp only [q, Bool.false_eq_true, ↓reduceIte, pushSequenceIndent, pushMappingIndent] <;> split
    · exact ⟨.inr ⟨_, .inr rfl, rfl⟩, rfl⟩
    · exact ⟨.inl rfl, rfl⟩
    · exact ⟨.inr ⟨_, .inl rfl, rfl⟩, rfl⟩
    · exact ⟨.inl rfl, rfl⟩
  have hs' : s'.tokens = q.tokens.push ⟨q.currentPos, if d then .blockEntry else .key, q.currentPos⟩ := by
    cases d
    · have := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ ha.2; rw [this]; simp [hfa, q, ScannerState.emit]
    · have := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ ha.2; rw [this]; simp [hfa, q, ScannerState.emit]
  obtain ⟨N, v, hl, -, -, hN⟩ := content_added (tv := .streamEnd) (s' := (adOf p).emit .streamEnd) hpre rfl
  have hl' : (adOf p).tokens.toList = s.tokens.toList ++ N := by
    have : (adOf p).tokens.toList ++ [⟨(adOf p).currentPos, .streamEnd, (adOf p).currentPos⟩] = s.tokens.toList ++ N ++ [v] := by rw [← hl]; simp [ScannerState.emit]
    exact (List.append_inj' this rfl).1
  have hpo : (adOf p).currentPos.offset = p.offset ∧ (adOf p).currentPos.col = p.col := by unfold adOf; split <;> exact ⟨rfl, rfl⟩
  have hge := L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge s _ _ hpre
  have hN' : ∀ t ∈ N, t.val ≠ .key ∧ t.val ≠ .value ∧ s.offset ≤ t.pos.offset := fun t ht =>
    ⟨by rcases (hN t ht).1 with h | h <;> rw [h] <;> nofun, by rcases (hN t ht).1 with h | h <;> rw [h] <;> nofun, (hN t ht).2⟩
  rw [hq.2] at hs'
  have hpt : ∀ t : YamlToken, ({ pos := (adOf p).currentPos, val := t } : PT).pos.offset = p.offset := fun _ => hpo.1
  rcases hq.1 with h | ⟨t, ht, h⟩
  · exact ⟨N, _, by rw [hs', h]; simp [hl']; rfl, rfl, hpo.2, hpo.1, hge, hN'⟩
  · refine ⟨N ++ [⟨(adOf p).currentPos, t, (adOf p).currentPos⟩], ⟨(adOf p).currentPos, if d then .blockEntry else .key, (adOf p).currentPos⟩,
      by rw [hs', h]; simp [hl'], rfl, hpo.2, hpo.1, hge, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hN' x hx
    · simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by rcases ht with rfl | rfl <;> nofun, by rcases ht with rfl | rfl <;> nofun, by rw [hpo.1]; exact hge⟩

/-- The mapping levels below a `?` are narrower than its column. -/
lemma below_lt {s' : ScannerState} {k : Nat} {ls : List FrameLevel} (hb : L4YAML.Proofs.IndentStackBase.SentinelBase s')
    (hm : L4YAML.Proofs.IndentStackMono.Mono s') (h : levelsOf s' = ⟨k, false, false⟩ :: ls) : ∀ l ∈ ls, l.width < k := by
  have hw := levelsOf_head_width hb hm h
  obtain ⟨e, hsz, hback, hhd⟩ := levelsOf_head h
  obtain ⟨top, rest, hrev, hback', hr⟩ := stack_split hm hsz
  obtain rfl : e = top := by rw [hback] at hback'; exact Option.some.inj hback'
  have hfr : levelsOf s' = frameOf s'.tokens e ++ rest.flatMap (frameOf s'.tokens) := by
    unfold levelsOf; rw [hrev]; rfl
  have hls : ls = rest.flatMap (frameOf s'.tokens) := by
    rcases frameOf_cases s'.tokens e with h1 | h1 <;> rw [h1] at hhd hfr
    · cases hhd
    · rw [h] at hfr; exact (List.cons.inj hfr).2
  intro l hl
  rw [hls, List.mem_flatMap] at hl
  obtain ⟨e', he', hl⟩ := hl
  obtain ⟨⟨j, hj, hje, hj0⟩, hlt⟩ := hr e' he'
  have hpos : (-1 : Int) < e'.column := by
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h0 : ∀ m (hm' : m + 1 < s'.indents.size), (-1 : Int) < (s'.indents[m + 1]).column := by
      intro m
      induction m with
      | zero =>
        intro hm'; have := hm 0 hm'
        have h2 : s'.indents[0] = { column := -1, isSequence := false } := by
          unfold L4YAML.Proofs.IndentStackBase.SentinelBase at hb
          rw [Array.getElem?_eq_getElem (by omega)] at hb; exact Option.some.inj hb
        rw [h2] at this; exact this
      | succ m ih => intro hm'; exact Int.lt_trans (ih (by omega)) (hm (m + 1) hm')
    rw [← hje]; exact h0 j (by omega)
  have hlw : l.width = e'.column.toNat := by
    rcases frameOf_cases s'.tokens e' with h1 | h1 <;> rw [h1] at hl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    · rcases hl with rfl | rfl <;> rfl
    · subst hl; rfl
  simp only at hw; omega

/-- `explicitOpen_append` with the `?` pushed at another column. -/
lemma explicitOpen_skip (i : String) {s s' : ScannerState} {M : List PT} (w : Nat)
    (h : s'.tokens.toList.reverse = M ++ s.tokens.toList.reverse) (hne : M ≠ [])
    (hM : ∀ t ∈ M, ¬ (t.val = .key ∧ t.pos.col = w) ∧ t.val ≠ .value)
    (hk : ∀ k ∈ s.tokens.toList.reverse.head?, k.val = .key → ∀ t ∈ M, t.pos.offset ≠ k.pos.offset) :
    explicitOpen i s' w = explicitOpen i s w := by
  -- the pushed tokens with their `?` renamed: neither side's scan tells them apart
  let r : PT → PT := fun t => if t.val = .key then ⟨t.pos, .blockEnd, t.endPos⟩ else t
  let s'' : ScannerState := { s' with tokens := (s.tokens.toList ++ (M.map r).reverse).toArray }
  have hr : ∀ t, (r t).pos = t.pos := fun t => by simp only [r]; split <;> rfl
  have h1 : explicitOpen i s'' w = explicitOpen i s w := explicitOpen_append i w (M := M.map r) (by simp [s'']) (by simpa using hne)
    (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      simp only [r]; split
      · exact ⟨nofun, nofun⟩
      · exact ⟨‹_›, (hM x hx).2⟩)
    (fun k hk' hkk t ht => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; rw [hr]; exact hk k hk' hkk x hx)
  rw [← h1]
  have ht : ∀ (M R : List PT), (∀ t ∈ M, ¬ (t.val = .key ∧ t.pos.col = w)) →
      (M ++ R).takeWhile (fun t => !(t.val == .key && t.pos.col == w)) =
        M ++ R.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) := by
    intro M R hM; exact List.takeWhile_append_of_pos fun t ht => by have := hM t ht; simpa [Classical.or_iff_not_imp_left] using this
  have hM' : ∀ t ∈ M.map r, ¬ (t.val = .key ∧ t.pos.col = w) := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht; simp only [r]; split
    · exact fun h => nomatch h.1
    · exact (hM x hx).1
  have hrv : s''.tokens.toList.reverse = M.map r ++ s.tokens.toList.reverse := by simp [s'']
  unfold explicitOpen explicitKey
  simp only [h, hrv, ht _ _ fun t ht => (hM t ht).1, ht _ _ hM', List.length_append, List.length_map, List.any_append]
  have hv1 : M.any (fun t => t.val == .value && t.pos.col == w) = false := by
    simp only [List.any_eq_false]; intro t ht; simp [(hM t ht).2]
  have hv2 : (M.map r).any (fun t => t.val == .value && t.pos.col == w) = false := by
    simp only [List.any_eq_false]; intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    simp only [r]; split
    · simp
    · simp [(hM x hx).2]
  rw [hv1, hv2]
  simp only [List.drop_append, List.length_map, List.getLast?_append, List.getLast?_map]
  congr 2
  generalize List.takeWhile _ s.tokens.toList.reverse = A
  have d1 : List.drop (M.length + A.length) M = [] := List.drop_eq_nil_of_le (by omega)
  have d2 : List.drop (M.length + A.length) (M.map r) = [] := List.drop_eq_nil_of_le (by simp)
  rw [d1, d2]
  cases A.getLast? <;> cases M.getLast? <;> simp [hr]

/-- A step whose last token is the indicator's was the block dispatcher's. -/
lemma ind_step {d : Bool} {s p s' : ScannerState} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, ic d)))
    (hlast : (L4YAML.Proofs.DirectiveRuns.vals s').getLast? = some (if d then .blockEntry else .key)) :
    IndicatorStep p s' (ic d) := by
  obtain ⟨p', c', hpre', hk⟩ := step_kind h
  rw [hpre] at hpre'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ ic d = c' := by simpa using hpre'
  rcases hk with ⟨hx, -⟩ | (⟨-, rfl⟩ | ⟨-, he⟩) | ⟨-, hfl⟩ | ⟨-, hb⟩ | ⟨-, -, -, -, hc⟩
  · cases d <;> cases hx
  · rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).1] at hlast; cases d <;> simp at hlast
  · rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p s' he).1] at hlast; cases d <;> simp at hlast
  · rcases StepFacts.flow_elim hfl with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases d <;> cases hx
  · exact hb
  · replace hc : scanNextToken_dispatchContent (adOf p) (ic d) = .ok s' := hc
    obtain ⟨t, ht, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hc (by cases d <;> decide) (by cases d <;> decide)
    simp only [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, hn, Array.toList_push, List.map_append,
      List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hlast
    subst hlast; cases d <;> cases ht

/-- **The leaf outside flow, on its one fact.** -/
lemma ind_block {d : Bool} (R : IndRead d) {i : String} {s s' p : ScannerState} {c : Char} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hf : s.flowLevel = 0) (hC : Cursor i s) (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : (indArm d).At p c s') : Cursor i s' := by
  obtain rfl : c = ic d := by cases d <;> exact ha.1
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre, hf]; rfl
  obtain ⟨N, v, hl, hv, hvc, hvo, hpo, hN⟩ := ind_tokens hpre hnf ha
  have hind := ind_step h hpre (by simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, hl, hv])
  have hbs := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix (path.step h)
  have hL := ind_levels (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path) hf hpre hind
  have hf' : s'.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hind.2]
    split <;> simpa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre] using hf
  have hvp : v.val.isNodeProperty = false ∧ v.val ≠ .placeholder ∧ isDirective v.val = false := by rw [hv]; cases d <;> exact ⟨rfl, nofun, rfl⟩
  have hp' : propsOf s' = [] := by simp [propsOf, hl, hvp.1, hvp.2.1]
  have hpk : parkOf s' = if d then .blockEntry else .key := by
    simp only [parkOf, hp', hl, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases d <;> simp_all [isDirective]
  have hoff : ∀ k ∈ s.tokens.toList.reverse.head?, k.val = .key → ∀ t ∈ v :: N.reverse, t.pos.offset ≠ k.pos.offset := by
    intro k hk hkk t ht
    obtain ⟨L, hL⟩ : ∃ L, s.tokens.toList = L ++ [k] := by
      rw [List.head?_reverse] at hk; exact List.getLast?_eq_some_iff.mp hk
    have ho := (offset_behind_indicator path hL (wd := 1) (by rw [hkk]; rfl)).1
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := (hN t (List.mem_reverse.mp ht)).2.2; omega
  have hE : ∀ l ∈ below d p.col (levelsOf s), l.isSeq = false → explicitOpen i s' l.width = explicitOpen i s l.width := by
    intro l hl' _
    refine explicitOpen_skip i l.width (M := v :: N.reverse) (by simp [hl]) (by simp) (fun t ht => ?_) hoff
    rcases List.mem_cons.mp ht with rfl | ht
    · cases d
      · exact ⟨fun hx => by have := below_lt hbs.base hbs.mono hL l hl'; omega, by rw [hv]; nofun⟩
      · exact ⟨fun hx => (by rw [hv] at hx; exact nomatch hx.1), by rw [hv]; nofun⟩
    · have := hN t (List.mem_reverse.mp ht); exact ⟨fun hx => this.1 hx.1, this.2.1⟩
  have htw : topWidth s' = p.col := by simp [topWidth, hL]
  obtain ⟨fin, ev, hr, hfin⟩ := R i s s' p m path hf hC h hpre ha
  refine ⟨fin, ev, ?_, hfin⟩
  have hH : OwedStatement.Head i s' = TBlockIndented p.col (if d then .blockIn else .blockOut) := by
    unfold OwedStatement.Head BlockHead OwedStatement.Node; simp only [hf', hp', hpk, htw, List.isEmpty_nil, ↓reduceIte]; cases d <;> simp
  have hT : Tails i s' (levelsOf s') = TSeq (IndTail d p.col) (Tails i s (below d p.col (levelsOf s))) := by
    rw [hL]; show TSeq (LevelTail i s' _) (Tails i s' _) = _
    rw [tails_congr hE]; congr 1
    unfold LevelTail IndTail
    cases d
    · have : explicitOpen i s' p.col = true := by
        have hch : charAt i v.pos.offset = some '?' := by
          obtain ⟨sp, hcorr⟩ := corr_of_prefix path
          obtain ⟨-, -, sp_prep, -, -, -, hcp, -⟩ :=
            L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p _ hcorr hpre
          obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars p sp_prep _ hcp
            (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre)
          have := L4YAML.Tests.Guards.OwedHere.surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans
            (L4YAML.Tests.Guards.OwedHere.input_of_prefix path)) hcp
          have h2 : dropBytes i.toList p.offset = sp_prep.chars := congrArg SurfPos.chars this
          unfold charAt; rw [hvo, h2, hr]; rfl
        simp [explicitOpen, explicitKey, hl, hv, hvc, hch]
      simp [this]
    · simp
  rw [hH, hT]; exact hr

/-- **`here × blockEntry` on its one fact**: a `-` is not dispatched inside flow. -/
lemma leaf_blockEntry (R : IndRead true) : Leaf .here .blockEntry := by
  intro i s s' p c m path hO h hpre ha
  by_cases hf : s.flowLevel = 0
  · exact ind_block R m path hf hO.here h hpre ha
  · have hnf : p.inFlow = true := by
      unfold ScannerState.inFlow; rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre]; simp; omega
    obtain rfl : c = ic true := ha.1
    have hd := (ind_step (d := true) h hpre (by
      simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks,
        L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ ha.2, ScannerState.emit])).2
    have hfa : (adOf p).inFlow = true := by unfold adOf; split <;> exact hnf
    change scanNextToken_dispatchBlockIndicators (adOf p) '-' = _ at hd
    simp [scanNextToken_dispatchBlockIndicators, hfa, pure, Except.pure] at hd

/-- **`here × key` on its block fact and its flow part** (item 978's). -/
lemma leaf_key (R : IndRead false) (F : ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → s.flowLevel ≠ 0 → Owed i s →
    scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.key.At p c s' → Cursor i s') :
    Leaf .here .key := by
  intro i s s' p c m path hO h hpre ha
  by_cases hf : s.flowLevel = 0
  · exact ind_block R m path hf hO.here h hpre ha
  · exact F i s s' p c m path hf hO h hpre ha

/-! ## The two arms that end at a finished node -/

def blank (i : String) (s : ScannerState) : Bool := (charBefore i s.offset).any fun c => c == ' ' || c == '\t'

/-- **The fact left at `here × blockScalar`**: where the cursor relation holds in front, the comments behind the
scalar, the tails of the levels no wider than its column and the rest of the stream read the input from the scalar's
end. -/
def ScalarRead : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → s.flowLevel = 0 → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.blockScalar.At p c s' →
  ∃ fin ev, TSeq (Done (blank i s')) (TSeq (Tails i s (cutLevels p.col (levelsOf s))) Rest) (surf i s') fin ev ∧
    fin.chars = []

/-- **The fact left at the block side of `here × seqEnd` (`a = .seqEnd`) and `here × mapEnd`**: behind the bracket that
leaves flow, comments, or the `:` of the key saved there and its value; then the levels' tails and the rest. -/
def CloseRead (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → s'.flowLevel = 0 → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  ∃ fin ev, TSeq (TAlt (Done (blank i s')) (Guard (keyOk s' = true) (ColonVal s'.simpleKey.pos.col)))
    (TSeq (Tails i s (levelsOf s)) Rest) (surf i s') fin ev ∧ fin.chars = []

/-- Behind a finished node's token outside flow the relation is the comments or the saved key's `:`, and the tails. -/
lemma finished_block {i : String} {s s' p : ScannerState} {c : Char} {tv : YamlToken} {L : List FrameLevel}
    (path : ScanPrefix i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (htok : s'.tokens = (adOf p).tokens.push ⟨(adOf p).currentPos, tv, (adOf p).currentPos⟩) (hfin : finished tv = true)
    (hf' : s'.flowLevel = 0) (hL : levelsOf s' = L) (h : ∃ fin ev, TSeq (TAlt (Done (blank i s'))
      (Guard (keyOk s' = true) (ColonVal s'.simpleKey.pos.col))) (TSeq (Tails i s L) Rest) (surf i s') fin ev ∧
      fin.chars = []) : Cursor i s' := by
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre htok
  obtain ⟨hp', hpk'⟩ := park_finished (L := s.tokens.toList ++ N) hl (by rw [hv]; exact hfin)
  have hE : ∀ w, explicitOpen i s' w = explicitOpen i s w := fun w => by
    refine explicitOpen_append i w (M := v :: N.reverse) (by simp [hl]) (by simp) ?_ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [hv]; constructor <;> (rintro rfl; cases hfin)
      · rcases (hN t (List.mem_reverse.mp ht)).1 with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · intro k hk hkk t ht
      obtain ⟨L, hL⟩ : ∃ L, s.tokens.toList = L ++ [k] := by
        rw [List.head?_reverse] at hk; exact List.getLast?_eq_some_iff.mp hk
      have ho := (offset_behind_indicator path hL (wd := 1) (by rw [hkk]; rfl)).1
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · have := (hN t (List.mem_reverse.mp ht)).2; omega
  obtain ⟨fin, ev, hr, hx⟩ := h
  refine ⟨fin, ev, ?_, hx⟩
  have hH : OwedStatement.Head i s' = TAlt (Done (blank i s')) (Guard (keyOk s' = true) (ColonVal s'.simpleKey.pos.col)) := by
    unfold OwedStatement.Head BlockHead; simp only [hf', hp', hpk', ↓reduceIte]; rfl
  rw [hH, hL, tails_congr fun l _ _ => hE l.width]; exact hr

/-- **`here × blockScalar` on its one fact**: a block scalar is not dispatched inside flow. -/
lemma leaf_blockScalar (R : ScalarRead) : Leaf .here .blockScalar := by
  intro i s s' p c m path hO h hpre ha
  have hfp : p.flowLevel = s.flowLevel := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre
  have hfa : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hf : s.flowLevel = 0 := by
    apply Classical.byContradiction; intro hf
    have := L4YAML.Proofs.BlockScalarFlowGuard.dispatchContent_not_blockScalar_of_inFlow
      (by simp [ScannerState.inFlow]; omega) ha.2
    rcases ha.1 with h | h
    · exact this.1 h
    · exact this.2 h
  obtain ⟨t, ht, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push ha.2
    (by rcases ha.1 with rfl | rfl <;> decide) (by rcases ha.1 with rfl | rfl <;> decide)
  obtain ⟨fin, ev, hr, hx⟩ := R i s s' p c m path hf hO.here h hpre ha
  refine finished_block path hpre hn (by cases t <;> first | rfl | cases ht)
    (by rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ ha.2]; omega)
    (by rw [levels_content_of_prefix path hpre ha.2, ite_eq_left hf]) ⟨fin, ev, ?_, hx⟩
  cases hr; rename_i h1 h2; exact .mk _ _ _ _ _ (.left _ _ _ h1) h2

/-- A step whose last token is a closing bracket was taken inside flow. -/
lemma close_in_flow {s p s' : ScannerState} {c : Char} {tv : YamlToken} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (htok : s'.tokens = (adOf p).tokens.push ⟨(adOf p).currentPos, tv, (adOf p).currentPos⟩)
    (htv : tv = .flowSequenceEnd ∨ tv = .flowMappingEnd) : 1 ≤ s.flowLevel := by
  apply Classical.byContradiction; intro h0
  have hfa : (adOf p).flowLevel = p.flowLevel ∧ (adOf p).tokens = p.tokens := by unfold adOf; split <;> exact ⟨rfl, rfl⟩
  have hf0 : (adOf p).flowLevel = 0 := by
    rw [hfa.1, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre]; omega
  have hvals : L4YAML.Proofs.DirectiveRuns.vals s' = L4YAML.Proofs.DirectiveRuns.vals p ++ [tv] := by
    simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, htok, hfa.2]
  have no : ∀ {a : Arm} {v : YamlToken}, a.At p c s' → a.last = some v → v = tv := fun ha hl => by
    obtain ⟨l, hl'⟩ := arm_last ha hl
    rw [hvals] at hl'; simpa using (List.append_inj' hl' rfl).2.symm
  obtain ⟨p', c', hpre', hk⟩ := step_kind h
  rw [hpre] at hpre'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ c = c' := by simpa using hpre'
  rcases hk with ⟨-, -, -, hd⟩ | (⟨-, rfl⟩ | ⟨-, he⟩) | ⟨-, hfl⟩ | ⟨-, hb⟩ | ⟨-, -, -, -, hc⟩
  · rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' hd).1 with h1 | ⟨t, h1, ht⟩ <;> rw [hvals] at h1
    · simpa using congrArg List.length h1
    · obtain rfl : tv = t := by simpa using h1
      rcases htv with rfl | rfl <;> cases ht
  · rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).1] at hvals
    obtain rfl : YamlToken.documentStart = tv := by simpa using (List.append_inj' hvals rfl).2
    simp at htv
  · rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p s' he).1] at hvals
    obtain rfl : YamlToken.documentEnd = tv := by simpa using (List.append_inj' hvals rfl).2
    simp at htv
  · have hbr := flow_dispatch_bracket hfl hf0
    rcases StepFacts.flow_elim hfl with ⟨hx, h1⟩ | ⟨hx, h1⟩ | ⟨hx, h1⟩ | ⟨hx, h1⟩ | ⟨hx, h1⟩
    · have := no (a := .seqStart) h1 rfl; subst this; simp at htv
    · subst hx; simp at hbr
    · have := no (a := .mapStart) h1 rfl; subst this; simp at htv
    · subst hx; simp at hbr
    · subst hx; simp at hbr
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb.2 with h1 | h1 | h1
    · have := no (a := .blockEntry) h1 rfl; subst this; simp at htv
    · have := no (a := .key) h1 rfl; subst this; simp at htv
    · have := no (a := .value) h1 rfl; subst this; simp at htv
  · replace hc : scanNextToken_dispatchContent (adOf p) c = .ok s' := hc
    obtain ⟨t, ht, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
    rw [htok] at hn
    obtain rfl : tv = t := by have := congrArg Array.toList hn; simpa using this
    rcases htv with rfl | rfl <;> rcases ht with ht | ht <;> cases ht

/-- **The block side of a closer's leaf on its one fact.** -/
lemma close_block {a : Arm} (hae : a = .seqEnd ∨ a = .mapEnd) (R : CloseRead a) {i : String} {s s' p : ScannerState}
    {c : Char} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (hf' : s'.flowLevel = 0) (hC : Cursor i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') :
    Cursor i s' := by
  obtain ⟨tv, htok, htv⟩ : ∃ tv, s'.tokens = (adOf p).tokens.push ⟨(adOf p).currentPos, tv, (adOf p).currentPos⟩ ∧
      (tv = .flowSequenceEnd ∨ tv = .flowMappingEnd) := by
    rcases hae with rfl | rfl
    · exact ⟨_, by rw [show s' = _ from ha]; exact L4YAML.Proofs.StreamAccum.scanFlowSequenceEnd_tokens _, .inl rfl⟩
    · exact ⟨_, by rw [show s' = _ from ha]; exact L4YAML.Proofs.StreamAccum.scanFlowMappingEnd_tokens _, .inr rfl⟩
  have h1 := close_in_flow h hpre htok htv
  exact finished_block path hpre htok (by rcases htv with rfl | rfl <;> rfl) hf'
    (levelsOf_flow_step h h1 (walkKept_of_flow_step (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path) h h1))
    (R i s s' p c m path hf' hC h hpre ha)

end L4YAML.Tests.Guards.HereBlockPrice
