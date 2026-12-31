/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.OwedLeafPaid

/-!
# Item 1060 — the carried fact of the close family (`Opens`), and the shared `rewind` fact

Capstone: `parse_iff_grammar`, through `Owed.start` at the two close arms (`seqEnd`, `mapEnd`).  `Opens i s`: the
cursor relation at the start of every open flow collection, read on the state with that collection and the ones
inside it closed.  Here: what `rewind` reads off a closed state (`start_congr`, `target_closers`), the walk
through a run of tokens with no open opener (`afterNode_walk`, stated for `0 < d`: at `d = 0` a single plain token
refutes it), and `same_split`.  The frames and the joint induction are in `OpensFrames`.  Nothing is paid here.
-/

namespace L4YAML.Tests.Guards.OpensCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)


/-- the state with its innermost open flow collection closed -/
def closeTop (s : ScannerState) : ScannerState :=
  if s.flowStack.back?.getD true then scanFlowSequenceEnd s else scanFlowMappingEnd s

/-- closed `k` deep -/
def closeN : Nat → ScannerState → ScannerState
  | 0, s => s
  | k + 1, s => closeN k (closeTop s)

/-- **The carried fact**: the cursor relation at the start of every open flow collection. -/
def Opens (i : String) (s : ScannerState) : Prop :=
  ∀ k, k < s.flowStack.size → ∃ s₀, rewind i (closeN (k + 1) s) = some s₀ ∧ Cursor i s₀

def openers : List Arm := [.seqStart, .mapStart]
def closers : List Arm := [.seqEnd, .mapEnd]

/-- The depth behind a run of real tokens, last first; none once an opener of the run is unmatched. -/
def walk : List PT → Nat → Option Nat
  | [], d => some d
  | t :: r, d => match t.val with
    | .flowSequenceEnd | .flowMappingEnd => walk r (d + 1)
    | .flowSequenceStart | .flowMappingStart => if d ≤ 1 then none else walk r (d - 1)
    | _ => walk r d

/-- The real tokens from slot `j` on, last first. -/
def realFrom (s : ScannerState) (j : Nat) : List PT := ((s.tokens.toList.drop j).filter isReal).reverse

/-- **The saved keys stand inside their collections**: no opener from a saved key's slot on is open
but those opened above its level. -/
def KeyIn (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → walk (realFrom s s.simpleKey.tokenIndex) 1 ≠ none) ∧
  ∀ j k, s.simpleKeyStack.toList.reverse[j]? = some k → k.possible = true →
    walk (realFrom s k.tokenIndex) (j + 2) ≠ none

/-- **The one named premise of this item**: the saved keys stand inside their collections along a scan. -/
def KeyInAlong : Prop := ∀ (i : String) (s : ScannerState), ScanPrefix i s → KeyIn s

/-- Two states whose pending node has one start: the tokens in front, the node, the flow. -/
structure Same (a b : ScannerState) : Prop where
  cut : cutAt a.tokens.toList (target a) = cutAt b.tokens.toList (target b)
  node : (a.tokens.toList.drop (cutAt a.tokens.toList (target a)).length).find? isReal =
    (b.tokens.toList.drop (cutAt b.tokens.toList (target b)).length).find? isReal
  level : a.flowLevel = b.flowLevel
  stack : a.flowStack = b.flowStack
  pa : Pending a
  pb : Pending b

/-! ## A1 the shared `rewind` fact -/

/-- A1a: `rewind` reads the tokens in front of the node, the node and the flow. -/
lemma start_congr {i : String} {a b : ScannerState} (h : Same a b) :
    (∃ r, rewind i a = some r ∧ Cursor i r) → ∃ r, rewind i b = some r ∧ Cursor i r := by
  rintro ⟨r, hr, hc⟩
  have ha : ¬ target a = (realToks a).length := h.pa
  have hb : ¬ target b = (realToks b).length := h.pb
  rw [OwedStart.rewind_eq] at hr ⊢
  simp only [ha, hb, ↓reduceIte, ← h.cut] at hr ⊢
  cases hl : (cutAt a.tokens.toList (target a)).getLast? with
  | none => simp [hl] at hr
  | some last =>
    simp only [hl, Option.map_eq_some_iff] at hr ⊢
    obtain ⟨off, ho, rfl⟩ := hr
    have e : OwedStart.startOff b.tokens.toList (cutAt a.tokens.toList (target a)) last = some off := by
      rw [← ho]; unfold OwedStart.startOff; rw [h.node, h.cut]
    refine ⟨_, ⟨off, e, rfl⟩, ?_⟩
    have e2 : OwedStart.core (OwedStart.startAt i b (cutAt a.tokens.toList (target a)) off) =
        OwedStart.core (OwedStart.startAt i a (cutAt a.tokens.toList (target a)) off) :=
      OwedStart.core_eq rfl rfl rfl rfl h.level.symm h.stack.symm
    rw [OwedStart.cursor_of_head (OwedStart.head_core rfl), e2]
    exact (OwedStart.cursor_of_head (OwedStart.head_core rfl)).1 hc

/-- A1b: the closed state: closers appended, the flow popped. -/
lemma closeN_fields (n : Nat) (s : ScannerState) : ∃ C : List PT,
    (closeN n s).tokens.toList = s.tokens.toList ++ C ∧ C.length = n ∧
    (∀ t ∈ C, t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd) ∧
    (closeN n s).flowStack.toList = s.flowStack.toList.take (s.flowStack.size - n) ∧
    (closeN n s).flowLevel = s.flowLevel - n := by
  induction n generalizing s with
  | zero => exact ⟨[], by simp [closeN], rfl, by simp, by simp [closeN, ← Array.length_toList], rfl⟩
  | succ n ih =>
    obtain ⟨t, h1, h2, h3, h4⟩ : ∃ t : PT, (closeTop s).tokens.toList = s.tokens.toList ++ [t] ∧
        (t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd) ∧ (closeTop s).flowStack = s.flowStack.pop ∧
        (closeTop s).flowLevel = s.flowLevel - 1 := by
      unfold closeTop
      split
      · exact ⟨⟨s.currentPos, .flowSequenceEnd, s.currentPos⟩,
          by simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit],
          .inl rfl, by simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
          by simp only [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]; split <;> omega⟩
      · exact ⟨⟨s.currentPos, .flowMappingEnd, s.currentPos⟩,
          by simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit],
          .inr rfl, by simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack, ScannerState.emit],
          by simp only [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel, ScannerState.emit]; split <;> omega⟩
    obtain ⟨C, c1, c2, c3, c4, c5⟩ := ih (closeTop s)
    refine ⟨t :: C, by rw [closeN, c1, h1]; simp, by simp [c2], ?_, ?_, by rw [closeN, c5, h4]; omega⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact h2
      · exact c3 u hu
    · rw [closeN, c4, h3]
      simp only [Array.toList_pop, Array.size_pop, List.dropLast_eq_take, List.take_take, Array.length_toList]
      congr 1; omega

/-- A run of closers is walked through, each one level deeper. -/
lemma afterNode_closers (X : List PT) : ∀ (Y : List PT) (d : Nat),
    (∀ t ∈ Y, t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd) → afterNode (Y ++ X) d = afterNode X (d + Y.length)
  | [], d, _ => by simp
  | t :: r, d, h => by
    have ih := afterNode_closers X r (d + 1) fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.cons_append]; conv => lhs; unfold afterNode
    rcases h t List.mem_cons_self with e | e <;> simp only [e] <;>
      simp [ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- A1c: behind a run of closers the target is the tokens in front of the run's outermost collection, less its properties. -/
lemma target_closers {x : ScannerState} {P E : List PT} (hx : x.tokens.toList = P ++ E) {n : Nat}
    (hn : (E.reverse.filter isReal).length = n + 1)
    (hc : ∀ t ∈ E.reverse.filter isReal, t.val = .flowSequenceEnd ∨ t.val = .flowMappingEnd) :
    target x = ((afterNode (P.reverse.filter isReal) (n + 1)).dropWhile (·.val.isNodeProperty)).length := by
  have hr : realToks x = E.reverse.filter isReal ++ P.reverse.filter isReal := by simp [realToks, hx]
  obtain ⟨t, r, hC⟩ : ∃ t r, E.reverse.filter isReal = t :: r := by
    cases h : E.reverse.filter isReal with
    | nil => simp [h] at hn
    | cons t r => exact ⟨t, r, rfl⟩
  have hf : finished t.val = true := by
    rcases hc t (hC ▸ List.mem_cons_self) with e | e <;> simp [finished, e]
  unfold target
  simp only [hr]
  rw [show (((E.reverse.filter isReal ++ P.reverse.filter isReal).head?.map (finished ·.val)).getD false) = true by
    simp [hC, hf]]
  simp only [↓reduceIte]
  rw [afterNode_closers _ _ _ hc, hn, Nat.zero_add]

lemma target_closed (k : Nat) (s : ScannerState) :
    target (closeN (k + 1) s) = ((afterNode (realToks s) (k + 1)).dropWhile (·.val.isNodeProperty)).length := by
  obtain ⟨C, c1, c2, c3, -, -⟩ := closeN_fields (k + 1) s
  have e : C.reverse.filter isReal = C.reverse := List.filter_eq_self.2 fun t ht => by
    rcases c3 t (List.mem_reverse.1 ht) with e | e <;> simp [isReal, e]
  exact target_closers c1 (by simp [e, c2]) (by rw [e]; exact fun t ht => c3 t (List.mem_reverse.1 ht))

/-- A1d: a run of tokens with no open opener is walked through. -/
lemma afterNode_walk : ∀ (Y X : List PT) (d d' : Nat), 0 < d → walk Y d = some d' →
    afterNode (Y ++ X) d = afterNode X d'
  | [], X, d, d', _, h => by simp only [walk, Option.some.injEq] at h; simp [h]
  | t :: r, X, d, d', hd, h => by
    rw [List.cons_append]; conv => lhs; unfold afterNode
    unfold walk at h
    cases hv : t.val <;> simp only [hv] at h ⊢
    all_goals first
      | (split at h
         · cases h
         · have e : ¬ ((d - 1 == 0) = true) := by simp; omega
           simp only [e]; exact afterNode_walk r X (d - 1) d' (by omega) h)
      | (have e : ¬ ((d + 1 == 0) = true) := by simp
         simp only [e]; exact afterNode_walk r X (d + 1) d' (by omega) h)
      | (have e : ¬ ((d == 0) = true) := by simp; omega
         simp only [e]; exact afterNode_walk r X d d' hd h)

/-- A real token stands behind a cut short of the real tokens. -/
lemma node_in : ∀ (P : List PT) (T : Nat), T < (P.filter isReal).length →
    ((P.drop (cutAt P T).length).find? isReal).isSome = true
  | [], T, h => by simp at h
  | t :: r, 0, h => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt h)
    have hm := List.mem_filter.1 hx
    simp only [cutAt, List.length_nil, List.drop_zero, List.find?_isSome]
    exact ⟨x, hm.1, hm.2⟩
  | t :: r, k + 1, h => by
    by_cases ht : isReal t = true
    · simpa [cutAt, ht] using node_in r k (by simpa [ht] using h)
    · simpa [cutAt, ht] using node_in r (k + 1) (by simpa [ht] using h)

lemma afterNode_lt : ∀ (l : List PT) (d : Nat), l ≠ [] → (afterNode l d).length < l.length
  | [], _, h => absurd rfl h
  | t :: r, d, _ => by
    unfold afterNode; dsimp only
    split <;> first
      | exact Nat.lt_succ_of_le (OwedStart.afterNode_length r _)
      | (split <;> first | exact Nat.lt_succ_of_le (OwedStart.afterNode_length r _) | simp)

/-- **Two states on one front**: the same tokens through a real one, the same target inside them, the same flow. -/
lemma same_split {a b : ScannerState} {P A B : List PT} {e : Nat}
    (ha : a.tokens.toList = P ++ A) (hb : b.tokens.toList = P ++ B) (hP : P.filter isReal ≠ [])
    (hta : target a = ((afterNode (P.reverse.filter isReal) e).dropWhile (·.val.isNodeProperty)).length)
    (htb : target b = ((afterNode (P.reverse.filter isReal) e).dropWhile (·.val.isNodeProperty)).length)
    (hl : a.flowLevel = b.flowLevel) (hs : a.flowStack = b.flowStack) : Same a b := by
  have hT : target a < (P.filter isReal).length := by
    have h1 := afterNode_lt (P.reverse.filter isReal) e (by simpa [List.filter_reverse] using hP)
    have h2 := (List.dropWhile_sublist (·.val.isNodeProperty) (l := afterNode (P.reverse.filter isReal) e)).length_le
    have h3 : (P.reverse.filter isReal).length = (P.filter isReal).length := by simp [List.filter_reverse]
    omega
  have cut : ∀ X : List PT, cutAt (P ++ X) (target a) = cutAt P (target a) ∧
      ((P ++ X).drop (cutAt P (target a)).length).find? isReal = (P.drop (cutAt P (target a)).length).find? isReal ∧
      target a ≠ ((P ++ X).reverse.filter isReal).length := by
    intro X
    refine ⟨OwedStart.cutAt_append X P _ (Nat.le_of_lt hT), ?_, ?_⟩
    · rw [List.drop_append_of_le_length (OwedStart.cutAt_length _ _), List.find?_append]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (node_in P _ hT)
      simp [hx]
    · simp [List.filter_reverse]; omega
  obtain ⟨a1, a2, a3⟩ := cut A
  obtain ⟨b1, b2, b3⟩ := cut B
  exact ⟨by rw [ha, hb, ← hta.trans htb.symm, a1, b1], by rw [ha, hb, ← hta.trans htb.symm, a1, b1, a2, b2], hl, hs,
    by simpa [Pending, realToks, ha] using a3, by simpa [Pending, realToks, hb, ← hta.trans htb.symm] using b3⟩

end L4YAML.Tests.Guards.OpensCarrier
