/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Proofs.Scanner.FlowSync

@[expose] public section Blanket

/-! # Block collections are closed in front of a document boundary (capstone 7.7, leg `shape`)

The scanner's token list is balanced: the block starts not yet closed by a `.blockEnd` are as many
as the indentation stack is deep, and the count is zero in front of every document boundary. -/

namespace L4YAML.Proofs.BlockBalance

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.ScannerCorrectness
  L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.ScannerDirectivesPresent
  L4YAML.Proofs.FlowSync

/-! ### The balance, on a token list -/

/-- A block start opens one level, `.blockEnd` closes one. -/
def wt : YamlToken → Int
  | .blockSequenceStart | .blockMappingStart => 1
  | .blockEnd => -1
  | _ => 0

/-- Document boundaries: the markers, the directives, the stream's end. -/
def bnd : YamlToken → Bool
  | .documentStart | .documentEnd | .streamEnd | .versionDirective .. | .tagDirective .. => true
  | _ => false

/-- Open block levels at the end of `L`. -/
def dep (L : List YamlToken) : Int := (L.map wt).sum

/-- No prefix closes more than it opened, and a boundary stands at depth zero. -/
def Good (L : List YamlToken) : Prop :=
  ∀ n, 0 ≤ dep (L.take n) ∧ ∀ t, L[n]? = some t → bnd t = true → dep (L.take n) = 0

@[simp] lemma dep_nil : dep [] = 0 := rfl

lemma dep_append (A B : List YamlToken) : dep (A ++ B) = dep A + dep B := by
  simp [dep, List.sum_append]

@[simp] lemma dep_singleton (t : YamlToken) : dep [t] = wt t := by simp [dep]

lemma Good.nonneg {L : List YamlToken} (h : Good L) : 0 ≤ dep L := by
  have := (h L.length).1; rwa [List.take_length] at this

lemma Good_snoc {L : List YamlToken} {t : YamlToken} (h : Good L)
    (hw : 0 ≤ dep L + wt t) (hb : bnd t = true → dep L = 0) : Good (L ++ [t]) := by
  intro n
  rcases Nat.lt_or_ge n L.length with hn | hn
  · rw [List.take_append_of_le_length (by omega), List.getElem?_append_left hn]
    exact h n
  · rcases Nat.eq_or_lt_of_le hn with hn | hn
    · subst hn
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      refine ⟨h.nonneg, fun u hu hbu => ?_⟩
      simp at hu; subst hu; exact hb hbu
    · rw [List.take_of_length_le (by simp; omega), dep_append, dep_singleton]
      refine ⟨hw, fun u hu _ => ?_⟩
      rw [List.getElem?_eq_none (by simp; omega)] at hu; cases hu

/-- Flat tokens: no weight, no boundary. -/
def flat (t : YamlToken) : Bool := wt t == 0 && !bnd t

lemma flat_wt {t : YamlToken} (h : flat t = true) : wt t = 0 := by
  simp [flat] at h; exact h.1

lemma flat_bnd {t : YamlToken} (h : flat t = true) : bnd t = false := by
  simp [flat] at h; exact h.2

lemma Good_append_flat : ∀ (M L : List YamlToken), Good L → (∀ t ∈ M, flat t = true) →
    Good (L ++ M) ∧ dep (L ++ M) = dep L := by
  intro M
  induction M with
  | nil => intro L h _; simpa using h
  | cons t M ih =>
    intro L h hM
    have ht := hM t (by simp)
    have h1 : Good (L ++ [t]) := Good_snoc h (by rw [flat_wt ht]; simpa using h.nonneg)
      (fun hb => by rw [flat_bnd ht] at hb; cases hb)
    have := ih (L ++ [t]) h1 (fun u hu => hM u (by simp [hu]))
    rw [List.append_assoc] at this
    simpa [dep_append, flat_wt ht] using this

/-- `n` closes behind a list at least `n` deep. -/
lemma Good_append_ends : ∀ (M L : List YamlToken), Good L → (∀ t ∈ M, t = .blockEnd) →
    (M.length : Int) ≤ dep L → Good (L ++ M) ∧ dep (L ++ M) = dep L - M.length := by
  intro M
  induction M with
  | nil => intro L h _ _; simpa using h
  | cons t M ih =>
    intro L h hM hlen
    have ht := hM t (by simp); subst ht
    simp only [List.length_cons] at hlen
    have h1 : Good (L ++ [.blockEnd]) := Good_snoc h (by simp [wt]; omega) (by simp [bnd])
    have := ih (L ++ [.blockEnd]) h1 (fun u hu => hM u (by simp [hu]))
      (by rw [dep_append]; simp [wt]; omega)
    rw [List.append_assoc] at this
    simp only [List.singleton_append] at this
    refine ⟨this.1, ?_⟩
    rw [this.2, dep_append]; simp [wt]; omega

/-- Depth of a prefix after one in-place write. -/
lemma dep_take_set : ∀ (L : List YamlToken) (k n : Nat) (y x : YamlToken), L[k]? = some x →
    dep ((L.set k y).take n) = dep (L.take n) + (if k < n then wt y - wt x else 0) := by
  intro L
  induction L with
  | nil => intro k n y x h; simp at h
  | cons a L ih =>
    intro k n y x h
    cases n with
    | zero => simp
    | succ n =>
      cases k with
      | zero =>
        simp at h; subst h
        simp [dep]; omega
      | succ k =>
        simp only [List.getElem?_cons_succ] at h
        simp only [List.set_cons_succ, List.take_succ_cons]
        have := ih k n y x h
        simp only [dep, List.map_cons, List.sum_cons] at this ⊢
        rw [this]; simp only [Nat.add_lt_add_iff_right]; omega

/-- Writing a flat token over a weightless one keeps the balance. -/
lemma Good_set_flat {L : List YamlToken} {k : Nat} {y : YamlToken} (h : Good L)
    (hx : ∀ x, L[k]? = some x → wt x = 0) (hy : flat y = true) :
    Good (L.set k y) ∧ dep (L.set k y) = dep L := by
  cases hk : L[k]? with
  | none =>
    rw [List.set_eq_of_length_le (by simpa using hk)]; exact ⟨h, rfl⟩
  | some x =>
    have hd : ∀ n, dep ((L.set k y).take n) = dep (L.take n) := by
      intro n; rw [dep_take_set L k n y x hk, hx x hk, flat_wt hy]; simp
    refine ⟨fun n => ?_, ?_⟩
    · rw [hd n]
      refine ⟨(h n).1, fun t ht hb => ?_⟩
      by_cases hnk : k = n
      · subst hnk
        rw [List.getElem?_set_self (by have := List.getElem?_eq_some_iff.1 hk; exact this.1)] at ht
        cases ht; rw [flat_bnd hy] at hb; cases hb
      · rw [List.getElem?_set_ne hnk] at ht; exact (h n).2 t ht hb
    · have := hd (L.set k y).length
      rw [List.take_length] at this
      rw [this, List.length_set, List.take_length]

/-- Writing a block start over a weightless token with no boundary behind it opens one level. -/
lemma Good_set_start {L : List YamlToken} {k : Nat} {y : YamlToken} (h : Good L)
    (hlt : k < L.length) (hx : ∀ x, L[k]? = some x → wt x = 0)
    (hnb : ∀ n t, k ≤ n → L[n]? = some t → bnd t = false)
    (hy : wt y = 1) (hyb : bnd y = false) :
    Good (L.set k y) ∧ dep (L.set k y) = dep L + 1 := by
  obtain ⟨x, hk⟩ : ∃ x, L[k]? = some x := ⟨L[k], by simp [hlt]⟩
  have hd : ∀ n, dep ((L.set k y).take n) = dep (L.take n) + (if k < n then 1 else 0) := by
    intro n; rw [dep_take_set L k n y x hk, hx x hk, hy]; simp
  refine ⟨fun n => ?_, ?_⟩
  · rw [hd n]
    refine ⟨by have := (h n).1; split <;> omega, fun t ht hb => ?_⟩
    by_cases hnk : k = n
    · subst hnk
      rw [List.getElem?_set_self hlt] at ht
      cases ht; rw [hyb] at hb; cases hb
    · rw [List.getElem?_set_ne hnk] at ht
      by_cases hle : k ≤ n
      · rw [hnb n t hle ht] at hb; cases hb
      · have hkn : ¬ k < n := by omega
        simp only [hkn, ite_false, Int.add_zero]; exact (h n).2 t ht hb
  · have := hd (L.set k y).length
    rw [List.take_length] at this
    rw [this, List.length_set, List.take_length]; simp [hlt]

/-! ### Saved keys -/

/-- A saved key's two slots are weightless and no boundary stands at or behind them. -/
def KeyB (L : List YamlToken) (k : Nat) : Prop :=
  k + 1 < L.length ∧ (∀ n t, k ≤ n → L[n]? = some t → bnd t = false) ∧
    (∀ x, L[k]? = some x → wt x = 0) ∧ (∀ x, L[k + 1]? = some x → wt x = 0)

lemma KeyB_append {L M : List YamlToken} {k : Nat} (h : KeyB L k)
    (hM : ∀ t ∈ M, bnd t = false) : KeyB (L ++ M) k := by
  obtain ⟨hlt, hnb, h0, h1⟩ := h
  refine ⟨by simp; omega, fun n t hn ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases Nat.lt_or_ge n L.length with hl | hl
    · rw [List.getElem?_append_left hl] at ht; exact hnb n t hn ht
    · rw [List.getElem?_append_right hl] at ht; exact hM t (List.mem_of_getElem? ht)
  · rw [List.getElem?_append_left (by omega)] at hx; exact h0 x hx
  · rw [List.getElem?_append_left hlt] at hx; exact h1 x hx

lemma getElem?_set_flat {L : List YamlToken} {j n : Nat} {y t : YamlToken}
    (ht : (L.set j y)[n]? = some t) : L[n]? = some t ∨ t = y := by
  by_cases hjn : j = n
  · subst hjn
    by_cases hl : j < L.length
    · rw [List.getElem?_set_self hl] at ht; right; cases ht; rfl
    · rw [List.getElem?_eq_none (by simp; omega)] at ht; cases ht
  · rw [List.getElem?_set_ne hjn] at ht; exact Or.inl ht

lemma KeyB_set {L : List YamlToken} {k j : Nat} {y : YamlToken} (h : KeyB L k)
    (hy : flat y = true) : KeyB (L.set j y) k := by
  obtain ⟨hlt, hnb, h0, h1⟩ := h
  refine ⟨by simpa using hlt, fun n t hn ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases getElem?_set_flat ht with ht | rfl
    · exact hnb n t hn ht
    · exact flat_bnd hy
  · rcases getElem?_set_flat hx with hx | rfl
    · exact h0 x hx
    · exact flat_wt hy
  · rcases getElem?_set_flat hx with hx | rfl
    · exact h1 x hx
    · exact flat_wt hy

lemma KeyB_fresh (L : List YamlToken) : KeyB (L ++ [.placeholder, .placeholder]) L.length := by
  refine ⟨by simp, fun n t hn ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [List.getElem?_append_right hn] at ht
    have := List.mem_of_getElem? ht; simp at this; subst this; rfl
  · rw [List.getElem?_append_right (Nat.le_refl _)] at hx; simp at hx; subst hx; rfl
  · rw [List.getElem?_append_right (by omega)] at hx; simp at hx; subst hx; rfl

/-! ### The invariant -/

/-- Every level above the sentinel sits at a non-negative column. -/
def Cols (ind : Array IndentEntry) : Prop :=
  ∀ i (h : i < ind.size), 0 < i → 0 ≤ ind[i].column

lemma Cols_pop {ind : Array IndentEntry} (h : Cols ind) : Cols ind.pop := by
  intro i hi hp
  have hi' : i < ind.size := by simp at hi; omega
  simpa using h i hi' hp

lemma Cols_push {ind : Array IndentEntry} {e : IndentEntry} (h : Cols ind) (he : 0 ≤ e.column) :
    Cols (ind.push e) := by
  intro i hi hp
  by_cases hlt : i < ind.size
  · simp only [Array.getElem_push, hlt, dite_true]; exact h i hlt hp
  · simp only [Array.getElem_push, hlt, dite_false]; exact he

/-- The balance invariant on a scanner state. -/
structure BalInv (s : ScannerState) : Prop where
  good : Good (vals s)
  dep : dep (vals s) = (s.indents.size : Int) - 1
  cols : Cols s.indents
  key : s.simpleKey.possible = true →
    KeyB (vals s) s.simpleKey.tokenIndex ∨ s.directivesPresent = true
  stack : ∀ j (h : j < s.simpleKeyStack.size), s.simpleKeyStack[j].possible = true →
    KeyB (vals s) s.simpleKeyStack[j].tokenIndex ∨ s.directivesPresent = true

lemma BalInv.size_pos {s : ScannerState} (hI : BalInv s) : 1 ≤ s.indents.size := by
  have := hI.good.nonneg; have := hI.dep; omega

/-- Appending boundary-free tokens, with the keys kept, cleared, or freshly saved. -/
lemma BalInv.transport (s s2 : ScannerState) (M : List YamlToken)
    (hv : vals s2 = vals s ++ M) (hnb : ∀ t ∈ M, bnd t = false)
    (hG : Good (vals s ++ M)) (hd : BlockBalance.dep (vals s ++ M) = (s2.indents.size : Int) - 1)
    (hc : Cols s2.indents)
    (hdp : s2.directivesPresent = s.directivesPresent ∨ s.directivesPresent = false)
    (hstack : s2.simpleKeyStack = s.simpleKeyStack)
    (hkey : s2.simpleKey = s.simpleKey ∨ s2.simpleKey.possible = false ∨
      KeyB (vals s2) s2.simpleKey.tokenIndex)
    (hI : BalInv s) : BalInv s2 := by
  have hor : ∀ k, KeyB (vals s) k ∨ s.directivesPresent = true →
      KeyB (vals s2) k ∨ s2.directivesPresent = true := by
    intro k hk
    rcases hk with hk | hk
    · left; rw [hv]; exact KeyB_append hk hnb
    · rcases hdp with hdp | hdp
      · right; rw [hdp]; exact hk
      · rw [hdp] at hk; cases hk
  refine ⟨hv ▸ hG, hv ▸ hd, hc, fun hp => ?_, fun j hj hp => ?_⟩
  · rcases hkey with hk | hk | hk
    · rw [hk] at hp ⊢; exact hor _ (hI.key hp)
    · rw [hk] at hp; cases hp
    · exact Or.inl hk
  · have hj' : j < s.simpleKeyStack.size := hstack ▸ hj
    have he : s2.simpleKeyStack[j] = s.simpleKeyStack[j]'hj' := by simp [hstack]
    rw [he] at hp ⊢; exact hor _ (hI.stack j hj' hp)

/-- Appending flat tokens with the stack of levels unchanged. -/
lemma BalInv.flatExt (s s2 : ScannerState) (M : List YamlToken)
    (hv : vals s2 = vals s ++ M) (hM : ∀ t ∈ M, flat t = true)
    (hind : s2.indents = s.indents)
    (hdp : s2.directivesPresent = s.directivesPresent ∨ s.directivesPresent = false)
    (hstack : s2.simpleKeyStack = s.simpleKeyStack)
    (hkey : s2.simpleKey = s.simpleKey ∨ s2.simpleKey.possible = false ∨
      KeyB (vals s2) s2.simpleKey.tokenIndex)
    (hI : BalInv s) : BalInv s2 := by
  obtain ⟨hG, hd⟩ := Good_append_flat M (vals s) hI.good hM
  exact BalInv.transport s s2 M hv (fun t ht => flat_bnd (hM t ht)) hG
    (by rw [hd, hind]; exact hI.dep) (hind ▸ hI.cols) hdp hstack hkey hI

/-- Same tokens, same levels. -/
lemma BalInv.ofFields (s t : ScannerState) (ht : t.tokens = s.tokens)
    (hind : t.indents = s.indents)
    (hdp : t.directivesPresent = s.directivesPresent ∨ s.directivesPresent = false)
    (hk : t.simpleKey = s.simpleKey ∨ t.simpleKey.possible = false)
    (hst : t.simpleKeyStack = s.simpleKeyStack) (hI : BalInv s) : BalInv t :=
  BalInv.flatExt s t [] (by simp [vals, ht]) (by simp) hind hdp hst
    (by rcases hk with hk | hk; exact Or.inl hk; exact Or.inr (Or.inl hk)) hI

/-! ### The unwind -/

lemma unwindIndentsLoop_bal : ∀ (fuel : Nat) (s : ScannerState) (col : Int),
    ∃ M, vals (unwindIndentsLoop s col fuel) = vals s ++ M ∧ (∀ t ∈ M, t = .blockEnd) ∧
      ((unwindIndentsLoop s col fuel).indents.size : Int) = s.indents.size - M.length ∧
      (1 ≤ s.indents.size → 1 ≤ (unwindIndentsLoop s col fuel).indents.size) ∧
      (Cols s.indents → Cols (unwindIndentsLoop s col fuel).indents) := by
  intro fuel
  induction fuel with
  | zero => intro s col; exact ⟨[], by simp [unwindIndentsLoop], by simp, by simp [unwindIndentsLoop],
      by simp [unwindIndentsLoop], by simp [unwindIndentsLoop]⟩
  | succ n ih =>
    intro s col
    have step : ∀ s1 : ScannerState, vals s1 = vals s ++ [.blockEnd] →
        s1.indents = s.indents.pop → 1 < s.indents.size →
        ∃ M, vals (unwindIndentsLoop s1 col n) = vals s ++ M ∧ (∀ t ∈ M, t = .blockEnd) ∧
          ((unwindIndentsLoop s1 col n).indents.size : Int) = s.indents.size - M.length ∧
          (1 ≤ s.indents.size → 1 ≤ (unwindIndentsLoop s1 col n).indents.size) ∧
          (Cols s.indents → Cols (unwindIndentsLoop s1 col n).indents) := by
      intro s1 hv1 hi1 hsz
      obtain ⟨M, hv, hM, hs, h1, hc⟩ := ih s1 col
      have hsz' : s1.indents.size = s.indents.size - 1 := by rw [hi1]; simp
      refine ⟨.blockEnd :: M, ?_, ?_, ?_, fun _ => h1 (by rw [hsz']; omega), fun hC => hc ?_⟩
      · rw [hv, hv1]; simp
      · intro t ht; simp at ht; rcases ht with rfl | ht
        · rfl
        · exact hM t ht
      · rw [hs, hsz']; simp; omega
      · rw [hi1]; exact Cols_pop hC
    unfold unwindIndentsLoop
    split
    · rename_i hcond
      have hsz : 1 < s.indents.size := by simp at hcond; exact hcond.2
      exact step _ (by simp [vals, toks, ScannerState.emit]) rfl hsz
    · exact ⟨[], by simp, by simp, by simp, id, id⟩

lemma BalInv_unwindIndents (s : ScannerState) (col : Int) (hI : BalInv s) :
    BalInv (unwindIndents s col) := by
  obtain ⟨M, hv, hM, hs, h1, hc⟩ := unwindIndentsLoop_bal s.indents.size s col
  have h1' := h1 hI.size_pos
  have hlen : (M.length : Int) ≤ BlockBalance.dep (vals s) := by rw [hI.dep]; omega
  obtain ⟨hG, hd⟩ := Good_append_ends M (vals s) hI.good hM hlen
  exact BalInv.transport s _ M hv (fun t ht => by rw [hM t ht]; rfl) hG
    (by rw [hd, hI.dep]; unfold unwindIndents; omega) (hc hI.cols)
    (Or.inl (unwindIndents_preserves_directivesPresent s col))
    (unwindIndents_preserves_simpleKeyStack s col)
    (Or.inl (unwindIndents_preserves_simpleKey s col)) hI

/-- Unwinding to the sentinel leaves the sentinel alone. -/
lemma unwindIndents_neg_one_size (s : ScannerState) (hI : BalInv s) :
    (unwindIndents s (-1)).indents.size = 1 := by
  have hI' := BalInv_unwindIndents s (-1) hI
  have h1 := hI'.size_pos
  rcases unwindIndents_neg_one_quiet s with hq | hq
  · omega
  · rcases Nat.lt_or_ge 1 (unwindIndents s (-1)).indents.size with hgt | hle
    · have hlt : (unwindIndents s (-1)).indents.size - 1 < (unwindIndents s (-1)).indents.size := by
        omega
      have hc := hI'.cols _ hlt (by omega)
      simp only [ScannerState.currentIndent, Array.back?, Array.getElem?_eq_getElem hlt] at hq
      omega
    · omega

/-! ### Preprocessing -/

lemma BalInv_saveSimpleKey (s : ScannerState) (hI : BalInv s) : BalInv (saveSimpleKey s) := by
  have key : ∀ s2 : ScannerState, vals s2 = vals s ++ [.placeholder, .placeholder] →
      s2.indents = s.indents → s2.directivesPresent = s.directivesPresent →
      s2.simpleKeyStack = s.simpleKeyStack → s2.simpleKey.tokenIndex = s.tokens.size →
      BalInv s2 := by
    intro s2 hv hi hd hst hix
    refine BalInv.flatExt s s2 [.placeholder, .placeholder] hv ?_ hi (Or.inl hd) hst
      (Or.inr (Or.inr ?_)) hI
    · intro t ht; simp at ht; subst ht; rfl
    · rw [hv, hix, ← vals_length]; exact KeyB_fresh _
  unfold saveSimpleKey
  split
  · exact hI
  · split
    · exact key _ (by simp [vals, toks]) rfl rfl rfl rfl
    · exact hI

lemma BalInv_closeStaleExplicitKey (s : ScannerState) (hI : BalInv s) :
    BalInv (closeStaleExplicitKey s) := by
  rcases closeStaleExplicitKey_cases s with h | ⟨c, _, h⟩
  · rw [h]; exact hI
  · rw [h]; exact BalInv.ofFields s _ rfl rfl (Or.inl rfl) (Or.inl rfl) rfl hI

lemma BalInv_preprocess (s s1 : ScannerState) (c : Char)
    (h : scanNextToken_preprocess s = .ok (some (s1, c))) (hI : BalInv s) : BalInv s1 := by
  unfold scanNextToken_preprocess at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · contradiction
  · rename_i s_skip h_skip
    have hI1 : BalInv s_skip := BalInv.ofFields s s_skip (skipToContent_preserves_tokens s s_skip h_skip)
      (PreprocessIndentStable.skipToContent_preserves_indents s s_skip h_skip)
      (Or.inl (skipToContent_preserves_directivesPresent s s_skip h_skip))
      (Or.inl (skipToContent_preserves_simpleKey s s_skip h_skip))
      (skipToContent_preserves_simpleKeyStack s s_skip h_skip) hI
    split at h
    · simp at h
    · split at h
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact BalInv_closeStaleExplicitKey _ (BalInv_saveSimpleKey _
              (BalInv.ofFields (unwindIndents s_skip s_skip.col) _ rfl rfl (Or.inl rfl) (Or.inl rfl)
                rfl (BalInv_unwindIndents s_skip s_skip.col hI1)))
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact BalInv_closeStaleExplicitKey _ (BalInv_saveSimpleKey _ hI1)

/-! ### Keys that move between the slot and the stack -/

/-- `k` was a saved key of `s`: the current one or one on the stack. -/
def Src (s : ScannerState) (k : Nat) : Prop :=
  (s.simpleKey.possible = true ∧ s.simpleKey.tokenIndex = k) ∨
  ∃ j, ∃ h : j < s.simpleKeyStack.size,
    s.simpleKeyStack[j].possible = true ∧ s.simpleKeyStack[j].tokenIndex = k

lemma BalInv.src {s : ScannerState} {k : Nat} (hI : BalInv s) (h : Src s k) :
    KeyB (vals s) k ∨ s.directivesPresent = true := by
  rcases h with ⟨hp, rfl⟩ | ⟨j, hj, hp, rfl⟩
  · exact hI.key hp
  · exact hI.stack j hj hp

/-- Appending flat tokens, every saved key an old saved key. -/
lemma BalInv.flatSrc (s s2 : ScannerState) (M : List YamlToken)
    (hv : vals s2 = vals s ++ M) (hM : ∀ t ∈ M, flat t = true)
    (hind : s2.indents = s.indents)
    (hdp : s2.directivesPresent = s.directivesPresent)
    (hkey : s2.simpleKey.possible = true → Src s s2.simpleKey.tokenIndex)
    (hstack : ∀ j (h : j < s2.simpleKeyStack.size), s2.simpleKeyStack[j].possible = true →
      Src s s2.simpleKeyStack[j].tokenIndex)
    (hI : BalInv s) : BalInv s2 := by
  obtain ⟨hG, hd⟩ := Good_append_flat M (vals s) hI.good hM
  have hor : ∀ k, Src s k → KeyB (vals s2) k ∨ s2.directivesPresent = true := by
    intro k hk
    rcases hI.src hk with hk | hk
    · left; rw [hv]; exact KeyB_append hk (fun t ht => flat_bnd (hM t ht))
    · right; rw [hdp]; exact hk
  exact ⟨hv ▸ hG, by rw [hv, hd, hind]; exact hI.dep, hind ▸ hI.cols,
    fun hp => hor _ (hkey hp), fun j hj hp => hor _ (hstack j hj hp)⟩

lemma quiet_flat {t : YamlToken} (h : quietTok t = true) : flat t = true := by
  cases t <;> simp_all [quietTok, flat, wt, bnd]

/-! ### Flow indicators -/

lemma scanFlowEntry_vals (s s' : ScannerState) (h : scanFlowEntry s = .ok s') :
    vals s' = vals s ++ [.flowEntry] := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp [vals, toks, advance_preserves_tokens, ScannerState.emit]))

lemma BalInv_flowStart (s s' : ScannerState) (t : YamlToken) (ht : flat t = true)
    (hv : vals s' = vals s ++ [t]) (hind : s'.indents = s.indents)
    (hdp : s'.directivesPresent = s.directivesPresent) (hk : s'.simpleKey.possible = false)
    (hst : s'.simpleKeyStack = s.simpleKeyStack.push s.simpleKey)
    (hI : BalInv s) : BalInv s' := by
  refine BalInv.flatSrc s s' [t] hv (by simpa using ht) hind hdp
    (fun hp => by rw [hk] at hp; cases hp) ?_ hI
  rw [hst]
  intro j hj hp
  by_cases hlt : j < s.simpleKeyStack.size
  · simp only [Array.getElem_push, hlt, dite_true] at hp ⊢
    exact Or.inr ⟨j, hlt, hp, rfl⟩
  · simp only [Array.getElem_push, hlt, dite_false] at hp ⊢
    exact Or.inl ⟨hp, rfl⟩

lemma BalInv_flowEnd (s s' : ScannerState) (t : YamlToken) (ht : flat t = true)
    (hv : vals s' = vals s ++ [t]) (hind : s'.indents = s.indents)
    (hdp : s'.directivesPresent = s.directivesPresent)
    (hk : s'.simpleKey = s.simpleKeyStack.back?.getD {})
    (hst : s'.simpleKeyStack = s.simpleKeyStack.pop)
    (hI : BalInv s) : BalInv s' := by
  refine BalInv.flatSrc s s' [t] hv (by simpa using ht) hind hdp ?_ ?_ hI
  · intro hp
    rw [hk] at hp ⊢
    cases hb : s.simpleKeyStack.back? with
    | none => rw [hb] at hp; simp at hp
    | some k =>
      rw [hb] at hp
      simp only [Option.getD_some] at hp ⊢
      simp only [Array.back?, Array.getElem?_eq_some_iff] at hb
      obtain ⟨hlt, hk'⟩ := hb
      rw [← hk'] at hp ⊢
      exact Or.inr ⟨_, hlt, hp, rfl⟩
  · rw [hst]
    intro j hj hp
    have hj' : j < s.simpleKeyStack.size := by simp at hj; omega
    simp only [Array.getElem_pop] at hp ⊢
    exact Or.inr ⟨j, hj', hp, rfl⟩

lemma BalInv_dispatchFlow (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s'))
    (hI : BalInv s) : BalInv s' := by
  have hind := FlowIndentStable.dispatchFlowIndicators_preserves_indents h
  have hdp := dispatchFlowIndicators_preserves_directivesPresent h
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact BalInv_flowStart s _ _ rfl (scanFlowSequenceStart_vals s) hind hdp
      (scanFlowSequenceStart_simpleKey_cleared s) (scanFlowSequenceStart_stack_pushed s) hI
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
            exact BalInv_flowEnd s _ _ rfl (scanFlowSequenceEnd_vals s) hind hdp
              (scanFlowSequenceEnd_simpleKey_restored s) (scanFlowSequenceEnd_stack_popped s) hI
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact BalInv_flowStart s _ _ rfl (scanFlowMappingStart_vals s) hind hdp
          (scanFlowMappingStart_simpleKey_cleared s) (scanFlowMappingStart_stack_pushed s) hI
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact BalInv_flowEnd s _ _ rfl (scanFlowMappingEnd_vals s) hind hdp
                  (scanFlowMappingEnd_simpleKey_restored s) (scanFlowMappingEnd_stack_popped s) hI
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                have hst := scanFlowEntry_preserves_simpleKeyStack s _ h_entry
                refine BalInv.flatSrc s _ [.flowEntry] (scanFlowEntry_vals s _ h_entry)
                  (by simp [flat, wt, bnd]) hind hdp
                  (fun hp => by rw [scanFlowEntry_clears_simpleKey s _ h_entry] at hp; cases hp)
                  ?_ hI
                rw [hst]
                exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩
          · simp at h

/-! ### Content -/

lemma dispatchContent_push (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') : PushNonDir s s' := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · split at h
    · simp at h
    generalize h_fn : scanAnchorOrAlias s true = result at h
    cases result with
    | error e => simp at h
    | ok s_a =>
      simp only [Except.ok.injEq] at h; subst h
      exact (scanAnchorOrAlias_pushNonDir s true s_a h_fn).congr rfl
  · split at h
    · split at h
      · simp at h
      split at h
      · simp at h
      · exact scanAnchorOrAlias_pushNonDir s false _ (aliasArm_scan_ok h)
    · split at h
      · split at h
        · simp at h
        generalize h_fn : scanTag s = result at h
        cases result with
        | error e => simp at h
        | ok s_t =>
          simp only [Except.ok.injEq] at h; subst h
          exact scanTag_pushNonDir s s_t h_fn
      · repeat (any_goals (split at h))
        any_goals contradiction
        all_goals (try simp only [Except.ok.injEq] at *)
        all_goals (try contradiction)
        all_goals (try subst_vars)
        all_goals first
          | exact scanBlockScalar_pushNonDir _ _ (by assumption)
          | exact scanPlainScalar_pushNonDir _ _ (by assumption)
          | exact scanDoubleQuoted_pushNonDir _ _ (by assumption)
          | exact scanSingleQuoted_pushNonDir _ _ (by assumption)
          | exact (scanDoubleQuoted_pushNonDir _ _ (by assumption)).congr (by rfl)
          | exact (scanSingleQuoted_pushNonDir _ _ (by assumption)).congr (by rfl)
          | (simp_all; done)

lemma BalInv_dispatchContent (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') (hI : BalInv s) : BalInv s' := by
  obtain ⟨t, hv, ht⟩ := dispatchContent_push s c s' h
  have hst := dispatchContent_preserves_simpleKeyStack s c s' h
  refine BalInv.flatSrc s s' [t] hv (by simpa using quiet_flat ht)
    (IndentStackBase.dispatchContent_preserves_indents h)
    (dispatchContent_preserves_directivesPresent s c s' h) ?_ ?_ hI
  · intro hp
    obtain ⟨hp0, hix⟩ := (dispatchContent_shape s c s' h).2 hp
    exact Or.inl ⟨hp0, hix.symm⟩
  · rw [hst]; exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩

/-! ### Block indicators -/

lemma BalInv_pushSequenceIndent (s : ScannerState) (col : Nat) (hI : BalInv s) :
    BalInv (pushSequenceIndent s col) := by
  unfold pushSequenceIndent
  split
  · refine BalInv.transport s _ [.blockSequenceStart] (by simp [vals, toks, ScannerState.emit])
      (by simp [bnd])
      (Good_snoc hI.good (by have := hI.good.nonneg; simp [wt]; omega) (by simp [bnd])) ?_
      (Cols_push hI.cols (by simp)) (Or.inl rfl) rfl (Or.inl rfl) hI
    rw [dep_append, hI.dep]; simp [wt, ScannerState.emit]
  · exact hI

lemma BalInv_pushMappingIndent (s : ScannerState) (col : Nat) (hI : BalInv s) :
    BalInv (pushMappingIndent s col) := by
  unfold pushMappingIndent
  split
  · refine BalInv.transport s _ [.blockMappingStart] (by simp [vals, toks, ScannerState.emit])
      (by simp [bnd])
      (Good_snoc hI.good (by have := hI.good.nonneg; simp [wt]; omega) (by simp [bnd])) ?_
      (Cols_push hI.cols (by simp)) (Or.inl rfl) rfl (Or.inl rfl) hI
    rw [dep_append, hI.dep]; simp [wt, ScannerState.emit]
  · exact hI

lemma scanBlockEntry_fields (s s' : ScannerState) (h : scanBlockEntry s = .ok s') :
    s'.indents = (if !s.inFlow then pushSequenceIndent s s.col else s).indents ∧
    s'.directivesPresent = (if !s.inFlow then pushSequenceIndent s s.col else s).directivesPresent := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp_all [ScannerLoopInvariant.advance_indents, advance_preserves_directivesPresent,
         ScannerState.emit]))

lemma scanKey_fields (s s' : ScannerState) (h : scanKey s = .ok s') :
    s'.indents = (if !s.inFlow then pushMappingIndent s s.col else s).indents ∧
    s'.directivesPresent = (if !s.inFlow then pushMappingIndent s s.col else s).directivesPresent := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp_all [ScannerLoopInvariant.advance_indents, advance_preserves_directivesPresent,
         ScannerState.emit]))

lemma BalInv_scanBlockEntry (s s' : ScannerState) (h : scanBlockEntry s = .ok s')
    (hI : BalInv s) : BalInv s' := by
  have hX : BalInv (if !s.inFlow then pushSequenceIndent s s.col else s) := by
    split
    · exact BalInv_pushSequenceIndent s s.col hI
    · exact hI
  have hXk : (if !s.inFlow then pushSequenceIndent s s.col else s).simpleKey = s.simpleKey := by
    split
    · exact pushSequenceIndent_preserves_simpleKey s _
    · rfl
  have hXs : (if !s.inFlow then pushSequenceIndent s s.col else s).simpleKeyStack
      = s.simpleKeyStack := by
    split
    · exact pushSequenceIndent_preserves_simpleKeyStack s _
    · rfl
  obtain ⟨hind, hdp⟩ := scanBlockEntry_fields s s' h
  refine BalInv.flatExt _ s' [.blockEntry] ?_ (by simp [flat, wt, bnd]) hind (Or.inl hdp)
    ((scanBlockEntry_preserves_simpleKeyStack s s' h).trans hXs.symm)
    (Or.inl ((scanBlockEntry_preserves_simpleKey s s' h).trans hXk.symm)) hX
  rw [← vals_emit]; simp [vals, scanBlockEntry_tokens s s' h]

lemma BalInv_scanKey (s s' : ScannerState) (h : scanKey s = .ok s')
    (hI : BalInv s) : BalInv s' := by
  have hX : BalInv (if !s.inFlow then pushMappingIndent s s.col else s) := by
    split
    · exact BalInv_pushMappingIndent s s.col hI
    · exact hI
  have hXs : (if !s.inFlow then pushMappingIndent s s.col else s).simpleKeyStack
      = s.simpleKeyStack := by
    split
    · exact pushMappingIndent_preserves_simpleKeyStack s _
    · rfl
  obtain ⟨hind, hdp⟩ := scanKey_fields s s' h
  refine BalInv.flatExt _ s' [.key] ?_ (by simp [flat, wt, bnd]) hind (Or.inl hdp)
    ((scanKey_preserves_simpleKeyStack s s' h).trans hXs.symm)
    (Or.inr (Or.inl (scanKey_clears_simpleKey s s' h))) hX
  rw [← vals_emit]; simp [vals, scanKey_tokens s s' h]

/-- One flat write over a weightless slot, the current key dropped. -/
lemma BalInv_setFlat (s s2 : ScannerState) (k : Nat) (y : YamlToken) (hy : flat y = true)
    (hv : vals s2 = (vals s).set k y) (hx : ∀ x, (vals s)[k]? = some x → wt x = 0)
    (hind : s2.indents = s.indents) (hdp : s2.directivesPresent = s.directivesPresent)
    (hk : s2.simpleKey.possible = false) (hst : s2.simpleKeyStack = s.simpleKeyStack)
    (hI : BalInv s) : BalInv s2 := by
  obtain ⟨hG, hd⟩ := Good_set_flat (k := k) hI.good hx hy
  refine ⟨hv ▸ hG, (by rw [hv, hd, hind]; exact hI.dep), hind ▸ hI.cols,
    fun hp => (by rw [hk] at hp; cases hp), fun j hj hp => ?_⟩
  have hj' : j < s.simpleKeyStack.size := hst ▸ hj
  have he : s2.simpleKeyStack[j] = s.simpleKeyStack[j]'hj' := by simp [hst]
  rw [he] at hp ⊢
  rcases hI.stack j hj' hp with hkb | hd'
  · left; rw [hv]; exact KeyB_set hkb hy
  · right; rw [hdp]; exact hd'

lemma stack_empty {s : ScannerState} (hF : FlowSync s) (hnf : s.inFlow = false) :
    s.simpleKeyStack.size = 0 := by
  have : s.flowLevel = 0 := by simpa [ScannerState.inFlow] using hnf
  rw [hF.2, ← hF.1]; exact this

lemma BalInv_scanValuePrepare (s : ScannerState) (hF : FlowSync s)
    (hdp : s.directivesPresent = false) (hI : BalInv s) : BalInv (scanValuePrepare s) := by
  have hkey : ∀ s2 : ScannerState, s.simpleKey.possible = true →
      vals s2 = (vals s).set (s.simpleKey.tokenIndex + 1) .key → s2.indents = s.indents →
      s2.directivesPresent = s.directivesPresent → s2.simpleKey.possible = false →
      s2.simpleKeyStack = s.simpleKeyStack → BalInv s2 := by
    intro s2 hp hv hi hd hk hst
    have hkb := (hI.key hp).resolve_right (by simp [hdp])
    exact BalInv_setFlat s s2 _ .key rfl hv hkb.2.2.2 hi hd hk hst hI
  have hstart : ∀ s2 : ScannerState, s.simpleKey.possible = true → s.inFlow = false →
      vals s2 = ((vals s).set s.simpleKey.tokenIndex .blockMappingStart).set
        (s.simpleKey.tokenIndex + 1) .key →
      (∃ n : Nat, s2.indents = s.indents.push { column := (n : Int), isSequence := false }) →
      s2.simpleKey.possible = false → s2.simpleKeyStack = s.simpleKeyStack → BalInv s2 := by
    intro s2 hp hnf hv ⟨n, hi⟩ hk hst
    have hkb := (hI.key hp).resolve_right (by simp [hdp])
    obtain ⟨hlt, hnb, h0, h1⟩ := hkb
    obtain ⟨hG1, hd1⟩ := Good_set_start (y := .blockMappingStart) hI.good (by omega) h0 hnb rfl rfl
    obtain ⟨hG2, hd2⟩ := Good_set_flat (k := s.simpleKey.tokenIndex + 1) (y := .key) hG1
      (fun x hx => by rw [List.getElem?_set_ne (by omega)] at hx; exact h1 x hx) rfl
    refine ⟨hv ▸ hG2, (by rw [hv, hd2, hd1, hI.dep, hi]; simp),
      hi ▸ Cols_push hI.cols (by simp), fun hp' => (by rw [hk] at hp'; cases hp'),
      fun j hj hp' => ?_⟩
    have := stack_empty hF hnf
    rw [hst] at hj; omega
  unfold scanValuePrepare
  split
  · rename_i hp
    split
    · rename_i hnf
      split
      · exact hstart _ hp (by simpa using hnf)
          (by show toks ((s.tokens.setIfInBounds _ _).setIfInBounds _ _) = _
              rw [toks_setIfInBounds, toks_setIfInBounds]; rfl)
          ⟨_, rfl⟩ rfl rfl
      · exact hkey _ hp (by show toks (s.tokens.setIfInBounds _ _) = _
                            rw [toks_setIfInBounds]; rfl) rfl rfl rfl rfl
    · exact hkey _ hp (by show toks (s.tokens.setIfInBounds _ _) = _
                          rw [toks_setIfInBounds]; rfl) rfl rfl rfl rfl
  · split
    · exact BalInv.ofFields s _ rfl rfl (Or.inl rfl) (Or.inr rfl) rfl hI
    · split
      · exact BalInv_pushMappingIndent s s.col hI
      · exact hI

lemma scanValueClearKey_fields (s : ScannerState) :
    (scanValueClearKey s).indents = s.indents ∧
    (scanValueClearKey s).directivesPresent = s.directivesPresent ∧
    (scanValueClearKey s).flowLevel = s.flowLevel ∧
    (scanValueClearKey s).flowStack = s.flowStack := by
  unfold scanValueClearKey
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

lemma scanValuePrepare_directivesPresent (s : ScannerState) :
    (scanValuePrepare s).directivesPresent = s.directivesPresent := by
  unfold scanValuePrepare pushMappingIndent
  repeat' split
  all_goals rfl

lemma scanValue_fields (s s' : ScannerState) (h : scanValue s = .ok s') :
    s'.indents = (scanValuePrepare (scanValueClearKey s)).indents ∧
    s'.directivesPresent = (scanValuePrepare (scanValueClearKey s)).directivesPresent := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       simp [ScannerLoopInvariant.advance_indents, advance_preserves_directivesPresent, ScannerState.emit]))

lemma BalInv_scanValue (s s' : ScannerState) (h : scanValue s = .ok s') (hF : FlowSync s)
    (hdp : s.directivesPresent = false) (hI : BalInv s) : BalInv s' := by
  obtain ⟨hci, hcd, hcl, hcs⟩ := scanValueClearKey_fields s
  have hst1 := scanValueClearKey_preserves_simpleKeyStack s
  have hI1 : BalInv (scanValueClearKey s) := by
    rcases scanValueClearKey_identity_or_clear s with hkc | ⟨hk, ht⟩
    · rw [hkc]; exact hI
    · exact BalInv.ofFields s _ ht hci (Or.inl hcd) (Or.inr hk) hst1 hI
  have hF1 : FlowSync (scanValueClearKey s) := by
    unfold FlowSync at *; rw [hcl, hcs, hst1]; exact hF
  have hI2 := BalInv_scanValuePrepare _ hF1 (hcd.trans hdp) hI1
  obtain ⟨hind, hd⟩ := scanValue_fields s s' h
  exact BalInv.flatExt _ s' [.value] (scanValue_vals s s' h) (by simp [flat, wt, bnd]) hind
    (Or.inl hd)
    ((scanValue_preserves_simpleKeyStack s s' h).trans
      ((scanValuePrepare_preserves_simpleKeyStack _).trans hst1).symm)
    (Or.inr (Or.inl (scanValue_clears_simpleKey s s' h))) hI2

lemma BalInv_dispatchBlock (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) (hF : FlowSync s)
    (hdp : s.directivesPresent = false) (hI : BalInv s) : BalInv s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact BalInv_scanBlockEntry s _ (by assumption) hI
    | exact BalInv_scanKey s _ (by assumption) hI
    | exact BalInv_scanValue s _ (by assumption) hF hdp hI

/-! ### Document markers and directives -/

/-- A weightless token behind an unwind to the sentinel, outside flow. -/
lemma BalInv_marker (s s' : ScannerState) (t : YamlToken) (hw : wt t = 0)
    (hv : vals s' = vals (unwindIndents s (-1)) ++ [t])
    (hind : s'.indents = (unwindIndents s (-1)).indents)
    (hk : s'.simpleKey.possible = false) (hst : s'.simpleKeyStack = s.simpleKeyStack)
    (hF : FlowSync s) (hnf : s.inFlow = false) (hI : BalInv s) : BalInv s' := by
  have hU := BalInv_unwindIndents s (-1) hI
  have h1 := unwindIndents_neg_one_size s hI
  have hd0 : dep (vals (unwindIndents s (-1))) = 0 := by rw [hU.dep, h1]; rfl
  refine ⟨hv ▸ Good_snoc hU.good (by rw [hd0, hw]; decide) (fun _ => hd0),
    (by rw [hv, dep_append, hd0, dep_singleton, hw, hind, h1]; rfl), hind ▸ hU.cols,
    fun hp => (by rw [hk] at hp; cases hp), fun j hj _ => ?_⟩
  have := stack_empty hF hnf
  rw [hst] at hj; omega

lemma scanDocumentStart_indents (s : ScannerState) :
    (scanDocumentStart s).indents = (unwindIndents s (-1)).indents := by
  simp [scanDocumentStart, IndentStackBase.advanceN_preserves_indents, ScannerState.emit]

lemma BalInv_scanDocumentStart (s : ScannerState) (hF : FlowSync s) (hnf : s.inFlow = false)
    (hI : BalInv s) : BalInv (scanDocumentStart s) := by
  obtain ⟨hv, _, _, hk, hst⟩ := scanDocumentStart_fields s
  exact BalInv_marker s _ .documentStart rfl hv (scanDocumentStart_indents s) hk hst hF hnf hI

lemma BalInv_scanDocumentEnd (s s' : ScannerState) (h : scanDocumentEnd s = .ok s')
    (hF : FlowSync s) (hnf : s.inFlow = false) (hI : BalInv s) : BalInv s' := by
  obtain ⟨hv, _, _, hind, hk, hst⟩ := scanDocumentEnd_fields s s' h
  exact BalInv_marker s _ .documentEnd rfl hv hind hk hst hF hnf hI

lemma BalInv_scanDirective (s s' : ScannerState) (h : scanDirective s = .ok s')
    (hD : DirInv s) (hI : BalInv s) : BalInv s' := by
  obtain ⟨hv, hdp, _⟩ := scanDirective_fields s s' h
  have hind : s'.indents = s.indents := IndentStackBase.scanDirective_preserves_indents h
  have hsz : s.indents.size = 1 := by
    have h1 := hI.size_pos
    rcases hD.quiet (scanDirective_allowDirectives h) with hq | hq
    · omega
    · rcases Nat.lt_or_ge 1 s.indents.size with hgt | hle
      · have hlt : s.indents.size - 1 < s.indents.size := by omega
        have hc := hI.cols _ hlt (by omega)
        simp only [ScannerState.currentIndent, Array.back?, Array.getElem?_eq_getElem hlt] at hq
        omega
      · omega
  have hd0 : dep (vals s) = 0 := by rw [hI.dep, hsz]; rfl
  rcases hv with hv | ⟨d, hv, hd⟩
  · exact ⟨hv ▸ hI.good, (by rw [hv, hind]; exact hI.dep), hind ▸ hI.cols,
      fun _ => Or.inr hdp, fun _ _ _ => Or.inr hdp⟩
  · have hw : wt d = 0 := by cases d <;> simp_all [isDirTok, wt]
    exact ⟨hv ▸ Good_snoc hI.good (by rw [hd0, hw]; decide) (fun _ => hd0),
      (by rw [hv, dep_append, dep_singleton, hw, hind]; simpa using hI.dep), hind ▸ hI.cols,
      fun _ => Or.inr hdp, fun _ _ _ => Or.inr hdp⟩

lemma BalInv_dispatchStructural (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchStructural s c = .ok (some s'))
    (hD : DirInv s) (hF : FlowSync s) (hI : BalInv s) : BalInv s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at h)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact BalInv_scanDirective _ _ (by assumption) hD hI
    | exact BalInv_scanDocumentStart s hF (by cases hfl : s.inFlow <;> simp_all) hI
    | exact BalInv_scanDocumentEnd _ _ (by assumption) hF (by cases hfl : s.inFlow <;> simp_all) hI

/-! ### One scanner step, the loop, the entry point -/

lemma BalInv_scanNextToken (s s' : ScannerState) (hA : AllKeysValid s) (hD : DirInv s)
    (hF : FlowSync s) (hI : BalInv s) (h : scanNextToken s = .ok (some s')) : BalInv s' := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hD2 := DirInv_preprocess s s2 c h_pre hA hD
  have hF2 := FlowSync_preprocess s s2 c h_pre hF
  have hI2 := BalInv_preprocess s s2 c h_pre hI
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact BalInv_dispatchStructural s2 c _ (by assumption) hD2 hF2 hI2
  · split at h <;> (try (simp at h; done))
    rename_i u hchk
    have hdp2 := checkNoPendingDirectives_ok s2 u hchk
    split at h <;> (try (simp at h; done))
    have hI3 : BalInv (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split
      · exact BalInv.ofFields s2 _ rfl rfl (Or.inl rfl) (Or.inl rfl) rfl hI2
      · exact hI2
    have hF3 : FlowSync (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split <;> exact hF2
    have hdp3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).directivesPresent
          = false := by
      split <;> simpa using hdp2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      exact BalInv_dispatchFlow _ c _ (by assumption) hI3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact BalInv_dispatchBlock _ c _ (by assumption) hF3 hdp3 hI3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact BalInv_dispatchContent _ c _ (by assumption) hI3

/-- The whole output is balanced and ends at depth zero. -/
def Closed (L : List YamlToken) : Prop := Good L ∧ dep L = 0

lemma BalInv_scanLoop : ∀ (fuel : Nat) (s : ScannerState) (ts : Array (Positioned YamlToken)),
    AllKeysValid s → DirInv s → FlowSync s → BalInv s → scanLoop s fuel = .ok ts →
    Closed (toks ts) := by
  intro fuel
  induction fuel with
  | zero => intro s ts _ _ _ _ h; simp [scanLoop] at h
  | succ n ih =>
    intro s ts hA hD hF hI h
    unfold scanLoop at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · simp only [Except.ok.injEq] at h; subst h
              have hU := BalInv_unwindIndents s (-1) hI
              have h1 := unwindIndents_neg_one_size s hI
              have hd0 : dep (vals (unwindIndents s (-1))) = 0 := by rw [hU.dep, h1]; rfl
              show Closed (vals ((unwindIndents s (-1)).emit .streamEnd))
              rw [vals_emit]
              exact ⟨Good_snoc hU.good (by rw [hd0]; decide) (fun _ => hd0),
                by rw [dep_append, hd0]; rfl⟩
    · rename_i s' hs'
      exact ih s' ts (scanNextToken_preserves_AllKeysValid s s' hA hs')
        (DirInv_scanNextToken s s' hA hD hs') (FlowSync_scanNextToken s s' hF hs')
        (BalInv_scanNextToken s s' hA hD hF hI hs') h

lemma BalInv_init (input : String) : BalInv ((ScannerState.mk' input).emit .streamStart) where
  good := by
    show Good ([] ++ [YamlToken.streamStart])
    exact Good_snoc (fun n => by simp) (by decide) (fun _ => rfl)
  dep := by simp [vals, toks, ScannerState.mk', ScannerState.emit, BlockBalance.dep, wt]
  cols := by intro i hi hp; simp [ScannerState.mk', ScannerState.emit] at hi; omega
  key := by intro h; simp [ScannerState.mk', ScannerState.emit] at h
  stack := by intro j hj; simp [ScannerState.mk', ScannerState.emit] at hj

lemma FlowSync_init (input : String) : FlowSync ((ScannerState.mk' input).emit .streamStart) := by
  simp [FlowSync, ScannerState.mk', ScannerState.emit]

/-- Raw scanner output is balanced. -/
lemma scan_closed_blocks (input : String) (ts : Array (Positioned YamlToken))
    (h : scan input = .ok ts) : Closed (toks ts) := by
  unfold scan at h
  have hA0 := AllKeysValid_init input
  have hD0 := DirInv_init input
  have hF0 := FlowSync_init input
  have hI0 := BalInv_init input
  generalize hs0 : (ScannerState.mk' input).emit .streamStart = s0 at *
  have hB : AllKeysValid s0.consumeBOM ∧ DirInv s0.consumeBOM ∧ FlowSync s0.consumeBOM ∧
      BalInv s0.consumeBOM :=
    ⟨AllKeysValid_mono _ _ hA0 (consumeBOM_preserves_simpleKey _)
        (consumeBOM_preserves_simpleKeyStack _) (by simp [consumeBOM_preserves_tokens])
        (fun i hi => by simp [consumeBOM_preserves_tokens]),
      DirInv_consumeBOM _ hA0 hD0,
      by unfold FlowSync at *
         simp only [ScannerState.consumeBOM, ScannerState.advance]
         repeat' split
         all_goals exact hF0,
      BalInv.ofFields s0 _ (consumeBOM_preserves_tokens s0) (consumeBOM_indents s0)
        (Or.inl (by simp [ScannerState.consumeBOM, advance_preserves_directivesPresent]))
        (Or.inl (consumeBOM_preserves_simpleKey s0)) (consumeBOM_preserves_simpleKeyStack s0) hI0⟩
  subst hs0
  have hall : (fun sB => AllKeysValid sB ∧ DirInv sB ∧ FlowSync sB ∧ BalInv sB)
      (match (ScannerState.mk' input).emit .streamStart |>.peek? with
        | some '\uFEFF' => ((ScannerState.mk' input).emit .streamStart).consumeBOM
        | _ => (ScannerState.mk' input).emit .streamStart) := by
    split
    · exact hB
    · exact ⟨hA0, hD0, hF0, hI0⟩
  exact BalInv_scanLoop _ _ ts hall.1 hall.2.1 hall.2.2.1 hall.2.2.2 h

/-! ### Dropping the placeholders -/

lemma dep_filter_flat (L : List YamlToken) (p : YamlToken → Bool)
    (hp : ∀ t, p t = false → wt t = 0) : dep (L.filter p) = dep L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ite_false]
      rw [ih]; simp [dep, hp a hpa]
    · simp only [ite_true]
      simp only [dep, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

lemma dep_drop (L : List YamlToken) (n : Nat) : dep L = dep (L.take n) + dep (L.drop n) := by
  rw [← dep_append, List.take_append_drop]

/-- Filtering out weightless non-boundary tokens keeps the balance. -/
lemma Closed_filter (p : YamlToken → Bool) (hp : ∀ t, p t = false → flat t = true) :
    ∀ L : List YamlToken, Closed L → Closed (L.filter p) := by
  intro L ⟨hG, hd⟩
  have hw : ∀ t, p t = false → wt t = 0 := fun t ht => flat_wt (hp t ht)
  refine ⟨?_, by rw [dep_filter_flat L p hw]; exact hd⟩
  -- every prefix of the filtered list is the filter of a prefix
  have key : ∀ (L : List YamlToken) (n : Nat), ∃ m, (L.filter p).take n = (L.take m).filter p ∧
      ∀ t, (L.filter p)[n]? = some t → L[m]? = some t := by
    intro L
    induction L with
    | nil => intro n; exact ⟨0, by simp, by simp⟩
    | cons a L ih =>
      intro n
      cases hpa : p a
      · obtain ⟨m, h1, h2⟩ := ih n
        refine ⟨m + 1, by simp [hpa, h1], fun t ht => ?_⟩
        simp only [List.filter_cons, hpa, Bool.false_eq_true, ite_false] at ht
        simpa using h2 t ht
      · cases n with
        | zero =>
          refine ⟨0, by simp, fun t ht => ?_⟩
          simpa [List.filter_cons, hpa] using ht
        | succ n =>
          obtain ⟨m, h1, h2⟩ := ih n
          refine ⟨m + 1, by simp [hpa, h1], fun t ht => ?_⟩
          simp only [List.filter_cons, hpa, ite_true, List.getElem?_cons_succ] at ht
          simpa using h2 t ht
  intro n
  obtain ⟨m, h1, h2⟩ := key L n
  rw [h1, dep_filter_flat _ p hw]
  exact ⟨(hG m).1, fun t ht hb => (hG m).2 t (h2 t ht) hb⟩

/-- `scanFiltered` output is balanced. -/
lemma scanFiltered_closed_blocks (input : String) (ts : Array (Positioned YamlToken))
    (h : scanFiltered input = .ok ts) : Closed (toks ts) := by
  unfold scanFiltered at h
  split at h
  · rename_i ts0 h0
    simp only [Except.ok.injEq] at h; subst h
    rw [toks_filter]
    exact Closed_filter nonPh (fun t ht => by cases t <;> simp_all [nonPh, flat, wt, bnd]) _
      (scan_closed_blocks input ts0 h0)
  · contradiction

end L4YAML.Proofs.BlockBalance
