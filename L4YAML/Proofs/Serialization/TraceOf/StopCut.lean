/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop

/-!
# The block scalar's stop without the text behind it

`blockScalarStop` reads ahead: the indentation digit, the detected indentation, then the loop's
stop.  Removing the text behind the stop, at a line start, leaves the stop where it was.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

open L4YAML L4YAML.Surface L4YAML.CharPredicates

public section

lemma brk_cases {c : Char} (h : isLineBreakBool c = true) : c = '\n' ∨ c = '\r' := by
  simpa [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] using h

lemma tw_app {p : Char → Bool} {b : Char} (hb : p b = false) (L X : List Char) :
    (L ++ b :: X).takeWhile p = L.takeWhile p := by
  induction L with
  | nil => simp [List.takeWhile_cons, hb]
  | cons a L ih => simp only [List.cons_append, List.takeWhile_cons, ih]

lemma dw_app {p : Char → Bool} {b : Char} (hb : p b = false) (L X : List Char)
    (h : L.dropWhile p ≠ []) : (L ++ b :: X).dropWhile p = L.dropWhile p ++ b :: X := by
  induction L with
  | nil => exact absurd rfl h
  | cons a L ih =>
    simp only [List.cons_append, List.dropWhile_cons] at h ⊢
    split
    · rename_i ha; rw [if_pos ha] at h; exact ih h
    · rfl

lemma dw_all {p : Char → Bool} {b : Char} (hb : p b = false) (L X : List Char)
    (h : L.dropWhile p = []) : (L ++ b :: X).dropWhile p = b :: X := by
  induction L with
  | nil => simp [List.dropWhile_cons, hb]
  | cons a L ih =>
    simp only [List.cons_append, List.dropWhile_cons] at h ⊢
    split
    · rename_i ha; rw [if_pos ha] at h; exact ih h
    · rename_i ha; rw [if_neg ha] at h; exact absurd h (List.cons_ne_nil _ _)

lemma afterBreak_suffix (c : Char) (rest : List Char) : afterBreak c rest <:+ rest := by
  unfold afterBreak; split
  · exact List.suffix_cons _ _
  · exact List.suffix_refl _

lemma afterBreak_of_ne {b : Char} {X : List Char} (h : ¬ (b = '\r' ∧ X.head? = some '\n')) :
    afterBreak b X = X := by
  unfold afterBreak; split
  · exact absurd ⟨rfl, rfl⟩ h
  · rfl

/-- A break's `⏎` is behind it, or the cut split a `CR ⏎`. -/
lemma afterBreak_append (b : Char) (A B : List Char) :
    afterBreak b (A ++ B) = afterBreak b A ++ B ∨
      (A = [] ∧ (afterBreak b B).length < B.length) := by
  by_cases h : b = '\r' ∧ (A ++ B).head? = some '\n'
  · obtain ⟨rfl, h⟩ := h
    cases A with
    | nil =>
      cases B with
      | nil => cases h
      | cons x B => cases h; exact Or.inr ⟨rfl, by simp [afterBreak]⟩
    | cons a A => cases h; exact Or.inl rfl
  · left
    rw [afterBreak_of_ne h, afterBreak_of_ne]
    rintro ⟨rfl, h2⟩
    cases A with
    | nil => cases h2
    | cons a A => cases h2; exact h ⟨rfl, rfl⟩

lemma split_line (A : List Char) :
    (∀ x ∈ A, isLineBreakBool x = false) ∨
      ∃ L b A', A = L ++ b :: A' ∧ (∀ x ∈ L, isLineBreakBool x = false) ∧
        isLineBreakBool b = true := by
  induction A with
  | nil => left; simp
  | cons a A ih =>
    by_cases ha : isLineBreakBool a = true
    · exact Or.inr ⟨[], a, A, rfl, by simp, ha⟩
    · rcases ih with h | ⟨L, b, A', rfl, hL, hb⟩
      · left; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using ha
        · exact h x hx
      · refine Or.inr ⟨a :: L, b, A', rfl, ?_, hb⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using ha
        · exact hL x hx

/-- The text ends a line: it is empty or its last character is a break. -/
@[expose] def EndsLine (A : List Char) : Prop := ∀ x, A.getLast? = some x → isLineBreakBool x = true

lemma EndsLine.after {L A' : List Char} {b : Char} (h : EndsLine (L ++ b :: A')) :
    EndsLine (afterBreak b A') := by
  intro x hx
  apply h
  have h2 : A'.getLast? = some x := by
    by_cases h' : b = '\r' ∧ A'.head? = some '\n'
    · obtain ⟨rfl, h'⟩ := h'
      cases A' with
      | nil => cases h'
      | cons a A'' =>
        cases h'
        cases A'' with
        | nil => cases hx
        | cons _ _ => rw [List.getLast?_cons_cons]; exact hx
    · rwa [afterBreak_of_ne h'] at hx
  cases A' with
  | nil => cases h2
  | cons a A'' => simp [List.getLast?_append, List.getLast?_cons_cons, h2]

lemma doc_head {a : Char} {cs : List Char} (h : docBoundaryAt (a :: cs) = true) :
    a = '-' ∨ a = '.' := by
  rcases cs with _ | ⟨b, _ | ⟨c, r⟩⟩ <;> simp [docBoundaryAt] at h
  rcases h with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
  · exact Or.inl h.1
  · exact Or.inr h.1

lemma doc_line {L : List Char} {b : Char} (hL : ∀ x ∈ L, isLineBreakBool x = false)
    (hb : isLineBreakBool b = true) (X : List Char) :
    docBoundaryAt (L ++ b :: X) = docBoundaryAt (L ++ [b]) := by
  rcases brk_cases hb with rfl | rfl <;>
  rcases L with _ | ⟨a, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, L⟩⟩⟩⟩ <;>
  rcases X with _ | ⟨x1, _ | ⟨x2, X⟩⟩ <;> simp [docBoundaryAt]

lemma loop_nil (k col : Nat) : blockLoopStop k [] col = ⟨[], col⟩ := by
  rw [blockLoopStop_eq]; simp [docBoundaryAt]

/-- The loop stops inside the text it reads, and where it does not move it keeps the column. -/
lemma loop_suffix (k : Nat) : ∀ (N : Nat) (cs : List Char) (col : Nat), cs.length ≤ N →
    (blockLoopStop k cs col).chars <:+ cs ∧
      ((blockLoopStop k cs col).chars.length = cs.length → (blockLoopStop k cs col).col = col) := by
  intro N
  induction N with
  | zero =>
    intro cs col h
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rw [loop_nil]; simp
  | succ N ih =>
    intro cs col h
    rw [blockLoopStop_eq]
    split
    · simp
    · split
      · rename_i hd
        refine ⟨List.nil_suffix, fun h0 => ?_⟩
        have : cs = [] := List.length_eq_zero_iff.mp (by simpa using h0.symm)
        subst this; simp
      · rename_i c rest hd
        have s1 : (c :: rest) <:+ cs := hd ▸ List.drop_suffix _ _
        have l1 := s1.length_le; simp only [List.length_cons] at l1
        have rc : ∀ (b : Char) (r : List Char), r.length < cs.length →
            (blockLoopStop k (afterBreak b r) 0).chars.length < cs.length := fun b r hr =>
          Nat.lt_of_le_of_lt (Nat.le_trans (ih (afterBreak b r) 0 (by
            have := afterBreak_length_le b r; omega)).1.length_le
              (afterBreak_length_le b r)) hr
        split
        · refine ⟨(ih _ 0 (by have := afterBreak_length_le c rest; omega)).1.trans
            ((afterBreak_suffix c rest).trans ((List.suffix_cons _ _).trans s1)), fun h0 => ?_⟩
          have := rc c rest (by omega); omega
        · split
          · simp
          · split
            · rename_i hd2
              refine ⟨List.nil_suffix, fun h0 => ?_⟩
              have : cs = [] := List.length_eq_zero_iff.mp (by simpa using h0.symm)
              subst this; simp at hd
            · rename_i b rest' hd2
              have s2 : (b :: rest') <:+ (c :: rest) := hd2 ▸ List.dropWhile_suffix _
              have l2 := s2.length_le; simp only [List.length_cons] at l2
              split
              · refine ⟨(ih _ 0 (by have := afterBreak_length_le b rest'; omega)).1.trans
                  ((afterBreak_suffix b rest').trans ((List.suffix_cons _ _).trans
                    (s2.trans s1))), fun h0 => ?_⟩
                have := rc b rest' (by omega); omega
              · split
                · simp
                · rename_i hne
                  refine ⟨s2.trans s1, fun h0 => ?_⟩
                  exfalso
                  simp only [List.length_cons] at h0
                  have e1 : rest'.length = rest.length := by omega
                  have : ((c :: rest).takeWhile blockContentChar).length +
                      ((c :: rest).dropWhile blockContentChar).length = (c :: rest).length := by
                    rw [← List.length_append, List.takeWhile_append_dropWhile]
                  rw [hd2] at this; simp only [List.length_cons] at this
                  have : ((c :: rest).takeWhile blockContentChar).length = 0 := by omega
                  exact hne (by simpa using this)

/-- A line the loop reads: it stops inside it, or goes on behind its break. -/
lemma loop_line (k : Nat) {L : List Char} {b : Char} (col : Nat)
    (hL : ∀ x ∈ L, isLineBreakBool x = false) (hb : isLineBreakBool b = true) :
    (∃ L₂ c, ∀ X, blockLoopStop k (L ++ b :: X) col = ⟨L₂ ++ b :: X, c⟩) ∨
      (∀ X, blockLoopStop k (L ++ b :: X) col = blockLoopStop k (afterBreak b X) 0) := by
  have bsp : (b == ' ') = false := by rcases brk_cases hb with rfl | rfl <;> decide
  have bcc : blockContentChar b = false := by simp [blockContentChar, hb]
  have tw : ∀ X, (L ++ b :: X).takeWhile (· == ' ') = L.takeWhile (· == ' ') :=
    tw_app (p := (· == ' ')) bsp L
  have jl : min k (L.takeWhile (· == ' ')).length ≤ L.length :=
    Nat.le_trans (Nat.min_le_right _ _) (List.takeWhile_sublist _).length_le
  have dr : ∀ X, (L ++ b :: X).drop (min k (L.takeWhile (· == ' ')).length) =
      L.drop (min k (L.takeWhile (· == ' ')).length) ++ b :: X := fun X =>
    List.drop_append_of_le_length jl
  by_cases hD : (col == 0 && docBoundaryAt (L ++ [b])) = true
  · refine Or.inl ⟨L, col, fun X => ?_⟩
    rw [blockLoopStop_eq, doc_line hL hb X, if_pos hD]
  · cases hM : L.drop (min k (L.takeWhile (· == ' ')).length) with
    | nil =>
      refine Or.inr fun X => ?_
      rw [blockLoopStop_eq, doc_line hL hb X, if_neg hD]
      simp only [tw, dr, hM, List.nil_append, hb, ↓reduceIte]
    | cons c r =>
      have hc : isLineBreakBool c = false :=
        hL c (List.mem_of_mem_drop (hM ▸ List.mem_cons_self))
      by_cases hk : min k (L.takeWhile (· == ' ')).length < k
      · refine Or.inl ⟨L, col, fun X => ?_⟩
        rw [blockLoopStop_eq, doc_line hL hb X, if_neg hD]
        simp only [tw, dr, hM, List.cons_append, hc, Bool.false_eq_true, ↓reduceIte, hk]
      · have tw2 : ∀ X, (c :: (r ++ b :: X)).takeWhile blockContentChar =
            (c :: r).takeWhile blockContentChar := fun X => tw_app bcc (c :: r) X
        cases hN : (c :: r).dropWhile blockContentChar with
        | nil =>
          refine Or.inr fun X => ?_
          have d2 : (c :: (r ++ b :: X)).dropWhile blockContentChar = b :: X :=
            dw_all bcc (c :: r) X hN
          rw [blockLoopStop_eq, doc_line hL hb X, if_neg hD]
          simp only [tw, dr, hM, List.cons_append, hc, Bool.false_eq_true, ↓reduceIte, hk, d2, hb]
        | cons b' r' =>
          have d2 : ∀ X, (c :: (r ++ b :: X)).dropWhile blockContentChar = b' :: (r' ++ b :: X) :=
            fun X => by
              have := dw_app bcc (c :: r) X (by rw [hN]; exact List.cons_ne_nil _ _)
              rw [hN] at this; exact this
          have hb' : isLineBreakBool b' = false :=
            hL b' (List.mem_of_mem_drop (hM ▸ (List.dropWhile_suffix _).subset
              (hN ▸ List.mem_cons_self)))
          by_cases he : ((c :: r).takeWhile blockContentChar).isEmpty = true
          · refine Or.inl ⟨L, col, fun X => ?_⟩
            rw [blockLoopStop_eq, doc_line hL hb X, if_neg hD]
            simp only [tw, dr, hM, List.cons_append, hc, Bool.false_eq_true, ↓reduceIte, hk, d2,
              hb', tw2, he]
          · refine Or.inl ⟨b' :: r', col + min k (L.takeWhile (· == ' ')).length +
              ((c :: r).takeWhile blockContentChar).length, fun X => ?_⟩
            rw [blockLoopStop_eq, doc_line hL hb X, if_neg hD]
            simp only [tw, dr, hM, List.cons_append, hc, Bool.false_eq_true, ↓reduceIte, hk, d2,
              hb', tw2, he]

lemma dw_nil {p : Char → Bool} {L : List Char} (hL : ∀ x ∈ L, p x = true) :
    L.dropWhile p = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.dropWhile_cons, if_pos (hL a List.mem_cons_self)]
    exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)

lemma dw_nil_imp {p : Char → Bool} {L : List Char} (h : L.dropWhile p = []) :
    ∀ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · rename_i ha
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih h x hx
    · cases h

lemma dw_spaces {L : List Char} (hL : ∀ x ∈ L, x = ' ') : L.dropWhile (· == ' ') = [] :=
  dw_nil fun x hx => by simp [hL x hx]

lemma tw_spaces {L : List Char} (hL : ∀ x ∈ L, x = ' ') : L.takeWhile (· == ' ') = L := by
  have := List.takeWhile_append_dropWhile (p := (· == ' ')) (l := L)
  rw [dw_spaces hL, List.append_nil] at this; exact this

/-- A blank line: the loop goes on behind its break, at every indentation. -/
lemma loop_blank {L : List Char} {b : Char} (hL : ∀ x ∈ L, x = ' ')
    (hb : isLineBreakBool b = true) (k : Nat) (X : List Char) (col : Nat) :
    blockLoopStop k (L ++ b :: X) col = blockLoopStop k (afterBreak b X) 0 := by
  have hL' : ∀ x ∈ L, isLineBreakBool x = false := fun x hx => by rw [hL x hx]; decide
  rcases loop_line k col hL' hb with ⟨L₂, c, h⟩ | h
  · exfalso
    have bsp : (b == ' ') = false := by rcases brk_cases hb with rfl | rfl <;> decide
    have bcc : blockContentChar b = false := by simp [blockContentChar, hb]
    have h0 := h []
    rw [blockLoopStop_eq] at h0
    have nd : docBoundaryAt (L ++ [b]) = false := by
      cases L with
      | nil =>
        cases hd : docBoundaryAt ([] ++ [b]) with
        | false => rfl
        | true => rcases doc_head hd with rfl | rfl <;> simp [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at hb
      | cons a L =>
        cases hd : docBoundaryAt (a :: L ++ [b]) with
        | false => rfl
        | true =>
          have := hL a List.mem_cons_self
          rcases doc_head hd with rfl | rfl <;> cases this
    rw [nd, Bool.and_false] at h0
    simp only [Bool.false_eq_true, ↓reduceIte, tw_app (p := (· == ' ')) bsp L [], tw_spaces hL] at h0
    rw [List.drop_append_of_le_length (Nat.min_le_right _ _)] at h0
    cases hM : L.drop (min k L.length) with
    | nil =>
      rw [hM] at h0
      simp only [List.nil_append, hb, ↓reduceIte] at h0
      have := (loop_suffix k _ (afterBreak b []) 0 (Nat.le_refl _)).1
      rw [h0] at this
      have := this.length_le
      simp [afterBreak] at this
    | cons c r =>
      rw [hM] at h0
      have hmem : ∀ x ∈ c :: r, x = ' ' := fun x hx => hL x (List.mem_of_mem_drop (hM ▸ hx))
      have hc : isLineBreakBool c = false := by rw [hmem c List.mem_cons_self]; decide
      have hk : ¬ min k L.length < k := by
        intro hk
        have : (L.drop (min k L.length)).length = 0 := by
          rw [List.length_drop]; omega
        rw [hM] at this; simp at this
      have call : (c :: r).dropWhile blockContentChar = [] := by
        exact dw_nil fun x hx => by rw [hmem x hx]; decide
      have d2 : (c :: (r ++ [b])).dropWhile blockContentChar = [b] := dw_all bcc (c :: r) [] call
      simp only [List.cons_append, hc, Bool.false_eq_true, ↓reduceIte, hk, d2, hb] at h0
      have := (loop_suffix k _ (afterBreak b []) 0 (Nat.le_refl _)).1
      rw [h0] at this
      have := this.length_le
      simp [afterBreak] at this
  · exact h X

lemma app_cancel {P Q B : List Char} {c c' : Nat} (h : (⟨P ++ B, c⟩ : SurfPos) = ⟨Q ++ B, c'⟩) :
    (⟨P, c⟩ : SurfPos) = ⟨Q, c'⟩ := by
  simp only [SurfPos.mk.injEq] at h
  rw [List.append_cancel_right h.1, h.2]

lemma loop_stay {k : Nat} {B P : List Char} {col c : Nat}
    (h : blockLoopStop k B col = ⟨P ++ B, c⟩) : P = [] ∧ c = col := by
  have h1 := loop_suffix k _ B col (Nat.le_refl _)
  rw [h] at h1
  have hl := h1.1.length_le
  simp only [List.length_append] at hl
  have hP : P = [] := List.length_eq_zero_iff.mp (by omega)
  subst hP
  exact ⟨rfl, h1.2 rfl⟩

/-- The loop at a fixed indentation, without the text behind its stop. -/
lemma loop_cut (k : Nat) (B : List Char) : ∀ (N : Nat) (A : List Char), A.length ≤ N →
    EndsLine A → ∀ (col : Nat) (P : List Char) (c : Nat),
      blockLoopStop k (A ++ B) col = ⟨P ++ B, c⟩ → blockLoopStop k A col = ⟨P, c⟩ := by
  intro N
  induction N with
  | zero =>
    intro A hA _ col P c h
    have : A = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    obtain ⟨rfl, rfl⟩ := loop_stay h
    exact loop_nil _ _
  | succ N ih =>
    intro A hA hE col P c h
    rcases split_line A with hn | ⟨L, b, A', rfl, hL, hb⟩
    · cases hA' : A.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at hA'; subst hA'
        obtain ⟨rfl, rfl⟩ := loop_stay h
        exact loop_nil _ _
      | some x =>
        have := hE x hA'
        rw [hn x (List.mem_of_getLast? hA')] at this; cases this
    · rw [List.append_assoc, List.cons_append] at h
      rcases loop_line k col hL hb with ⟨L₂, c₀, hh⟩ | hh
      · rw [hh] at h
        rw [hh]
        exact app_cancel (B := B) (by simpa using h)
      · rw [hh] at h
        rw [hh]
        rcases afterBreak_append b A' B with e | ⟨rfl, e⟩
        · rw [e] at h
          exact ih _ (by
            have := afterBreak_length_le b A'
            simp only [List.length_append, List.length_cons] at hA; omega) hE.after 0 P c h
        · exfalso
          have h1 := (loop_suffix k _ (afterBreak b ([] ++ B)) 0 (Nat.le_refl _)).1
          rw [h] at h1
          have := h1.length_le
          simp only [List.length_append, List.nil_append] at this; omega

lemma auto_nil (n col w : Nat) : blockAutoIndent n [] col w = some (max n (max w col)) := by
  rw [blockAutoIndent_eq]; simp

/-- A blank line: the detection goes on behind its break. -/
lemma auto_blank (n : Nat) {L : List Char} {b : Char} (hL : ∀ x ∈ L, x = ' ')
    (hb : isLineBreakBool b = true) (X : List Char) (col w : Nat) :
    blockAutoIndent n (L ++ b :: X) col w =
      blockAutoIndent n (afterBreak b X) 0 (max w (col + L.length)) := by
  have bsp : (b == ' ') = false := by rcases brk_cases hb with rfl | rfl <;> decide
  have bt : (b == '\t') = false := by rcases brk_cases hb with rfl | rfl <;> decide
  rw [blockAutoIndent_eq, dw_all (p := (· == ' ')) bsp L X (dw_spaces hL),
    tw_app (p := (· == ' ')) bsp L X, tw_spaces hL]
  simp only [bt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hb]

/-- A line with content: the detection does not read behind it. -/
lemma auto_line (n : Nat) {L : List Char} {b : Char} (hL : ∀ x ∈ L, isLineBreakBool x = false)
    (hb : isLineBreakBool b = true) (hne : ¬ ∀ x ∈ L, x = ' ') (X X' : List Char) (col w : Nat) :
    blockAutoIndent n (L ++ b :: X) col w = blockAutoIndent n (L ++ b :: X') col w := by
  have bsp : (b == ' ') = false := by rcases brk_cases hb with rfl | rfl <;> decide
  have hd : L.dropWhile (· == ' ') ≠ [] := by
    intro h
    apply hne
    intro x hx
    simpa using dw_nil_imp h x hx
  cases hM : L.dropWhile (· == ' ') with
  | nil => exact absurd hM hd
  | cons c r =>
    have hc : isLineBreakBool c = false :=
      hL c ((List.dropWhile_suffix _).subset (hM ▸ List.mem_cons_self))
    rw [blockAutoIndent_eq, blockAutoIndent_eq, dw_app (p := (· == ' ')) bsp L X hd,
      dw_app (p := (· == ' ')) bsp L X' hd, tw_app (p := (· == ' ')) bsp L X,
      tw_app (p := (· == ' ')) bsp L X', hM]
    simp only [List.cons_append, hc, Bool.false_eq_true, ↓reduceIte]

/-- Detection and loop together, without the text behind the stop. -/
lemma auto_cut (n : Nat) (B : List Char) : ∀ (N : Nat) (A : List Char), A.length ≤ N →
    EndsLine A → ∀ (col w k : Nat) (P : List Char) (c : Nat),
      blockAutoIndent n (A ++ B) col w = some k → blockLoopStop k (A ++ B) col = ⟨P ++ B, c⟩ →
      ∃ k', blockAutoIndent n A col w = some k' ∧ blockLoopStop k' A col = ⟨P, c⟩ := by
  intro N
  induction N with
  | zero =>
    intro A hA _ col w k P c _ h
    have : A = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    obtain ⟨rfl, rfl⟩ := loop_stay h
    exact ⟨_, auto_nil _ _ _, loop_nil _ _⟩
  | succ N ih =>
    intro A hA hE col w k P c ha h
    rcases split_line A with hn | ⟨L, b, A', rfl, hL, hb⟩
    · cases hA' : A.getLast? with
      | none =>
        rw [List.getLast?_eq_none_iff] at hA'; subst hA'
        obtain ⟨rfl, rfl⟩ := loop_stay h
        exact ⟨_, auto_nil _ _ _, loop_nil _ _⟩
      | some x =>
        have := hE x hA'
        rw [hn x (List.mem_of_getLast? hA')] at this; cases this
    · by_cases hbl : ∀ x ∈ L, x = ' '
      · rw [List.append_assoc, List.cons_append] at h ha
        rw [loop_blank hbl hb] at h
        rw [auto_blank n hbl hb] at ha
        rcases afterBreak_append b A' B with e | ⟨rfl, e⟩
        · rw [e] at h ha
          obtain ⟨k', h1, h2⟩ := ih _ (by
            have := afterBreak_length_le b A'
            simp only [List.length_append, List.length_cons] at hA; omega) hE.after 0 _ k P c ha h
          exact ⟨k', by rw [auto_blank n hbl hb]; exact h1, by rw [loop_blank hbl hb]; exact h2⟩
        · exfalso
          have h1 := (loop_suffix k _ (afterBreak b ([] ++ B)) 0 (Nat.le_refl _)).1
          rw [h] at h1
          have := h1.length_le
          simp only [List.length_append, List.nil_append] at this; omega
      · refine ⟨k, ?_, loop_cut k B _ _ (Nat.le_refl _) hE col P c h⟩
        rw [← ha, List.append_assoc, List.cons_append]
        exact auto_line n hL hb hbl _ _ col w

/-- The indentation digit is read on the header's line. -/
lemma digit_line {L : List Char} {b : Char} (hb : isLineBreakBool b = true) (X X' : List Char) :
    ∀ (fuel : Nat) (chomp : Bool) (off : Option Nat),
      blockHeaderDigit chomp off fuel (L ++ b :: X) = blockHeaderDigit chomp off fuel (L ++ b :: X') := by
  induction L with
  | nil =>
    intro fuel chomp off
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rcases brk_cases hb with rfl | rfl <;> simp [blockHeaderDigit]
  | cons a L ih =>
    intro fuel chomp off
    cases fuel with
    | zero => rfl
    | succ fuel => simp only [List.cons_append, blockHeaderDigit, ih]

lemma afterLine_line {L : List Char} {b : Char} (hL : ∀ x ∈ L, isLineBreakBool x = false)
    (hb : isLineBreakBool b = true) (X : List Char) (col : Nat) :
    afterLine ⟨L ++ b :: X, col⟩ = ⟨afterBreak b X, 0⟩ := by
  unfold afterLine
  simp only
  rw [dw_all (p := fun c => !isLineBreakBool c) (by simp [hb]) L X
    (dw_nil fun x hx => by simp [hL x hx])]

lemma suffix_split {l A B : List Char} (h : l <:+ A ++ B) (hl : B.length ≤ l.length) :
    ∃ P, l = P ++ B := by
  obtain ⟨pre, e⟩ := h
  have hp : pre.length ≤ A.length := by
    have := congrArg List.length e; simp only [List.length_append] at this; omega
  refine ⟨A.drop pre.length, ?_⟩
  have := congrArg (List.drop pre.length) e
  rw [List.drop_left, List.drop_append_of_le_length hp] at this
  exact this

lemma stop_eq (n : Nat) (h0 : Char) (rest : List Char) (col : Nat) (p : SurfPos) :
    blockScalarStop n ⟨h0 :: rest, col⟩ = some p ↔
      ∃ k, (match blockHeaderDigit false none 2 rest with
          | some d => some (n + d - 1)
          | none => blockAutoIndent n (afterLine ⟨rest, col + 1⟩).chars
              (afterLine ⟨rest, col + 1⟩).col 0) = some k ∧
        blockLoopStop k (afterLine ⟨rest, col + 1⟩).chars (afterLine ⟨rest, col + 1⟩).col = p ∧
        BlockScalarStopAt p := by
  simp only [blockScalarStop, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    split at h
    · rename_i hs; cases h; exact ⟨k, hk, rfl, hs⟩
    · cases h
  · rintro ⟨k, hk, rfl, hs⟩
    exact ⟨k, hk, by rw [if_pos hs]⟩

/-- **The stop without the text behind it.**  `R` ends a line and holds the header's line; `B` is
    the removed text, at or behind the stop. -/
lemma blockScalarStop_cut_list {n : Nat} {h0 : Char} {R B : List Char} {col : Nat} {p : SurfPos}
    (hE : EndsLine R) (hR : R ≠ []) (h : blockScalarStop n ⟨h0 :: (R ++ B), col⟩ = some p)
    (ht : B.length ≤ p.chars.length) :
    ∃ P, p.chars = P ++ B ∧
      (BlockScalarStopAt ⟨P, p.col⟩ → blockScalarStop n ⟨h0 :: R, col⟩ = some ⟨P, p.col⟩) := by
  rcases split_line R with hn | ⟨L, b, X', rfl, hL, hb⟩
  · exfalso
    cases hR' : R.getLast? with
    | none => rw [List.getLast?_eq_none_iff] at hR'; exact hR hR'
    | some x =>
      have := hE x hR'
      rw [hn x (List.mem_of_getLast? hR')] at this; cases this
  · rw [stop_eq] at h
    obtain ⟨k, hk, hp, -⟩ := h
    rw [List.append_assoc, List.cons_append] at hk hp
    rw [afterLine_line hL hb] at hk hp
    simp only at hk hp
    have hs := (loop_suffix k _ (afterBreak b (X' ++ B)) 0 (Nat.le_refl _)).1
    rw [hp] at hs
    rcases afterBreak_append b X' B with e | ⟨rfl, e⟩
    · rw [e] at hs hk hp
      obtain ⟨P, hP⟩ := suffix_split hs ht
      obtain ⟨pc, pcol⟩ := p
      simp only at hP; subst hP
      refine ⟨P, rfl, fun hst => ?_⟩
      rw [stop_eq, afterLine_line hL hb]
      simp only
      rw [digit_line hb X' (X' ++ B)]
      cases hd : blockHeaderDigit false none 2 (L ++ b :: (X' ++ B)) with
      | some d =>
        rw [hd] at hk
        simp only [Option.some.injEq] at hk
        exact ⟨k, hk ▸ rfl, loop_cut k B _ _ (Nat.le_refl _) hE.after 0 P pcol hp, hst⟩
      | none =>
        rw [hd] at hk
        simp only at hk
        obtain ⟨k', h1, h2⟩ := auto_cut n B _ _ (Nat.le_refl _) hE.after 0 0 k P pcol hk hp
        exact ⟨k', h1, h2, hst⟩
    · exfalso
      have := hs.length_le
      simp only [List.nil_append] at this; omega

lemma afterLine_suffix (s : SurfPos) : (afterLine s).chars <:+ s.chars := by
  unfold afterLine
  split
  · exact List.nil_suffix
  · rename_i c rest h
    exact (afterBreak_suffix c rest).trans ((List.suffix_cons _ _).trans
      (h ▸ List.dropWhile_suffix _))

lemma blockScalarStop_suffix {n : Nat} {h0 : Char} {rest : List Char} {col : Nat} {p : SurfPos}
    (h : blockScalarStop n ⟨h0 :: rest, col⟩ = some p) : p.chars <:+ rest ∧ BlockScalarStopAt p := by
  rw [stop_eq] at h
  obtain ⟨k, -, rfl, hs⟩ := h
  exact ⟨(loop_suffix k _ _ _ (Nat.le_refl _)).1.trans (afterLine_suffix _), hs⟩

end

end L4YAML.Proofs.Serialization.TraceOf
