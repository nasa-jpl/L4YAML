/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.Scanner.BlockBalance

@[expose] public section Blanket

/-!
# No two adjacent anchors, no two adjacent tags, in the scanner's output

7.7 `parse_iff_grammar`, leg `shape`, accepted side: `PropsShaped` of `scanFiltered`'s output.
-/

set_option autoImplicit false

namespace L4YAML.Proofs.PropsAdjacent

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns

/-! ## §1 The list reading -/

/-- 1 for an anchor, 2 for a tag, 0 otherwise. -/
def kind : YamlToken → Nat
  | .anchor .. => 1
  | .tag .. => 2
  | _ => 0

/-- The kind of the last real token, `k` when there is none. -/
def lk (k : Nat) : List YamlToken → Nat
  | [] => k
  | t :: r => if nonPh t then lk (kind t) r else lk k r

/-- No property directly follows one of its kind, placeholders skipped; `k` is the kind in front. -/
def cl (k : Nat) : List YamlToken → Bool
  | [] => true
  | t :: r => if nonPh t then (kind t == 0 || kind t != k) && cl (kind t) r else cl k r

lemma lk_append (k : Nat) (a b : List YamlToken) : lk k (a ++ b) = lk (lk k a) b := by
  induction a generalizing k with
  | nil => rfl
  | cons t r ih => simp only [List.cons_append, lk]; split <;> exact ih _

lemma cl_append (k : Nat) (a b : List YamlToken) :
    cl k (a ++ b) = (cl k a && cl (lk k a) b) := by
  induction a generalizing k with
  | nil => simp [cl, lk]
  | cons t r ih =>
    simp only [List.cons_append, cl, lk]
    split
    · rw [ih, Bool.and_assoc]
    · exact ih _

/-- Kind 0 in front is the weakest. -/
lemma cl_zero {k : Nat} {L : List YamlToken} (h : cl k L = true) : cl 0 L = true := by
  induction L generalizing k with
  | nil => rfl
  | cons t r ih =>
    simp only [cl] at h ⊢
    split
    · rename_i hn
      simp only [hn, if_true] at h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨?_, h.2⟩
      cases hk : kind t <;> simp
    · rename_i hn
      simp only [hn] at h
      exact ih h

/-- Tokens that are no property. -/
lemma cl_plain (k : Nat) (L : List YamlToken) (h : ∀ t ∈ L, kind t = 0) : cl k L = true := by
  induction L generalizing k with
  | nil => rfl
  | cons t r ih =>
    simp only [cl]
    have ht := h t (by simp)
    split
    · simp [ht, ih 0 (fun x hx => h x (by simp [hx]))]
    · exact ih k (fun x hx => h x (by simp [hx]))

lemma lk_plain_real (k : Nat) (L : List YamlToken) (t : YamlToken) (ht : nonPh t = true) :
    lk k (L ++ [t]) = kind t := by
  rw [lk_append]; simp [lk, ht]

/-- `lk` keeps its seed or forgets it. -/
lemma lk_seed (j : Nat) (M : List YamlToken) : lk j M = j ∨ ∀ j', lk j' M = lk j M := by
  induction M generalizing j with
  | nil => exact .inl rfl
  | cons t m ihm =>
    simp only [lk]
    split
    · right; intro j'; rfl
    · exact ihm j

/-- `L'` rewrites some tokens of `L` into real tokens that are no property. -/
inductive Res : List YamlToken → List YamlToken → Prop where
  | nil : Res [] []
  | cons {a b r r'} : (b = a ∨ (nonPh b = true ∧ kind b = 0)) → Res r r' → Res (a :: r) (b :: r')

lemma Res.refl (L : List YamlToken) : Res L L := by
  induction L with
  | nil => exact .nil
  | cons t r ih => exact .cons (.inl rfl) ih

lemma Res.length {L L' : List YamlToken} (h : Res L L') : L'.length = L.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

lemma Res.cl_lk {L L' : List YamlToken} (h : Res L L') (k : Nat) :
    (cl k L = true → cl k L' = true) ∧ (lk k L' = lk k L ∨ lk k L' = 0) := by
  induction h generalizing k with
  | nil => exact ⟨id, .inl rfl⟩
  | @cons a b r r' hab _ ih =>
    rcases hab with rfl | ⟨hb, hk⟩
    · simp only [cl, lk]
      split
      · exact ⟨fun h => by
          simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, (ih _).1 h.2⟩, (ih _).2⟩
      · exact ih k
    · simp only [cl, lk, hb, if_true, hk]
      have h0 := ih 0
      have key : ∀ j, lk 0 r' = lk j r ∨ lk 0 r' = 0 := by
        intro j
        rcases lk_seed 0 r' with h3 | h3
        · exact .inr h3
        · rcases (ih j).2 with h2 | h2
          · left; rw [← h3 j, h2]
          · right; rw [← h3 j, h2]
      by_cases ha : nonPh a = true
      · simp only [ha, if_true]
        refine ⟨fun h => ?_, key _⟩
        simp only [Bool.and_eq_true] at h
        simpa using h0.1 (cl_zero h.2)
      · simp only [ha]
        exact ⟨fun h => by simpa using h0.1 (cl_zero h), key _⟩

/-! ## §2 From the list reading to adjacent positions -/

lemma cl_filter (k : Nat) (L : List YamlToken) : cl k (L.filter nonPh) = cl k L := by
  induction L generalizing k with
  | nil => rfl
  | cons t r ih =>
    by_cases ht : nonPh t = true
    · simp only [List.filter_cons, ht, ite_true, cl]; rw [ih]
    · simp only [List.filter_cons, ht, cl]; exact ih k

/-- In a list of real tokens, `cl` forbids two adjacent properties of one kind. -/
lemma cl_adjacent : ∀ (L : List YamlToken) (k : Nat), (∀ t ∈ L, nonPh t = true) → cl k L = true →
    ∀ i a b, L[i]? = some a → L[i + 1]? = some b → kind a = 0 ∨ kind a ≠ kind b
  | [], _, _, _, i, a, b, ha, _ => by simp at ha
  | t :: r, k, hr, h, i, a, b, ha, hb => by
    have ht : nonPh t = true := hr t (by simp)
    simp only [cl, ht, ite_true, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      cases r with
      | nil => simp at hb
      | cons u r' =>
        simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hb
        subst hb
        have hu : nonPh u = true := hr u (by simp)
        have h2 := h.2
        simp only [cl, hu, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
        rcases h2.1 with h0 | hne
        · by_cases hk : kind t = 0
          · exact .inl hk
          · exact .inr (by omega)
        · exact .inr (fun e => hne e.symm)
    | succ n =>
      exact cl_adjacent r (kind t) (fun x hx => hr x (by simp [hx])) h.2 n a b
        (by simpa using ha) (by simpa using hb)

/-! ## §2b The reading with one key slot filled in advance -/

/-- `L`, with slot `i` read as the `.key` a later `:` writes there. -/
def ML : Option Nat → List YamlToken → List YamlToken
  | none, L => L
  | some i, L => L.set i .key

lemma Res.set_both {L R : List YamlToken} (h : Res L R) (i : Nat) (z : YamlToken) :
    Res (L.set i z) (R.set i z) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons hab _ ih =>
    cases i with
    | zero => exact .cons (.inl rfl) ‹_›
    | succ n => exact .cons hab (ih n)

lemma Res.mask {L R : List YamlToken} (h : Res L R) (m : Option Nat) : Res (ML m L) (ML m R) := by
  cases m with
  | none => exact h
  | some i => exact h.set_both i .key

lemma ML_append (m : Option Nat) (L M : List YamlToken) (h : ∀ i, m = some i → i < L.length) :
    ML m (L ++ M) = ML m L ++ M := by
  cases m with
  | none => rfl
  | some i => simp only [ML]; rw [List.set_append_left _ _ (h i rfl)]

/-- Filling a slot keeps the last real kind or clears it. -/
lemma lk_set (k : Nat) (L : List YamlToken) (i : Nat) :
    lk k (L.set i .key) = lk k L ∨ lk k (L.set i .key) = 0 := by
  induction L generalizing k i with
  | nil => exact .inl rfl
  | cons t r ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, lk]
      have h1 : nonPh YamlToken.key = true := rfl
      simp only [h1, if_true]
      have h2 : kind YamlToken.key = 0 := rfl
      rw [h2]
      rcases lk_seed 0 r with h | h
      · exact .inr h
      · left; split
        · exact (h _).symm
        · exact (h _).symm
    | succ n =>
      simp only [List.set_cons_succ, lk]
      split
      · exact ih _ n
      · exact ih _ n

lemma lk_mask (m : Option Nat) (L : List YamlToken) : lk 0 (ML m L) = lk 0 L ∨ lk 0 (ML m L) = 0 := by
  cases m with
  | none => exact .inl rfl
  | some i => exact lk_set 0 L i

/-- A step that rewrites slots and appends non-properties keeps the reading. -/
lemma cl_step {m : Option Nat} {V R M : List YamlToken} (hc : cl 0 (ML m V) = true)
    (hR : Res V R) (hM : ∀ t ∈ M, kind t = 0) (hm : ∀ i, m = some i → i < V.length) :
    cl 0 (ML m (R ++ M)) = true := by
  rw [ML_append m R M (fun i hi => by rw [hR.length]; exact hm i hi), cl_append,
    ((hR.mask m).cl_lk 0).1 hc, cl_plain _ M hM]; rfl

/-- One real token appended: clean when it is no property or differs from the kind in front. -/
lemma cl_push {W : List YamlToken} {t : YamlToken} (hc : cl 0 W = true)
    (h : kind t = 0 ∨ kind t ≠ lk 0 W) : cl 0 (W ++ [t]) = true := by
  rw [cl_append, hc]
  simp only [cl, Bool.true_and]
  split
  · rcases h with h | h
    · simp [h]
    · simp [h]
  · rfl

/-! ## §3 What one scanner step does to the token values -/

section Steps

/-- One slot rewritten into a real token that is no property. -/
lemma Res.set (L : List YamlToken) (i : Nat) (y : YamlToken) (hy : nonPh y = true)
    (hk : kind y = 0) : Res L (L.set i y) := by
  induction L generalizing i with
  | nil => exact .nil
  | cons t r ih =>
    cases i with
    | zero => exact .cons (.inr ⟨hy, hk⟩) (Res.refl r)
    | succ n => exact .cons (.inl rfl) (ih n)

lemma Res.trans {a b c : List YamlToken} (h : Res a b) (h2 : Res b c) : Res a c := by
  induction h generalizing c with
  | nil => cases h2; exact .nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' =>
      refine .cons ?_ (ih h2')
      rcases hbc with rfl | hbc
      · exact hab
      · exact .inr hbc

/-- `b` extends `a` by tokens that are no property. -/
def PlainExt (a b : ScannerState) : Prop :=
  ∃ M, vals b = vals a ++ M ∧ ∀ t ∈ M, kind t = 0

lemma PlainExt.refl (a : ScannerState) : PlainExt a a := ⟨[], by simp, by simp⟩

lemma PlainExt.ofTokens {a b : ScannerState} (h : b.tokens = a.tokens) : PlainExt a b :=
  ⟨[], by simp [vals, h], by simp⟩

lemma unwindIndents_plainExt (s : ScannerState) (col : Int) : PlainExt s (unwindIndents s col) := by
  obtain ⟨M, hv, hM⟩ := unwindIndents_vals s col
  exact ⟨M, hv, fun t ht => by rw [hM t ht]; rfl⟩

/-- Preprocessing appends `.blockEnd`s, then nothing or one saved key's two placeholders. -/
def PreExt (a b : ScannerState) : Prop :=
  ∃ E P, vals b = vals a ++ E ++ P ∧ (∀ t ∈ E, t = .blockEnd) ∧
    (P = [] ∨ P = [.placeholder, .placeholder])

lemma PreExt.plainExt {a b : ScannerState} (h : PreExt a b) : PlainExt a b := by
  obtain ⟨E, P, hv, hE, hP⟩ := h
  refine ⟨E ++ P, by rw [hv, List.append_assoc], fun t ht => ?_⟩
  rcases List.mem_append.mp ht with h | h
  · rw [hE t h]; rfl
  · rcases hP with rfl | rfl
    · simp at h
    · simp at h; subst h; rfl

lemma preprocess_preExt {s s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (s_prep, c))) : PreExt s s_prep := by
  obtain ⟨s_u, s_skip, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h1 : vals s_skip = vals s := by
    simp [vals, L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s s_skip hsk]
  have h2 : ∃ E, vals s_u = vals s ++ E ∧ ∀ t ∈ E, t = .blockEnd := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [h1], by simp⟩
    · obtain ⟨M, hv, hM⟩ := unwindIndents_vals s_skip s_skip.col
      exact ⟨M, by rw [← h1]; exact hv, hM⟩
  obtain ⟨E, hE, hEb⟩ := h2
  have h3 : vals (closeStaleExplicitKey (saveSimpleKey s_u)) = vals (saveSimpleKey s_u) := by
    simp [vals]
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases s_u with ⟨ht, -⟩ | ⟨ht, -⟩
  · exact ⟨E, [], by rw [h3]; simp [vals, ht] at hE ⊢; exact hE, hEb, .inl rfl⟩
  · refine ⟨E, [.placeholder, .placeholder], ?_, hEb, .inr rfl⟩
    rw [h3, ← hE]; simp [vals, toks, ht]

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

lemma kind_of_not_prop {t : YamlToken} (h : t.isNodeProperty = false) : kind t = 0 := by
  cases t <;> simp_all [kind, YamlToken.isNodeProperty]

lemma prop_of_kind {t : YamlToken} (h : kind t ≠ 0) : t.isNodeProperty = true := by
  cases t <;> simp_all [kind, YamlToken.isNodeProperty]

lemma directive_plainExt {s s' : ScannerState} (h : scanDirective s = .ok s') : PlainExt s s' := by
  rcases (scanDirective_fields s s' h).1 with hv | ⟨d, hv, hd⟩
  · exact ⟨[], by simp [hv], by simp⟩
  · exact ⟨[d], hv, by intro t ht; simp at ht; subst ht; cases t <;> simp_all [isDirTok, kind]⟩

lemma pushSequenceIndent_plainExt (s : ScannerState) (col : Int) :
    PlainExt s (pushSequenceIndent s col) := by
  unfold pushSequenceIndent
  split
  · exact ⟨[.blockSequenceStart], by simp [vals, toks, ScannerState.emit], by simp [kind]⟩
  · exact .refl s

lemma pushMappingIndent_plainExt (s : ScannerState) (col : Int) :
    PlainExt s (pushMappingIndent s col) := by
  unfold pushMappingIndent
  split
  · exact ⟨[.blockMappingStart], by simp [vals, toks, ScannerState.emit], by simp [kind]⟩
  · exact .refl s

/-- A step's values: some slots of `a` rewritten into real non-properties, then non-properties. -/
def ResExt (a b : ScannerState) : Prop :=
  ∃ R M, Res (vals a) R ∧ vals b = R ++ M ∧ ∀ t ∈ M, kind t = 0

lemma PlainExt.resExt {a b : ScannerState} (h : PlainExt a b) : ResExt a b := by
  obtain ⟨M, hv, hM⟩ := h
  exact ⟨vals a, M, Res.refl _, hv, hM⟩

/-- `ResExt` whose last appended token is real. -/
def ResReal (a b : ScannerState) : Prop :=
  ∃ R N t, Res (vals a) R ∧ vals b = R ++ N ++ [t] ∧ (∀ x ∈ N, kind x = 0) ∧ kind t = 0 ∧
    nonPh t = true

lemma ResExt.real {a b c : ScannerState} {t : YamlToken} (h : ResExt a b)
    (hv : vals c = vals b ++ [t]) (hk : kind t = 0) (hn : nonPh t = true) : ResReal a c := by
  obtain ⟨R, M, hR, hv2, hM⟩ := h
  exact ⟨R, M, t, hR, by rw [hv, hv2], hM, hk, hn⟩

lemma scanValuePrepare_resExt (s : ScannerState) : ResExt s (scanValuePrepare s) := by
  unfold scanValuePrepare
  split
  · split
    · split
      · refine ⟨_, [], ?_, by
          show toks ((s.tokens.setIfInBounds _ _).setIfInBounds _ _) = _ ++ []
          rw [toks_setIfInBounds, toks_setIfInBounds, List.append_nil], by simp⟩
        exact (Res.set _ _ _ rfl rfl).trans (Res.set _ _ _ rfl rfl)
      · exact ⟨_, [], Res.set (vals s) (s.simpleKey.tokenIndex + 1) .key rfl rfl, by
          show toks (s.tokens.setIfInBounds _ _) = _ ++ []
          rw [toks_setIfInBounds, List.append_nil]; rfl, by simp⟩
    · exact ⟨_, [], Res.set (vals s) (s.simpleKey.tokenIndex + 1) .key rfl rfl, by
        show toks (s.tokens.setIfInBounds _ _) = _ ++ []
        rw [toks_setIfInBounds, List.append_nil]; rfl, by simp⟩
  · split
    · exact (PlainExt.ofTokens rfl).resExt
    · split
      · exact (pushMappingIndent_plainExt s s.col).resExt
      · exact (PlainExt.refl s).resExt

lemma scanValue_resReal {s s' : ScannerState} (h : scanValue s = .ok s') : ResReal s s' := by
  have hc : vals (scanValueClearKey s) = vals s := by
    simp [vals, L4YAML.Proofs.ScannerCorrectness.scanValueClearKey_preserves_tokens]
  obtain ⟨R, M, t, hR, hv, hM, hk, hn⟩ :=
    (scanValuePrepare_resExt (scanValueClearKey s)).real (scanValue_vals s s' h)
      (t := .value) rfl rfl
  exact ⟨R, M, t, by rwa [hc] at hR, hv, hM, hk, hn⟩

lemma dispatchBlock_elim {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) :
    (c = '-' ∧ scanBlockEntry s = .ok s') ∨ (c = '?' ∧ scanKey s = .ok s') ∨
      (c = ':' ∧ scanValue s = .ok s') := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure, Except.bind] at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first
    | contradiction
    | exact .inl ⟨by simp_all, ‹_›⟩
    | exact .inr (.inl ⟨by simp_all, ‹_›⟩)
    | exact .inr (.inr ⟨by simp_all, ‹_›⟩)

lemma scanBlockEntry_resReal {s s' : ScannerState} (h : scanBlockEntry s = .ok s') :
    ResReal s s' := by
  have ht := scanBlockEntry_tokens s s' h
  have h1 : PlainExt s (if !s.inFlow then pushSequenceIndent s s.col else s) := by
    split
    · exact pushSequenceIndent_plainExt s _
    · exact .refl s
  exact h1.resExt.real (t := .blockEntry) (by simp [vals, toks, ht, ScannerState.emit]) rfl rfl

lemma scanKey_resReal {s s' : ScannerState} (h : scanKey s = .ok s') : ResReal s s' := by
  have ht := scanKey_tokens s s' h
  have h1 : PlainExt s (if !s.inFlow then pushMappingIndent s s.col else s) := by
    split
    · exact pushMappingIndent_plainExt s _
    · exact .refl s
  exact h1.resExt.real (t := .key) (by simp [vals, toks, ht, ScannerState.emit]) rfl rfl

lemma dispatchFlow_resReal {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) : ResReal s s' := by
  obtain ⟨tok, ht, hph, hp, -⟩ :=
    L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchFlow_pushes h
  exact (PlainExt.refl s).resExt.real (t := tok.val) (by simp [vals, toks, ht])
    (kind_of_not_prop hp) (by cases hv : tok.val <;> simp_all [nonPh])

lemma marker_resReal {s s' : ScannerState} (h : MarkerStep s s') : ResReal s s' := by
  rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
  · exact (unwindIndents_plainExt s (-1)).resExt.real (scanDocumentStart_fields s).1 rfl rfl
  · exact (unwindIndents_plainExt s (-1)).resExt.real (scanDocumentEnd_fields s s' h).1 rfl rfl

lemma adOf_tokens (p : ScannerState) : (adOf p).tokens = p.tokens := by
  unfold adOf; split <;> rfl

/-- **One step's values**: preprocessing appends closes and at most one key's slots; then a
directive, a non-content step that rewrites slots and ends on a real non-property, or content. -/
lemma step_shape {s s' : ScannerState} (h_ok : scanNextToken s = .ok (some s')) :
    ∃ s_prep c, scanNextToken_preprocess s = .ok (some (s_prep, c)) ∧ PreExt s s_prep ∧
      (scanDirective s_prep = .ok s' ∨ ResReal s_prep s' ∨
        (BlockGate s_prep c ∧ scanNextToken_dispatchBlockIndicators (adOf s_prep) c = .ok none ∧
          ContentStep s_prep s' c)) := by
  obtain ⟨s_prep, c, h_pre, hk⟩ := step_kind h_ok
  refine ⟨s_prep, c, h_pre, preprocess_preExt h_pre, ?_⟩
  have had : ∀ {b : ScannerState}, ResReal (adOf s_prep) b → ResReal s_prep b := by
    rintro b ⟨R, N, t, hR, hv, hN, hk, hn⟩
    exact ⟨R, N, t, by simpa [vals, adOf_tokens] using hR, hv, hN, hk, hn⟩
  rcases hk with ⟨-, -, -, h⟩ | h | ⟨-, h⟩ | ⟨-, -, h⟩ | h
  · exact .inl h
  · exact .inr (.inl (marker_resReal h))
  · exact .inr (.inl (had (dispatchFlow_resReal h)))
  · refine .inr (.inl (had ?_))
    rcases dispatchBlock_elim h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact scanBlockEntry_resReal h
    · exact scanKey_resReal h
    · exact scanValue_resReal h
  · exact .inr (.inr h)

end Steps

/-! ## §4 Array readings and the guards -/

section Guards
open L4YAML.Proofs.StreamAccum

lemma back_facts {X : Array (Positioned YamlToken)} {A} (hb : X.back? = some A) :
    0 < X.size ∧ X[X.size - 1]! = A := by
  rw [Array.back?_eq_getElem?] at hb
  have hs : 0 < X.size := by
    rcases Nat.eq_zero_or_pos X.size with h | h
    · simp [h] at hb
    · exact h
  refine ⟨hs, ?_⟩
  rw [getElem!_pos X (X.size - 1) (by omega)]
  exact (Array.getElem?_eq_some_iff.mp hb).2

lemma lastReal_of_back {X : Array (Positioned YamlToken)} {A} (hb : X.back? = some A)
    (hA : (A.val == YamlToken.placeholder) = false) : lastRealToken? X = some A := by
  obtain ⟨hs, hA'⟩ := back_facts hb
  unfold lastRealToken?
  simp [hs, hA', hA]


lemma lastReal_push2 {X : Array (Positioned YamlToken)} {A q1 q2} (hb : X.back? = some A)
    (h1 : q1.val = .placeholder) (h2 : q2.val = .placeholder) :
    lastRealToken? ((X.push q1).push q2) = some A := by
  obtain ⟨hs, hA'⟩ := back_facts hb
  have e1 : ((X.push q1).push q2)[X.size + 1]! = q2 := by
    have := push_getElem!_top (ts := X.push q1) (p := q2)
    rwa [Array.size_push] at this
  have e2 : ((X.push q1).push q2)[X.size]! = q1 := by
    rw [push_getElem!_below _ (by simp), push_getElem!_top]
  have e3 : ((X.push q1).push q2)[X.size - 1]! = A := by
    rw [push_getElem!_below _ (by simp; omega), push_getElem!_below _ (by omega), hA']
  unfold lastRealToken?
  have hsz : ((X.push q1).push q2).size - 1 = X.size + 1 := by simp
  have hsz2 : X.size + 1 - 1 = X.size := by omega
  have hsz3 : X.size + 1 - 2 = X.size - 1 := by omega
  simp only [hsz, hsz2, hsz3, e1, e2, e3, h1, h2]
  simp
  intro hX
  rw [hX] at hs
  simp at hs


/-- A property pushed behind a property of its own kind is an excess of the crossed block. -/
lemma crossed_push_prop_same {ts : Array (Positioned YamlToken)} {p : Positioned YamlToken} {k : Nat}
    (hp : p.val.isNodeProperty = true)
    (hk : prevRealIdx? ts ts.size = some k)
    (hkp : ts[k]!.val.isNodeProperty = true)
    (hsame : (p.val.isAnchorProperty = true ∧ ts[k]!.val.isAnchorProperty = true) ∨
      (p.val.isTagProperty = true ∧ ts[k]!.val.isTagProperty = true)) :
    crossedPropsExcessPos? (ts.push p) ≠ none := by
  rw [Ne, crossedPropsExcessPos?_none_iff]
  have hph : (p.val == YamlToken.placeholder) = false := not_placeholder_of_isNodeProperty hp
  have hkk : k < ts.size := prevRealIdx?_lt hk
  have hget : (ts.push p)[ts.size]! = p := by simp [Array.getElem_push]
  have hlast : prevRealIdx? (ts.push p) (ts.push p).size = some ts.size := by
    have hsz' : (ts.push p).size = ts.size + 1 := Array.size_push ..
    rw [hsz']
    show (if (ts.push p)[ts.size]!.val == .placeholder then
            prevRealIdx? (ts.push p) ts.size else some ts.size) = some ts.size
    rw [hget, hph]; rfl
  have hscan : propsBlockScanLoop (ts.push p) ts.size = propsBlockScanLoop ts (k + 1) := by
    have hcongr : propsBlockScanLoop (ts.push p) (k + 1) = propsBlockScanLoop ts (k + 1) :=
      propsBlockScanLoop_congr_below _ (fun q hq => push_getElem!_below q (by omega))
    by_cases hkk' : k + 1 = ts.size
    · rw [← hkk']; exact hcongr
    · have hgap : ∀ m, k < m → m < ts.size →
          ((ts.push p)[m]!.val == YamlToken.placeholder) = true := by
        intro m hkm hms
        rw [push_getElem!_below m hms]
        exact prevRealIdx?_gap hk m hkm hms
      rw [propsBlockScanLoop_skip_gap ts.size (by omega) hgap]
      exact hcongr
  unfold crossedPropsExcessIdx?
  rw [hlast]
  simp only [hget, hp, ↓reduceIte]
  rw [propsBlockScanLoop_succ, ite_eq_right (by simp [hget, hph]), ite_eq_left (by rw [hget]; exact hp)]
  dsimp only []
  rw [hscan, hget]
  have hb := propsBlockScanLoop_succ ts k
  rw [ite_eq_right (by simp [not_placeholder_of_isNodeProperty hkp]), ite_eq_left hkp] at hb
  cases hE : (propsBlockScanLoop ts (k + 1)).2.2 with
  | some j => simp
  | none =>
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (propsBlockScanLoop ts (k + 1)).1 = true := by rw [hb]; simp [h2]
      simp [h1, this]
    · have : (propsBlockScanLoop ts (k + 1)).2.1 = true := by rw [hb]; simp [h2]
      simp [h1, this]

lemma hasAnchor_guard {s : ScannerState} {A : Positioned YamlToken}
    (hA : lastRealToken? s.tokens = some A) (hg : propertyRunHasAnchor s = false)
    (ha : A.val.isAnchorProperty = true) : s.inFlow = false ∧ A.pos.line ≠ s.line := by
  have hp : A.val.isNodeProperty = true := by
    cases h : A.val <;> simp_all [YamlToken.isAnchorProperty, YamlToken.isNodeProperty]
  unfold propertyRunHasAnchor at hg
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hg
  have hv : lastRealTokenVal? s.tokens = some A.val := by rw [lastRealTokenVal?_eq_map, hA]; rfl
  refine ⟨?_, fun hl => ?_⟩
  · rcases hg.1 with h | h
    · exact h
    · exfalso
      unfold trailingPropertyRun at h
      rw [hv] at h
      simp only [hp, if_true] at h
      split at h
      · split at h <;> simp [ha] at h
      · simp [ha] at h
  · have h := hg.2
    unfold trailingPropertyRunOnLine at h
    rw [hA] at h
    simp only [hp, hl, beq_self_eq_true, Bool.and_self, if_true] at h
    split at h
    · split at h <;> simp [ha] at h
    · simp [ha] at h

lemma hasTag_guard {s : ScannerState} {A : Positioned YamlToken}
    (hA : lastRealToken? s.tokens = some A) (hg : propertyRunHasTag s = false)
    (ha : A.val.isTagProperty = true) : s.inFlow = false ∧ A.pos.line ≠ s.line := by
  have hp : A.val.isNodeProperty = true := by
    cases h : A.val <;> simp_all [YamlToken.isTagProperty, YamlToken.isNodeProperty]
  unfold propertyRunHasTag at hg
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hg
  have hv : lastRealTokenVal? s.tokens = some A.val := by rw [lastRealTokenVal?_eq_map, hA]; rfl
  refine ⟨?_, fun hl => ?_⟩
  · rcases hg.1 with h | h
    · exact h
    · exfalso
      unfold trailingPropertyRun at h
      rw [hv] at h
      simp only [hp, if_true] at h
      split at h
      · split at h <;> simp [ha] at h
      · simp [ha] at h
  · have h := hg.2
    unfold trailingPropertyRunOnLine at h
    rw [hA] at h
    simp only [hp, hl, beq_self_eq_true, Bool.and_self, if_true] at h
    split at h
    · split at h <;> simp [ha] at h
    · simp [ha] at h

end Guards

/-! ## §5 The pending `?` lines -/

section MarksS
open L4YAML.Proofs.PendingKeySound L4YAML.Proofs.PendingKeysStable L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge


/-- Every pending `?` line satisfies `P`. -/
def Marks (s : ScannerState) (P : Nat → Prop) : Prop :=
  ∀ (i l : Nat), s.pendingKeys[i]? = some (some l) → P l

lemma Marks.transport {s s' : ScannerState} {P : Nat → Prop} (h : Marks s P)
    (hpk : s'.pendingKeys = s.pendingKeys) : Marks s' P := by
  intro i l hi; rw [hpk] at hi; exact h i l hi

lemma Marks.mono {s : ScannerState} {P Q : Nat → Prop} (h : Marks s P) (hPQ : ∀ l, P l → Q l) :
    Marks s Q := fun i l hi => hPQ _ (h i l hi)

lemma Marks.pop {s s' : ScannerState} {P : Nat → Prop} (h : Marks s P)
    (hpk : s'.pendingKeys = s.pendingKeys.pop) : Marks s' P := by
  intro i l hi
  rw [hpk, Array.getElem?_pop] at hi
  split at hi
  · exact h i l hi
  · cases hi

lemma Marks.push {s s' : ScannerState} {P : Nat → Prop} (h : Marks s P)
    (hpk : s'.pendingKeys = s.pendingKeys.push none) : Marks s' P := by
  intro i l hi
  rw [hpk, Array.getElem?_push] at hi
  split at hi
  · simp at hi
  · exact h i l hi

lemma Marks.closeAt {s s' : ScannerState} {P : Nat → Prop} (h : Marks s P) (cols : Array Int) (col : Int)
    (hpk : s'.pendingKeys = PendingKeys.closeAt cols s.pendingKeys col) : Marks s' P := by
  intro i l hi
  rw [hpk] at hi
  exact h i l (closeAt_marked _ _ _ _ _ hi).1

lemma Marks.unwindLoop (s : ScannerState) (col : Int) (fuel : Nat) {P : Nat → Prop}
    (h : Marks s P) : Marks (unwindIndentsLoop s col fuel) P := by
  induction fuel generalizing s with
  | zero => simpa [unwindIndentsLoop] using h
  | succ fuel ih =>
    unfold unwindIndentsLoop
    split
    · obtain ⟨-, h2, -⟩ := unwindPop_fields s
      exact ih _ (h.pop h2)
    · exact h

lemma Marks.unwind (s : ScannerState) (col : Int) {P : Nat → Prop} (h : Marks s P) :
    Marks (unwindIndents s col) P := Marks.unwindLoop s col _ h

lemma Marks.closeStale {s : ScannerState} {P : Nat → Prop} (h : Marks s P) :
    Marks (closeStaleExplicitKey s) P := by
  rcases closeStaleExplicitKey_cases s with heq | ⟨c, _, heq⟩ <;> rw [heq]
  · exact h
  · intro i l hi
    simp only [ScannerState.closeStaleAt, ScannerState.readPendingKey] at hi
    exact h i l (closeStale_marked _ _ _ _ _ _ _ hi)

lemma Marks.preprocess {s s' : ScannerState} {c : Char} {P : Nat → Prop}
    (hok : scanNextToken_preprocess s = .ok (some (s', c))) (h : Marks s P) : Marks s' P := by
  obtain ⟨s_u, s_skip, hsk, rfl, hc⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hok
  have h1 : Marks s_skip P := h.transport (skipToContent_preserves_pendingKeys s s_skip hsk)
  have h2 : Marks s_u P := by
    rcases hc with rfl | rfl
    · exact h1
    · exact (Marks.unwind _ _ h1).transport rfl
  exact Marks.closeStale (h2.transport (saveSimpleKey_preserves_pendingKeys _))

lemma Marks.pushSeq {s : ScannerState} {P : Nat → Prop} (col : Int) (h : Marks s P) :
    Marks (pushSequenceIndent s col) P := by
  unfold pushSequenceIndent
  split
  · exact h.push (by simp [ScannerState.emit])
  · exact h

lemma Marks.pushMap {s : ScannerState} {P : Nat → Prop} (col : Int) (h : Marks s P) :
    Marks (pushMappingIndent s col) P := by
  unfold pushMappingIndent
  split
  · exact h.push (by simp [ScannerState.emit])
  · exact h

lemma Marks.prepare {s : ScannerState} {P : Nat → Prop} (h : Marks s P) :
    Marks (scanValuePrepare s) P := by
  unfold scanValuePrepare
  split
  · split
    · split
      · exact h.push rfl
      · exact h
    · exact h
  · split
    · exact h
    · split
      · exact Marks.pushMap _ h
      · exact h

lemma Marks.ofValue {s s' : ScannerState} {P : Nat → Prop}
    (hok : scanValue s = .ok s') (h : Marks s P) : Marks s' P := by
  unfold scanValue at hok
  simp only [bind, Except.bind] at hok
  split at hok <;> try contradiction
  split at hok <;> try contradiction
  split at hok <;> try contradiction
  simp only [Except.ok.injEq] at hok
  subst hok
  have hw_p : Marks (scanValuePrepare (scanValueClearKey s)) P :=
    Marks.prepare (h.transport (scanValueClearKey_core s).2.1)
  have hw_adv : Marks (((scanValuePrepare (scanValueClearKey s)).emit .value).advance) P :=
    hw_p.transport (by rw [advance_preserves_pendingKeys, emit_pendingKeys])
  split
  · exact hw_adv.transport rfl
  · split
    · exact hw_adv.transport rfl
    · exact hw_adv.closeAt _ _ rfl

lemma Marks.ofEntry {s s' : ScannerState} {P : Nat → Prop}
    (hok : scanBlockEntry s = .ok s') (h : Marks s P) : Marks s' P := by
  by_cases hf : s.inFlow = true
  · unfold scanBlockEntry at hok
    simp [hf] at hok
    subst hok
    exact h.transport (by simp [advance_preserves_pendingKeys, emit_pendingKeys])
  · exact (Marks.pushSeq (s.col : Int) h).transport
      (scanBlockEntry_pendingKeys (by simpa using hf) hok)

lemma Marks.ofKey {s s' : ScannerState} {P : Nat → Prop}
    (hok : scanKey s = .ok s') (h : Marks s P) (hP : s.inFlow = false → P s.line) : Marks s' P := by
  by_cases hf : s.inFlow = true
  · exact h.transport (scanKey_pendingKeys_of_inFlow hf hok)
  · have hnf : s.inFlow = false := by simpa using hf
    intro i l hi
    rw [scanKey_pendingKeys hnf hok, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · cases hi; exact hP hnf
      · cases hi
    · exact Marks.pushMap _ h i l hi

lemma Marks.dispatchBlock {s s' : ScannerState} {c : Char} {P : Nat → Prop}
    (hok : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) (h : Marks s P)
    (hP : s.inFlow = false → c = '?' → scanKey s = .ok s' → P s.line) : Marks s' P := by
  rcases dispatchBlock_elim hok with ⟨-, h1⟩ | ⟨hc, h1⟩ | ⟨-, h1⟩
  · exact Marks.ofEntry h1 h
  · exact Marks.ofKey h1 h (fun hf => hP hf hc h1)
  · exact Marks.ofValue h1 h

lemma Marks.content {s s' : ScannerState} {c : Char} {P : Nat → Prop}
    (hok : scanNextToken_dispatchContent s c = .ok s') (h : Marks s P) : Marks s' P :=
  h.transport (dispatchContent_pendingKeys hok)

lemma Marks.flowInd {s s' : ScannerState} {c : Char} {P : Nat → Prop}
    (hok : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h : Marks s P) : Marks s' P :=
  h.transport (dispatchFlowIndicators_preserves_pendingKeys hok)

lemma Marks.marker {s s' : ScannerState} {P : Nat → Prop} (hm : MarkerStep s s') (h : Marks s P) :
    Marks s' P := by
  rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
  · exact (Marks.unwind s (-1) h).transport (by
      unfold scanDocumentStart; simp [advanceN_preserves_pendingKeys, emit_pendingKeys])
  · unfold scanDocumentEnd at hd
    simp only [bind, Except.bind] at hd
    repeat (any_goals (split at hd))
    all_goals (try contradiction)
    all_goals (simp only [Except.ok.injEq] at hd; subst hd)
    all_goals exact (Marks.unwind s (-1) h).transport (by
      simp [advanceN_preserves_pendingKeys, emit_pendingKeys])


lemma adOf_pendingKeys (p : ScannerState) : (adOf p).pendingKeys = p.pendingKeys := by
  unfold adOf; split <;> rfl
lemma adOf_inFlow (p : ScannerState) : (adOf p).inFlow = p.inFlow := by
  unfold adOf; split <;> rfl
lemma adOf_line (p : ScannerState) : (adOf p).line = p.line := by
  unfold adOf; split <;> rfl

lemma Marks.step {s s' : ScannerState} {P : Nat → Prop}
    (hok : scanNextToken s = .ok (some s')) (h : Marks s P)
    (hP : ∀ s_prep c, scanNextToken_preprocess s = .ok (some (s_prep, c)) →
      s_prep.inFlow = false → c = '?' → scanKey (adOf s_prep) = .ok s' → P s_prep.line) :
    Marks s' P := by
  obtain ⟨s_prep, c, h_pre, hk⟩ := step_kind hok
  have h1 : Marks s_prep P := Marks.preprocess h_pre h
  have h2 : Marks (adOf s_prep) P := h1.transport (adOf_pendingKeys _)
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · exact h1.transport (scanDirective_preserves_pendingKeys hd)
  · exact Marks.marker hm h1
  · exact Marks.flowInd hf h2
  · exact Marks.dispatchBlock hi.2 h2 (fun hf hc hk => by
      rw [adOf_line]; exact hP s_prep c h_pre (by rw [← adOf_inFlow]; exact hf) hc hk)
  · exact Marks.content hc.2.2 h2

end MarksS

/-! ## §6 The trailing property and the line marks -/

section Last
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.PropsRunLineCoupling


/-- A trailing property is the array's last token, on the cursor's line, with the key flag down. -/
def LastProp (s : ScannerState) : Prop :=
  lk 0 (vals s) ≠ 0 → s.allowDirectives = false ∧ s.simpleKeyAllowed = false ∧
    ∃ t, s.tokens.back? = some t ∧ kind t.val = lk 0 (vals s) ∧
      (s.inFlow = false → t.pos.line = s.line ∧ s.needIndentCheck = false ∧ 0 < s.col)

lemma lk_resReal {a b : ScannerState} (h : ResReal a b) : lk 0 (vals b) = 0 := by
  obtain ⟨R, N, t, -, hv, -, hk, hn⟩ := h
  rw [hv, lk_plain_real _ _ _ hn, hk]

lemma lk_plainExt {a b : ScannerState} (h : PlainExt a b) :
    lk 0 (vals b) = lk 0 (vals a) ∨ lk 0 (vals b) = 0 := by
  obtain ⟨M, hv, hM⟩ := h
  rw [hv, lk_append]
  clear hv
  generalize lk 0 (vals a) = j
  induction M generalizing j with
  | nil => exact .inl rfl
  | cons t m ih =>
    simp only [lk]
    have h0 := hM t (by simp)
    have hm := ih (fun x hx => hM x (by simp [hx]))
    split
    · rw [h0]; rcases hm 0 with h | h <;> exact .inr h
    · exact hm j

lemma LastProp.step {s s' : ScannerState} (h_ok : scanNextToken s = .ok (some s'))
    (hL : LastProp s) : LastProp s' := by
  intro hne
  obtain ⟨p, c, h_pre, hext, hk⟩ := step_shape h_ok
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre
  rcases hk with hd | hr | ⟨-, -, -, hnd, hc⟩
  · exfalso
    have h1 := scanDirective_allowDirectives hd
    rw [preprocess_preserves_allowDirectives _ _ _ h_pre] at h1
    rcases lk_plainExt (directive_plainExt hd) with h | h
    · rcases lk_plainExt hext.plainExt with h' | h'
      · rw [h, h'] at hne; rw [(hL hne).1] at h1; cases h1
      · exact hne (h.trans h')
    · exact hne h
  · exact absurd (lk_resReal hr) hne
  · generalize hq : (if p.allowDirectives then { p with allowDirectives := false, documentEverStarted := true }
        else p) = q at hc hnd
    have hqa : q.allowDirectives = false := by subst hq; split <;> simp_all
    have hqpk : q.peek? = some c := by subst hq; split <;> exact hpk
    have hqf : q.inFlow = p.inFlow := by subst hq; split <;> rfl
    have hql : q.line = p.line := by subst hq; split <;> rfl
    have hqn : q.needIndentCheck = p.needIndentCheck := by subst hq; split <;> rfl
    obtain ⟨t, htk, ht⟩ := dispatchContent_tokens_push_node hc
    have hnp : nonPh t = true := by
      rcases htk with h | h <;> cases t <;> simp_all [nonPh, YamlToken.isNodeBody, YamlToken.isNodeProperty]
    have hlk : lk 0 (vals s') = kind t := by
      simp only [vals, toks, ht, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
      exact lk_plain_real _ _ _ hnp
    have hcp : c = '&' ∨ c = '!' := by
      refine Classical.byContradiction fun hcn => ?_
      obtain ⟨t2, hb, ht2⟩ := dispatchContent_tokens_push hc (fun h => hcn (.inl h)) (fun h => hcn (.inr h))
      have : t2 = t := by
        have := (Array.push_inj_right.mp (ht2.symm.trans ht))
        simpa using congrArg Positioned.val this
      subst this
      apply hne; rw [hlk]
      cases t2 <;> simp_all [kind, YamlToken.isNodeBody]
    have hfl := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc
    have hfp := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre
    have hsk : s'.simpleKeyAllowed = false ∧ s'.line = q.line ∧ s'.needIndentCheck = q.needIndentCheck := by
      rcases hcp with rfl | rfl
      · exact ⟨(dispatchContent_anchor_simpleKey hc).2, dispatchContent_anchor_line_nic hqpk hc⟩
      · exact ⟨(dispatchContent_tag_simpleKey hc).2, dispatchContent_tag_line_nic hqpk hc⟩
    refine ⟨by rw [dispatchContent_preserves_allowDirectives _ _ _ hc]; exact hqa, hsk.1,
      _, by rw [ht, Array.back?_push], by rw [hlk], fun hf => ⟨?_, ?_⟩⟩
    · rw [hsk.2.1]; rfl
    · have hsf : s.inFlow = false := by
        simp only [ScannerState.inFlow] at hf ⊢
        rw [← hfp, ← show q.flowLevel = p.flowLevel from by subst hq; split <;> rfl, ← hfl]; exact hf
      have hnic : s'.needIndentCheck = false := by
        rw [hsk.2.2, hqn]; exact preprocess_some_needIndentCheck_false hsf h_pre
      refine ⟨hnic, ?_⟩
      have hqf' : q.inFlow = false := by
        simp only [ScannerState.inFlow] at hf ⊢; rw [← hfl]; exact hf
      rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_nic_or_col_any hqf' hqpk hnd hc with h | h
      · rw [hnic] at h; cases h
      · exact h



/-- No pending `?` line is ahead of the cursor's. -/
lemma marksLe_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Marks s (· ≤ s.line) := by
  induction path with
  | seed =>
    intro i l hi
    unfold scanSeed at hi
    split at hi <;>
      simp [ScannerState.consumeBOM, ScannerState.advance, ScannerState.emit, ScannerState.mk'] at hi <;>
      (repeat' split at hi) <;> (rcases i with _ | i <;> simp at hi)
  | @step s t p h ih =>
    obtain ⟨a, ha⟩ := corr_of_prefix p
    obtain ⟨b, hb⟩ := corr_of_prefix (p.step h)
    have hle : s.line ≤ t.line := line_le_of_corr ha hb (scanNextToken_input ha h)
      (Nat.le_of_lt (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress s t h))
    refine Marks.step h (ih.mono fun l hl => Nat.le_trans hl hle) ?_
    intro s_prep c h_pre _ hc hk
    subst hc
    have := L4YAML.Proofs.ColFloor.scanKey_line (by
      rw [adOf_peek]; exact L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre) hk
    show s_prep.line ≤ t.line
    rw [this, adOf_line]; exact Nat.le_refl _

end Last

/-! ## §7 The pending repeat -/

section PendS
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.CloseStaleExplicitKey


lemma clearKey_id {p : ScannerState}
    (hoff : p.simpleKey.pos.offset < p.offset)
    (hek : ∀ l, p.explicitKeyLine = some l → l < p.simpleKey.pos.line) :
    scanValueClearKey p = p := by
  unfold scanValueClearKey
  split
  · rename_i l hl
    have h1 := hek l hl
    have h2 : (p.simpleKey.pos.offset == p.offset) = false := by simp; omega
    have h3 : (p.simpleKey.pos.line == l) = false := by simp; omega
    simp [h2, h3]
  · rfl

/-- The `:` behind a live saved key fills the masked slot. -/
lemma value_resolves {p s' : ScannerState} {i : Nat} (h : scanValue p = .ok s')
    (hK : p.simpleKey.possible = true) (hi : p.simpleKey.tokenIndex + 1 = i)
    (hoff : p.simpleKey.pos.offset < p.offset)
    (hek : ∀ l, p.explicitKeyLine = some l → l < p.simpleKey.pos.line)
    (hc : cl 0 (ML (some i) (vals p)) = true) : cl 0 (vals s') = true := by
  have hv := scanValue_vals p s' h
  rw [clearKey_id hoff hek] at hv
  have hR : Res (ML (some i) (vals p)) (vals (scanValuePrepare p)) := by
    subst hi
    unfold scanValuePrepare
    rw [ite_eq_left hK]
    split
    · split
      · show Res _ (toks ((p.tokens.setIfInBounds _ _).setIfInBounds _ _))
        rw [toks_setIfInBounds, toks_setIfInBounds]
        have := (Res.set (vals p) p.simpleKey.tokenIndex .blockMappingStart rfl rfl).set_both
          (p.simpleKey.tokenIndex + 1) .key
        exact this
      · show Res _ (toks (p.tokens.setIfInBounds _ _))
        rw [toks_setIfInBounds]; exact Res.refl _
    · show Res _ (toks (p.tokens.setIfInBounds _ _))
      rw [toks_setIfInBounds]; exact Res.refl _
  rw [hv]
  exact cl_push ((hR.cl_lk 0).1 hc) (.inl rfl)

/-- A step out of a state that is not `ParkClear`, off a line start with both flags down: the walk
crossed whites only. -/
lemma pend_landing {s p s' : ScannerState} {c : Char} {sp : L4YAML.Surface.SurfPos}
    (h_ok : scanNextToken s = .ok (some s'))
    (h_pre : scanNextToken_preprocess s = .ok (some (p, c)))
    (h_corr : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr s sp) (h0 : s.flowLevel = 0) (hnc : ¬ ParkClear s)
    (hcol : 0 < s.col) (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false) :
    p.tokens = s.tokens ∧ p.simpleKey = s.simpleKey ∧ p.simpleKeyAllowed = false ∧
      s.offset ≤ p.offset ∧ p.indents = s.indents ∧
      (L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens → p.line = s.line) ∧
      ∃ sp', L4YAML.Proofs.CouplingBridge.ScannerSurfCorr p sp' ∧ L4YAML.Surface.GStar L4YAML.Surface.SSWhite sp sp' := by
  have h_nf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
  have h_col : sp.col ≠ 0 := by rw [h_corr.col_eq]; omega
  obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p c h_corr h_pre
  rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨rfl, h_line, h_ind, h_keep, -⟩
  · exact absurd (dangling_none_of_step h_ok h_pre (h_save h_col h_nf).2.2.1) hnc
  obtain ⟨h_key, h_tok, h_off, h_ska'⟩ := h_keep hnic hska
  have h_eq : sp_p = sp_ws := by
    cases h_pk with
    | inl h => exact h
    | inr h => rw [preprocess_some_peek h_pre] at h; cases h
  subst h_eq
  exact ⟨h_tok, h_key, h_ska', h_off, h_ind hnic, fun hr => (h_line hnic hr).1, _, h_corr_p, h_ws⟩

/-- The key whose slot `i` a `:` may still fill, with every pending `?` line in front of it. -/
def KeyOK (k : SimpleKeyState) (s : ScannerState) (i : Nat) : Prop :=
  k.possible = true ∧ k.tokenIndex + 1 = i ∧ Marks s (· < k.pos.line)

/-- A repeated property whose key slot `i` a `:` may still fill: behind the property run, behind
the node, or inside the node's flow collection. -/
def Pend (s : ScannerState) (i : Nat) : Prop :=
  (s.flowLevel = 0 ∧ KeyOK s.simpleKey s i ∧ lk 0 (vals s) ≠ 0 ∧ danglingNodePos? s ≠ none ∧
      crossedPropsExcessPos? s.tokens ≠ none) ∨
  (s.flowLevel = 0 ∧ NodeLast s ∧ ¬ ParkClear s ∧
      (s.simpleKeyAllowed = false → KeyOK s.simpleKey s i ∧ 0 < s.col ∧ s.needIndentCheck = false)) ∨
  (1 ≤ s.flowLevel ∧ s.allowDirectives = false ∧
      (∃ k, s.simpleKeyStack[0]? = some k ∧ KeyOK k s i) ∧
      ∃ sc0, AnchorHeld sc0 s (s.flowLevel - 1))

/-- The values are clean up to one pending key slot. -/
def Inv (s : ScannerState) : Prop :=
  ∃ m, cl 0 (ML m (vals s)) = true ∧ ∀ i, m = some i → i < (vals s).length ∧ Pend s i

/-- A content step that pushes a property of the kind in front of it. -/
def Conflict (s s' : ScannerState) : Prop :=
  ∃ p c t, scanNextToken_preprocess s = .ok (some (p, c)) ∧ ContentStep p s' c ∧
    kind t ≠ 0 ∧ lk 0 (vals p) = kind t ∧ vals s' = vals p ++ [t]

lemma cl_step_or_conflict {s s' : ScannerState} {m : Option Nat}
    (h_ok : scanNextToken s = .ok (some s')) (hc : cl 0 (ML m (vals s)) = true)
    (hm : ∀ i, m = some i → i < (vals s).length) :
    cl 0 (ML m (vals s')) = true ∨ Conflict s s' := by
  obtain ⟨p, c, h_pre, hext, hk⟩ := step_shape h_ok
  obtain ⟨M0, hv0, hM0⟩ := hext.plainExt
  have hcp : cl 0 (ML m (vals p)) = true := by rw [hv0]; exact cl_step hc (Res.refl _) hM0 hm
  have hmp : ∀ i, m = some i → i < (vals p).length := fun i hi => by
    have := hm i hi; rw [hv0, List.length_append]; omega
  rcases hk with hd | hr | ⟨-, -, hcs⟩
  · obtain ⟨M, hv, hM⟩ := directive_plainExt hd
    left; rw [hv]; exact cl_step hcp (Res.refl _) hM hmp
  · obtain ⟨R, N, t, hR, hv, hN, hk, hn⟩ := hr
    left; rw [hv, List.append_assoc]
    exact cl_step hcp hR (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hN x h
      · simp at h; subst h; exact hk) hmp
  · obtain ⟨t, -, ht⟩ := dispatchContent_tokens_push_node hcs.2.2
    have hv : vals s' = vals p ++ [t] := by
      simp only [vals, toks, ht, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
      congr 2; split <;> rfl
    by_cases hkt : kind t = 0 ∨ kind t ≠ lk 0 (ML m (vals p))
    · left; rw [hv, ML_append m _ _ hmp]; exact cl_push hcp hkt
    · right
      have h1 : kind t ≠ 0 := fun h => hkt (.inl h)
      have h2 : kind t = lk 0 (ML m (vals p)) := Classical.byContradiction fun h => hkt (.inr h)
      refine ⟨p, c, t, h_pre, hcs, h1, ?_, hv⟩
      rcases lk_mask m (vals p) with h | h
      · rw [← h, h2]
      · rw [h] at h2; exact absurd h2 h1

lemma saveSimpleKey_same {u : ScannerState} (h : (saveSimpleKey u).tokens = u.tokens)
    (hf : u.inFlow = false) : (saveSimpleKey u).simpleKeyAllowed = false := by
  unfold saveSimpleKey at h ⊢
  split
  · rename_i hc; simp [hf] at hc
  · split
    · rename_i hc
      rw [if_neg (by simp [hf]), if_pos hc] at h
      have := congrArg Array.size h
      simp at this
      omega
    · rename_i hc; simpa using hc

/-- Preprocessing's token array: the unwind's closes, then nothing or a fresh key's two slots. -/
lemma preprocess_tokens {s p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (p, c))) :
    ∃ X, (∃ E, toks X = vals s ++ E ∧ (∀ t ∈ E, t = .blockEnd) ∧ (E = [] → X = s.tokens)) ∧
      ((p.tokens = X ∧ (p.inFlow = false → p.simpleKeyAllowed = false)) ∨
        ∃ q, p.tokens = (X.push q).push q ∧ q.val = .placeholder ∧
        p.simpleKey.possible = true ∧ p.simpleKey.tokenIndex = X.size ∧
        p.simpleKey.pos.line = p.line) := by
  obtain ⟨s_u, s_skip, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have htk := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s s_skip hsk
  have hX : ∃ E, toks s_u.tokens = vals s ++ E ∧ (∀ t ∈ E, t = .blockEnd) ∧
      (E = [] → s_u.tokens = s.tokens) := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [vals, htk], by simp, fun _ => htk⟩
    · obtain ⟨M, hv, hM⟩ := unwindIndents_vals s_skip s_skip.col
      refine ⟨M, by have := hv; simp only [vals, htk] at this; exact this, hM, ?_⟩
      rintro rfl
      show (unwindIndents s_skip s_skip.col).tokens = s.tokens
      rw [← htk]
      have hsz : (unwindIndents s_skip s_skip.col).tokens.size = s_skip.tokens.size := by
        have := congrArg List.length hv
        simpa [vals, toks] using this
      apply Array.ext hsz
      intro i h1 h2
      exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_prefix s_skip s_skip.col i h2
  refine ⟨s_u.tokens, hX, ?_⟩
  simp only [closeStaleExplicitKey_tokens, closeStaleExplicitKey_simpleKey,
    closeStaleExplicitKey_line, saveSimpleKey_line]
  rcases saveSimpleKey_cases s_u with ⟨ht, -⟩ | ⟨ht, hp, hi, hpos⟩
  · refine .inl ⟨ht, fun hf => ?_⟩
    simp only [closeStaleExplicitKey_simpleKeyAllowed]
    refine saveSimpleKey_same ht ?_
    have h1 : (closeStaleExplicitKey (saveSimpleKey s_u)).flowLevel = s_u.flowLevel := by
      rw [closeStaleExplicitKey_flowLevel]; unfold saveSimpleKey; (repeat' split) <;> rfl
    simp only [ScannerState.inFlow] at hf ⊢; rw [← h1]; exact hf
  · exact .inr ⟨_, ht, rfl, hp, hi, by rw [hpos]; rfl⟩

lemma anchor_of_kind {t : YamlToken} (h : kind t = 1) : t.isAnchorProperty = true := by
  cases t <;> simp_all [kind, YamlToken.isAnchorProperty]

lemma tag_of_kind {t : YamlToken} (h : kind t = 2) : t.isTagProperty = true := by
  cases t <;> simp_all [kind, YamlToken.isTagProperty]

lemma adOf_simpleKey (p : ScannerState) : (adOf p).simpleKey = p.simpleKey := by
  unfold adOf; split <;> rfl

lemma kind_of_body {t : YamlToken} (h : t.isNodeBody = true) : kind t = 0 := by
  cases t <;> simp_all [kind, YamlToken.isNodeBody]

/-- A content step that pushed a property: which one, and the guard it passed. -/
lemma prop_step_facts {q s' : ScannerState} {c : Char} {t : YamlToken}
    (hc : scanNextToken_dispatchContent q c = .ok s') (hpk : q.peek? = some c)
    (hv : vals s' = vals q ++ [t]) (hkt : kind t ≠ 0) :
    ∃ P : Positioned YamlToken, s'.tokens = q.tokens.push P ∧ P.val = t ∧
      s'.simpleKey = q.simpleKey ∧ s'.line = q.line ∧ (c = '&' ∨ c = '!') ∧
      ((kind t = 1 ∧ propertyRunHasAnchor q = false) ∨
        (kind t = 2 ∧ propertyRunHasTag q = false)) := by
  have hlast : ∀ P : Positioned YamlToken, s'.tokens = q.tokens.push P → P.val = t := by
    intro P hP
    have : vals s' = vals q ++ [P.val] := by simp [vals, toks, hP]
    rw [hv] at this
    simpa using (List.append_cancel_left this).symm
  by_cases h1 : c = '&'
  · subst h1
    obtain ⟨name, hn⟩ := dispatchContent_anchor_tokens hc
    have ht := hlast _ hn
    exact ⟨_, hn, ht, (dispatchContent_anchor_simpleKey hc).1,
      (dispatchContent_anchor_line_nic hpk hc).1, .inl rfl,
      .inl ⟨by rw [← ht]; rfl, propertyRunHasAnchor_false_of_dispatch hc⟩⟩
  by_cases h2 : c = '!'
  · subst h2
    obtain ⟨hd, sf, hn⟩ := dispatchContent_tag_tokens hc
    have ht := hlast _ hn
    exact ⟨_, hn, ht, (dispatchContent_tag_simpleKey hc).1,
      (dispatchContent_tag_line_nic hpk hc).1, .inr rfl,
      .inr ⟨by rw [← ht]; rfl, propertyRunHasTag_false_of_dispatch hc⟩⟩
  · obtain ⟨t', hb, hn⟩ := dispatchContent_tokens_push hc h1 h2
    have ht := hlast _ hn
    exact absurd (by rw [← ht]; exact kind_of_body hb) hkt

lemma lk_blockEnds (k : Nat) (E : List YamlToken) (hE : ∀ t ∈ E, t = .blockEnd) (hne : E ≠ []) :
    lk k E = 0 := by
  induction E generalizing k with
  | nil => exact absurd rfl hne
  | cons t r ih =>
    obtain rfl := hE t (by simp)
    by_cases hr : r = []
    · subst hr; rfl
    · exact ih 0 (fun x hx => hE x (by simp [hx])) hr

/-- **A repeat is pending**: the content step that pushes a property of the kind in front of it
crossed a line break, and the fresh key's slot stands between the two. -/
lemma pend_of_conflict {input : String} {s s' : ScannerState} (path : ScanPrefix input s)
    (h_ok : scanNextToken s = .ok (some s')) (hL : LastProp s) (hcl : cl 0 (vals s) = true)
    (hcf : Conflict s s') :
    ∃ i, i < (vals s').length ∧ cl 0 (ML (some i) (vals s')) = true ∧ Pend s' i := by
  obtain ⟨p, c, t, h_pre, ⟨hnd, hbd, hc⟩, hkt, hlk, hv⟩ := hcf
  have hc' : scanNextToken_dispatchContent (adOf p) c = .ok s' := hc
  have hpk : (adOf p).peek? = some c := by
    rw [adOf_peek]; exact L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre
  obtain ⟨P, hP, hPt, hsk, hline, hcc, hg⟩ :=
    prop_step_facts hc' hpk (by rw [hv]; simp [vals, adOf_tokens]) hkt
  obtain ⟨X, ⟨E, hXE, hE, hE0⟩, hX⟩ := preprocess_tokens h_pre
  have hvp : ∃ Pl, vals p = vals s ++ E ++ Pl ∧ ∀ k, lk k Pl = k := by
    rcases hX with ⟨h, -⟩ | ⟨q, h, hq, -⟩
    · exact ⟨[], by simp [vals, h, hXE], fun _ => rfl⟩
    · exact ⟨[.placeholder, .placeholder], by simp [vals, toks, h, hq] at hXE ⊢; rw [hXE]; simp, fun _ => rfl⟩
  obtain ⟨Pl, hvpl, hPl⟩ := hvp
  have hEnil : E = [] := Classical.byContradiction fun hne => by
    rw [hvpl, lk_append, hPl, lk_append, lk_blockEnds _ E hE hne] at hlk
    exact hkt hlk.symm
  subst hEnil
  have hXs : X = s.tokens := hE0 rfl
  subst hXs
  have hlks : lk 0 (vals s) = kind t := by
    rw [hvpl, lk_append, hPl, List.append_nil] at hlk; exact hlk
  obtain ⟨hAD, hSKA, A, hAb, hAk, hAl⟩ := hL (by rw [hlks]; exact hkt)
  have hAprop : A.val.isNodeProperty = true := prop_of_kind (by rw [hAk, hlks]; exact hkt)
  have hAph : (A.val == YamlToken.placeholder) = false := not_placeholder_of_isNodeProperty hAprop
  obtain ⟨hsz, hAget⟩ := back_facts hAb
  have hfl : p.flowLevel = s.flowLevel := preprocess_preserves_flowLevel _ _ _ h_pre
  have hAkind : (kind t = 1 → A.val.isAnchorProperty = true) ∧
      (kind t = 2 → A.val.isTagProperty = true) :=
    ⟨fun h => anchor_of_kind (by rw [hAk, hlks]; exact h),
      fun h => tag_of_kind (by rw [hAk, hlks]; exact h)⟩
  -- the guard: outside flow, the property in front is on an earlier line
  have hguard : lastRealToken? p.tokens = some A → p.inFlow = false ∧ A.pos.line ≠ p.line := by
    intro hlr
    rw [← adOf_tokens] at hlr
    rw [← adOf_inFlow, ← adOf_line]
    rcases hg with ⟨hk, hg⟩ | ⟨hk, hg⟩
    · exact hasAnchor_guard hlr hg (hAkind.1 hk)
    · exact hasTag_guard hlr hg (hAkind.2 hk)
  obtain ⟨sp, h_corr⟩ := corr_of_prefix path
  rcases hX with ⟨hX, hXf⟩ | ⟨q, hX, hq, hposs, hidx, hposl⟩
  · exfalso
    obtain ⟨hnf, hne⟩ := hguard (by rw [hX]; exact lastReal_of_back hAb hAph)
    have hsf : s.inFlow = false := by
      simp only [ScannerState.inFlow] at hnf ⊢; rw [← hfl]; exact hnf
    obtain ⟨hAline, hnic, hcol⟩ := hAl hsf
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, -⟩ :=
      preprocess_some_ssl_comments_anyCol s sp p c h_corr h_pre
    rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨-, h_line, -⟩
    · have := (h_save (by rw [h_corr.col_eq]; omega) hnf).2.2.1
      rw [hXf hnf] at this; cases this
    · exact hne (by rw [hAline, (h_line hnic ⟨hsz, by rw [hAget]; simpa using hAph⟩).1])
  obtain ⟨hnf, hne⟩ := hguard (by rw [hX]; exact lastReal_push2 hAb hq hq)
  have hsf : s.inFlow = false := by
    simp only [ScannerState.inFlow] at hnf ⊢; rw [← hfl]; exact hnf
  obtain ⟨hAline, hnic, hcol⟩ := hAl hsf
  have hs'fl : s'.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc', adOf_flowLevel]
    simpa [ScannerState.inFlow] using hnf
  have hs'f : s'.inFlow = false := by simp [ScannerState.inFlow, hs'fl]
  have hs'tok : s'.tokens = ((s.tokens.push q).push q).push P := by rw [hP, adOf_tokens, hX]
  -- the line moved forward
  have hlt : s.line < p.line := by
    obtain ⟨b, hb⟩ := corr_of_prefix (path.step h_ok)
    have hle : s.line ≤ s'.line := line_le_of_corr h_corr hb (scanNextToken_input h_corr h_ok)
      (Nat.le_of_lt (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress s s' h_ok))
    rw [hline, adOf_line] at hle
    rw [hAline] at hne
    omega
  have hPprop : P.val.isNodeProperty = true := prop_of_kind (by rw [hPt]; exact hkt)
  have hprev : prevRealIdx? ((s.tokens.push q).push q) ((s.tokens.push q).push q).size =
      some (s.tokens.size - 1) := by
    rw [prevRealIdx?_push_placeholder_top hq, prevRealIdx?_push_placeholder_top hq]
    obtain ⟨n, hn⟩ : ∃ n, s.tokens.size = n + 1 := ⟨s.tokens.size - 1, by omega⟩
    rw [hn]
    show (if s.tokens[n]!.val == .placeholder then _ else some n) = _
    have : s.tokens[n]! = A := by rw [← hAget, hn]; rfl
    rw [this, hAph]; rfl
  have hkget : ((s.tokens.push q).push q)[s.tokens.size - 1]! = A := by
    rw [push_getElem!_below _ (by simp; omega), push_getElem!_below _ (by omega), hAget]
  have hcross : crossedPropsExcessPos? s'.tokens ≠ none := by
    rw [hs'tok]
    refine crossed_push_prop_same hPprop hprev (by rw [hkget]; exact hAprop) ?_
    rw [hkget, hPt]
    rcases hg with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact .inl ⟨anchor_of_kind hk, hAkind.1 hk⟩
    · exact .inr ⟨tag_of_kind hk, hAkind.2 hk⟩
  have hdang : danglingNodePos? s' ≠ none := by
    have hrun := trailingNodeRun?_push_prop_onProp (p := P) hPprop hprev (by rw [hkget]; exact hAprop)
    rw [← hs'tok] at hrun
    refine danglingNodePos?_ne_none_of_crossed hs'f hrun ?_ hcross
    rw [hs'tok, push_getElem!_below _ (by simp; omega), hkget]; exact hAprop
  have hvs' : vals s' = vals s ++ [.placeholder, .placeholder, t] := by
    simp [vals, toks, hs'tok, hq, hPt]
  have hkey : s'.simpleKey = p.simpleKey := by rw [hsk, adOf_simpleKey]
  refine ⟨s.tokens.size + 1, by rw [hvs']; simp [vals, toks], ?_, .inl
    ⟨hs'fl, ⟨by rw [hkey]; exact hposs, by rw [hkey, hidx], ?_⟩, ?_, hdang, hcross⟩⟩
  · rw [hvs']
    show cl 0 ((vals s ++ [.placeholder, .placeholder, t]).set (s.tokens.size + 1) .key) = true
    rw [List.set_append_right _ _ (by simp [vals, toks])]
    have : s.tokens.size + 1 - (vals s).length = 1 := by simp [vals, toks]
    rw [this, cl_append, hcl]
    simp [cl, nonPh, List.set]
    exact ⟨.inl rfl, .inr (.inr hkt)⟩
  · rw [hkey, hposl]
    refine Marks.step h_ok ((marksLe_of_prefix path).mono fun l hl => by omega) ?_
    intro p' c' h_pre' _ hc'' _
    rw [h_pre] at h_pre'
    obtain ⟨rfl, rfl⟩ : p = p' ∧ c = c' := by simpa using h_pre'
    subst hc''
    rcases hcc with h | h <;> cases h
  · have : ∀ k, lk k [YamlToken.placeholder, .placeholder, t] = kind t := by
      intro k; cases t <;> first | rfl | exact absurd rfl hkt
    rw [hvs', lk_append, this]; exact hkt

end PendS

section StepS
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.CloseStaleExplicitKey

/-- A conflicting push stands outside flow, behind a fresh key's two slots. -/
lemma conflict_fresh {input : String} {s s' : ScannerState} (path : ScanPrefix input s)
    (hL : LastProp s) (hcf : Conflict s s') :
    s.flowLevel = 0 ∧ ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      p.tokens.size = s.tokens.size + 2 := by
  obtain ⟨p, c, t, h_pre, ⟨hnd, hbd, hc⟩, hkt, hlk, hv⟩ := hcf
  have hc' : scanNextToken_dispatchContent (adOf p) c = .ok s' := hc
  have hpk : (adOf p).peek? = some c := by
    rw [adOf_peek]; exact L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre
  obtain ⟨P, hP, hPt, hsk, hline, hcc, hg⟩ :=
    prop_step_facts hc' hpk (by rw [hv]; simp [vals, adOf_tokens]) hkt
  obtain ⟨X, ⟨E, hXE, hE, hE0⟩, hX⟩ := preprocess_tokens h_pre
  have hvp : ∃ Pl, vals p = vals s ++ E ++ Pl ∧ ∀ k, lk k Pl = k := by
    rcases hX with ⟨h, -⟩ | ⟨q, h, hq, -⟩
    · exact ⟨[], by simp [vals, h, hXE], fun _ => rfl⟩
    · exact ⟨[.placeholder, .placeholder], by simp [vals, toks, h, hq] at hXE ⊢; rw [hXE]; simp, fun _ => rfl⟩
  obtain ⟨Pl, hvpl, hPl⟩ := hvp
  have hEnil : E = [] := Classical.byContradiction fun hne => by
    rw [hvpl, lk_append, hPl, lk_append, lk_blockEnds _ E hE hne] at hlk
    exact hkt hlk.symm
  subst hEnil
  have hXs : X = s.tokens := hE0 rfl
  subst hXs
  have hlks : lk 0 (vals s) = kind t := by
    rw [hvpl, lk_append, hPl, List.append_nil] at hlk; exact hlk
  obtain ⟨hAD, hSKA, A, hAb, hAk, hAl⟩ := hL (by rw [hlks]; exact hkt)
  have hAprop : A.val.isNodeProperty = true := prop_of_kind (by rw [hAk, hlks]; exact hkt)
  have hAph : (A.val == YamlToken.placeholder) = false := not_placeholder_of_isNodeProperty hAprop
  obtain ⟨hsz, hAget⟩ := back_facts hAb
  have hfl : p.flowLevel = s.flowLevel := preprocess_preserves_flowLevel _ _ _ h_pre
  have hAkind : (kind t = 1 → A.val.isAnchorProperty = true) ∧
      (kind t = 2 → A.val.isTagProperty = true) :=
    ⟨fun h => anchor_of_kind (by rw [hAk, hlks]; exact h),
      fun h => tag_of_kind (by rw [hAk, hlks]; exact h)⟩
  have hguard : lastRealToken? p.tokens = some A → p.inFlow = false ∧ A.pos.line ≠ p.line := by
    intro hlr
    rw [← adOf_tokens] at hlr
    rw [← adOf_inFlow, ← adOf_line]
    rcases hg with ⟨hk, hg⟩ | ⟨hk, hg⟩
    · exact hasAnchor_guard hlr hg (hAkind.1 hk)
    · exact hasTag_guard hlr hg (hAkind.2 hk)
  obtain ⟨sp, h_corr⟩ := corr_of_prefix path
  rcases hX with ⟨hX, hXf⟩ | ⟨q, hX, hq, hposs, hidx, hposl⟩
  · exfalso
    obtain ⟨hnf, hne⟩ := hguard (by rw [hX]; exact lastReal_of_back hAb hAph)
    have hsf : s.inFlow = false := by
      simp only [ScannerState.inFlow] at hnf ⊢; rw [← hfl]; exact hnf
    obtain ⟨hAline, hnic, hcol⟩ := hAl hsf
    obtain ⟨sp_mid, sp_ws, sp_p, h_disj, -⟩ :=
      preprocess_some_ssl_comments_anyCol s sp p c h_corr h_pre
    rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨-, h_line, -⟩
    · have := (h_save (by rw [h_corr.col_eq]; omega) hnf).2.2.1
      rw [hXf hnf] at this; cases this
    · exact hne (by rw [hAline, (h_line hnic ⟨hsz, by rw [hAget]; simpa using hAph⟩).1])
  obtain ⟨hnf, hne⟩ := hguard (by rw [hX]; exact lastReal_push2 hAb hq hq)
  refine ⟨by simpa [ScannerState.inFlow, hfl] using hnf, fun p' c' h' => ?_⟩
  rw [h_pre] at h'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ c = c' := by simpa using h'
  rw [hX]; simp

lemma adOf_offset (p : ScannerState) : (adOf p).offset = p.offset := by
  unfold adOf; split <;> rfl
lemma adOf_explicitKeyLine (p : ScannerState) : (adOf p).explicitKeyLine = p.explicitKeyLine := by
  unfold adOf; split <;> rfl

/-- The `:` behind the pending key resolves the slot. -/
lemma colon_resolves {s p s' : ScannerState} {c : Char} {i : Nat} (B : ScanBundle s)
    (h_pre : scanNextToken_preprocess s = .ok (some (p, c))) (h0 : s.flowLevel = 0)
    (hK : KeyOK s.simpleKey s i) (htok : p.tokens = s.tokens) (hkey : p.simpleKey = s.simpleKey)
    (hoff : s.offset ≤ p.offset) (hI : IndicatorStep p s' ':')
    (hc : cl 0 (ML (some i) (vals s)) = true) : cl 0 (vals s') = true := by
  obtain ⟨hposs, rfl, hM⟩ := hK
  have hv := dispatchBlock_colon_scanValue hI.2
  have hS := L4YAML.Proofs.PendingKeySound.preprocess_sound h_pre B.sound B.mono
  have hMp : Marks p (· < s.simpleKey.pos.line) := Marks.preprocess h_pre hM
  have hfl : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ h_pre).trans h0
  refine value_resolves (p := adOf p) hv (by rw [adOf_simpleKey, hkey]; exact hposs)
    (by rw [adOf_simpleKey, hkey])
    (by rw [adOf_simpleKey, hkey, adOf_offset]; have := B.kbc.1 hposs; omega)
    (fun l hl => ?_) (by simpa [vals, adOf_tokens, htok] using hc)
  rw [adOf_simpleKey, hkey]
  rw [adOf_explicitKeyLine] at hl
  have hreg := hS.reg hfl
  rw [L4YAML.Proofs.PendingKeySound.innermostPendingKey_eq] at hreg
  obtain ⟨j, -, hj, -⟩ := L4YAML.Proofs.PendingKeySound.innermost_some_mem _ _ l p.explicitKeyCol
    (by rw [← hreg, hl])
  exact hMp j l hj

lemma flowOpen_level {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s.flowLevel = 0) :
    s'.flowLevel = 1 := by
  have hc := flow_dispatch_bracket h h0
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h)
  all_goals first
    | (rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel, h0])
    | (rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel, h0])
    | (exfalso; simp_all; done)

/-- A pending step off a line's start at depth 0: the `:` resolved the slot, or the walk crossed
whites only and the step is a flow open, a `-`/`?`, or content. -/
lemma pend_block {input : String} {s s' : ScannerState} {i : Nat} (path : ScanPrefix input s)
    (hL : LastProp s) (h_ok : scanNextToken s = .ok (some s')) (h0 : s.flowLevel = 0)
    (hK : KeyOK s.simpleKey s i) (hnc : ¬ ParkClear s) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hi : i < (vals s).length) (hc : cl 0 (ML (some i) (vals s)) = true) :
    cl 0 (vals s') = true ∨ (cl 0 (ML (some i) (vals s')) = true ∧
      ∃ p c sp sp', scanNextToken_preprocess s = .ok (some (p, c)) ∧ p.tokens = s.tokens ∧
        p.simpleKey = s.simpleKey ∧ p.simpleKeyAllowed = false ∧ p.indents = s.indents ∧
        (L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens → p.line = s.line) ∧
        L4YAML.Proofs.CouplingBridge.ScannerSurfCorr s sp ∧
        L4YAML.Proofs.CouplingBridge.ScannerSurfCorr p sp' ∧
        L4YAML.Surface.GStar L4YAML.Surface.SSWhite sp sp' ∧ Marks (adOf p) (· < s.simpleKey.pos.line) ∧
        (scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some s') ∨
          (IndicatorStep p s' c ∧ (c = '-' ∨ c = '?')) ∨
          (BlockGate p c ∧ scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none ∧
            ContentStep p s' c))) := by
  obtain ⟨sp, h_corr⟩ := corr_of_prefix path
  obtain ⟨p, c, h_pre, hk⟩ := step_kind h_ok
  obtain ⟨h_tok, h_key, h_ska, h_off, h_ind, h_line, sp', h_corr', h_ws⟩ :=
    pend_landing h_ok h_pre h_corr h0 hnc hcol hnic hska
  have hpcol : 0 < p.col := by
    have := L4YAML.Proofs.Acceptance.GStar_SSWhite_col h_ws
    rw [h_corr.col_eq, h_corr'.col_eq] at this; omega
  have hMp : Marks (adOf p) (· < s.simpleKey.pos.line) :=
    (Marks.preprocess h_pre hK.2.2).transport (adOf_pendingKeys _)
  have hcl : cl 0 (ML (some i) (vals s')) = true := by
    rcases cl_step_or_conflict h_ok hc (fun j hj => by cases hj; exact hi) with h | h
    · exact h
    · have := (conflict_fresh path hL h).2 p c h_pre
      rw [h_tok] at this; omega
  rcases hk with ⟨-, h, -⟩ | hm | ⟨-, hf⟩ | ⟨-, hI⟩ | ⟨hG, hb, hC⟩
  · omega
  · exfalso
    have : atDocumentBoundary p = true := by
      unfold atDocumentBoundary; rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have := atDocumentBoundary_col this; omega
  · exact .inr ⟨hcl, p, c, sp, sp', h_pre, h_tok, h_key, h_ska, h_ind, h_line, h_corr, h_corr', h_ws, hMp, .inl hf⟩
  · rcases dispatchBlock_elim hI.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inr ⟨hcl, p, _, sp, sp', h_pre, h_tok, h_key, h_ska, h_ind, h_line, h_corr, h_corr', h_ws, hMp, .inr (.inl ⟨hI, .inl rfl⟩)⟩
    · exact .inr ⟨hcl, p, _, sp, sp', h_pre, h_tok, h_key, h_ska, h_ind, h_line, h_corr, h_corr', h_ws, hMp, .inr (.inl ⟨hI, .inr rfl⟩)⟩
    · exact .inl (colon_resolves (bundle_of_prefix path) h_pre h0 hK h_tok h_key h_off hI hc)
  · exact .inr ⟨hcl, p, c, sp, sp', h_pre, h_tok, h_key, h_ska, h_ind, h_line, h_corr, h_corr', h_ws, hMp, .inr (.inr ⟨hG, hb, hC⟩)⟩

lemma adOf_nic (p : ScannerState) : (adOf p).needIndentCheck = p.needIndentCheck := by
  unfold adOf; split <;> rfl

lemma run_prop {ts : Array (Positioned YamlToken)} {k : Nat}
    (hk : prevRealIdx? ts ts.size = some k) (hp : ts[k]!.val.isNodeProperty = true) :
    ∃ st pred, trailingNodeRun? ts = some (st, pred) ∧ st < ts.size ∧
      ts[st]!.val.isNodeProperty = true := by
  have hks := prevRealIdx?_lt hk
  unfold trailingNodeRun?
  rw [hk]
  simp only [hp, ite_true]
  cases h : prevRealIdx? ts k with
  | none => exact ⟨k, _, rfl, hks, hp⟩
  | some j =>
    have hj := prevRealIdx?_lt h
    by_cases hjp : ts[j]!.val.isNodeProperty = true
    · exact ⟨j, prevRealIdx? ts j, by simp [hjp], by omega, hjp⟩
    · exact ⟨k, prevRealIdx? ts k, by simp [hjp], hks, hp⟩

lemma kind_of_prop {t : YamlToken} (h : t.isNodeProperty = true) : kind t ≠ 0 := by
  cases t <;> simp_all [kind, YamlToken.isNodeProperty]

lemma entry_refused {q s' : ScannerState} (hf : q.inFlow = false)
    (hl : lastTokenIsNodePropertyOnLine q.tokens q.line = true) : scanBlockEntry q ≠ .ok s' := by
  intro h
  unfold scanBlockEntry at h
  simp [hf, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals simp_all

lemma key_refused {q s' : ScannerState} (hf : q.inFlow = false)
    (hl : lastTokenIsNodePropertyOnLine q.tokens q.line = true) : scanKey q ≠ .ok s' := by
  intro h
  have hv : ∃ e, scanKeyValidate q = .error e := by
    by_cases ht : q.hasTabInPrecedingWhitespace = true <;>
      simp [scanKeyValidate, ht, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  obtain ⟨e, he⟩ := hv
  unfold scanKey at h
  simp [hf, he, bind, Except.bind] at h

/-- The pending repeat behind its property run, one step on. -/
lemma pend_prop {input : String} {s s' : ScannerState} {i : Nat} (path : ScanPrefix input s)
    (hL : LastProp s) (h_ok : scanNextToken s = .ok (some s')) (h0 : s.flowLevel = 0)
    (hK : KeyOK s.simpleKey s i) (hlk : lk 0 (vals s) ≠ 0) (hd : danglingNodePos? s ≠ none)
    (hx : crossedPropsExcessPos? s.tokens ≠ none)
    (hi : i < (vals s).length) (hc : cl 0 (ML (some i) (vals s)) = true) :
    cl 0 (vals s') = true ∨ (cl 0 (ML (some i) (vals s')) = true ∧ Pend s' i) := by
  obtain ⟨hAD, hSKA, A, hAb, hAk, hAl⟩ := hL hlk
  have hsf : s.inFlow = false := by unfold ScannerState.inFlow; simp [h0]
  obtain ⟨hAline, hnic, hcol⟩ := hAl hsf
  have hAprop : A.val.isNodeProperty = true := prop_of_kind (by rw [hAk]; exact hlk)
  have hAph : (A.val == YamlToken.placeholder) = false := not_placeholder_of_isNodeProperty hAprop
  obtain ⟨hsz, hAget⟩ := back_facts hAb
  have hprev : prevRealIdx? s.tokens s.tokens.size = some (s.tokens.size - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, s.tokens.size = n + 1 := ⟨s.tokens.size - 1, by omega⟩
    rw [hn]
    show (if s.tokens[n]!.val == .placeholder then _ else some n) = _
    have : s.tokens[n]! = A := by rw [← hAget, hn]; rfl
    rw [this, hAph]; rfl
  have hkprop : s.tokens[s.tokens.size - 1]!.val.isNodeProperty = true := by rw [hAget]; exact hAprop
  rcases pend_block path hL h_ok h0 hK (fun h => hd h.1) hcol hnic hSKA hi hc with h | ⟨hcl, p, c, sp, sp',
    h_pre, h_tok, h_key, h_ska, h_ind, h_line, h_corr, h_corr', h_ws, hMp, hk⟩
  · exact .inl h
  refine .inr ⟨hcl, ?_⟩
  have hpl : p.line = s.line := h_line ⟨hsz, by rw [hAget]; simpa using hAph⟩
  have hpfl : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ h_pre).trans h0
  have hqf : (adOf p).inFlow = false := by rw [adOf_inFlow]; unfold ScannerState.inFlow; simp [hpfl]
  have hlast : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
    unfold lastTokenIsNodePropertyOnLine
    rw [adOf_tokens, h_tok, lastReal_of_back hAb hAph]
    simp [hAprop, adOf_line, hpl, hAline]
  have hpk : (adOf p).peek? = some c := by
    rw [adOf_peek]; exact L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre
  rcases hk with hf | ⟨hI, hcc⟩ | ⟨hG, hb, hC⟩
  · have h1 : s'.flowLevel = 1 := flowOpen_level hf (by rw [adOf_flowLevel, hpfl])
    have hPO : PropOpen p := propOpen_of_stayProp h_ok h0 h_pre h_corr (fun h => by omega)
      ⟨⟨A, hAb, hAprop⟩, hd, hnic, hSKA⟩
    have hAH := anchorHeld_of_open h_ok h0 (by omega) h_pre hPO
    have B := bundle_of_prefix path
    have hs0 := B.lkt.2.2
    have hs1 := (B.step h_ok).lkt.2.2
    refine .inr (.inr ⟨by omega,
      (dispatchFlowIndicators_preserves_allowDirectives hf).trans (adOf_allowDirectives p),
      ⟨s.simpleKey, ?_, hK.1, hK.2.1, Marks.flowInd hf hMp⟩, p, hAH⟩)
    obtain ⟨p2, c2, hp2, hks⟩ := scanNextToken_keyStack h_ok
    rw [h_pre] at hp2
    obtain ⟨rfl, rfl⟩ : p = p2 ∧ c = c2 := by simpa using hp2
    rcases hks with h | ⟨h, -⟩ | h
    · have he : s.simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      rw [h, he]; simp [h_key]
    · have := congrArg Array.size h; simp at this; omega
    · have := congrArg Array.size h; omega
  · exfalso
    rcases dispatchBlock_elim hI.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩
    · exact entry_refused hqf hlast h
    · exact key_refused hqf hlast h
    · rcases hcc with h | h <;> cases h
  have hc' : scanNextToken_dispatchContent (adOf p) c = .ok s' := hC.2.2
  have hfl' : s'.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc', adOf_flowLevel, hpfl]
  have hsf' : s'.inFlow = false := by unfold ScannerState.inFlow; simp [hfl']
  have hM' : Marks s' (· < s.simpleKey.pos.line) := Marks.content hc' hMp
  by_cases hcp : c = '&' ∨ c = '!'
  · obtain ⟨t, htp, ht⟩ := dispatchContent_tokens_push_prop hc' hcp
    rw [adOf_tokens, h_tok] at ht
    have hkey : s'.simpleKey = s.simpleKey := by
      rcases hcp with rfl | rfl
      · rw [(dispatchContent_anchor_simpleKey hc').1, adOf_simpleKey, h_key]
      · rw [(dispatchContent_tag_simpleKey hc').1, adOf_simpleKey, h_key]
    have hx' : crossedPropsExcessPos? s'.tokens ≠ none := fun h =>
      hx (crossedPropsExcessPos?_push_prop_mono (p := ⟨(adOf p).currentPos, t, (adOf p).currentPos⟩) htp hprev hkprop (by rw [← ht]; exact h))
    have hrun := trailingNodeRun?_push_prop_onProp (p := (⟨(adOf p).currentPos, t, (adOf p).currentPos⟩ : Positioned YamlToken)) htp hprev hkprop
    rw [← ht] at hrun
    have hd' : danglingNodePos? s' ≠ none := by
      refine danglingNodePos?_ne_none_of_crossed hsf' hrun ?_ hx'
      rw [ht, push_getElem!_below _ (by omega)]; exact hkprop
    refine .inl ⟨hfl', ⟨by rw [hkey]; exact hK.1, by rw [hkey]; exact hK.2.1, by rw [hkey]; exact hM'⟩, ?_, hd', hx'⟩
    have hnp : nonPh t = true := by cases t <;> simp_all [nonPh, YamlToken.isNodeProperty]
    have : vals s' = vals s ++ [t] := by simp [vals, toks, ht]
    rw [this, lk_plain_real _ _ _ hnp]; exact kind_of_prop htp
  · have h_amp : c ≠ '&' := fun h => hcp (.inl h)
    have h_bang : c ≠ '!' := fun h => hcp (.inr h)
    obtain ⟨t, hb', ht⟩ := dispatchContent_tokens_push hc' h_amp h_bang
    rw [adOf_tokens, h_tok] at ht
    have hx' : crossedPropsExcessPos? s'.tokens ≠ none := by
      rw [ht, crossedPropsExcessPos?_push_body_onProp hb' hprev hkprop]; exact hx
    obtain ⟨st, pred, hrun, hst, hstp⟩ := run_prop hprev hkprop
    have hd' : danglingNodePos? s' ≠ none := by
      refine danglingNodePos?_ne_none_of_crossed (st := st) (pred := pred) hsf' ?_ ?_ hx'
      · rw [ht, trailingNodeRun?_push_body_onProp hb' hprev hkprop]; exact hrun
      · rw [ht, push_getElem!_below _ hst]; exact hstp
    refine .inr (.inl ⟨hfl', ⟨_, by rw [ht, Array.back?_push], .inl hb'⟩, fun h => hd' h.1, fun hska' => ?_⟩)
    have h_pipe : c ≠ '|' := fun h => by
      rw [dispatchContent_blockScalar_ska (.inl h) hc'] at hska'; cases hska'
    have h_gt : c ≠ '>' := fun h => by
      rw [dispatchContent_blockScalar_ska (.inr h) hc'] at hska'; cases hska'
    obtain ⟨⟨hk1, hk2, hk3⟩, -⟩ := dispatchContent_value_key_facts hc' h_amp h_bang h_pipe h_gt
    rw [adOf_simpleKey, h_key] at hk1 hk2 hk3
    refine ⟨⟨by rw [hk1]; exact hK.1, by rw [hk2]; exact hK.2.1, by rw [hk3]; exact hM'⟩, ?_, ?_⟩
    · rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_col_pos_or_armed hqf h_amp h_bang hpk hC.2.1 hc' with ⟨-, h, -⟩ | h
      · rw [h] at hska'; cases hska'
      · exact h
    · exact dispatchContent_needIndentCheck_false hc' h_amp h_bang h_pipe h_gt
        (by rw [adOf_nic]; exact preprocess_some_needIndentCheck_false hsf h_pre)

/-- The pending repeat behind its node: the only step is the `:` that fills the slot. -/
lemma pend_node {input : String} {s s' : ScannerState} {i : Nat} (path : ScanPrefix input s)
    (hL : LastProp s) (h_ok : scanNextToken s = .ok (some s')) (h0 : s.flowLevel = 0)
    (h_nl : NodeLast s) (hnc : ¬ ParkClear s)
    (hK : s.simpleKeyAllowed = false → KeyOK s.simpleKey s i ∧ 0 < s.col ∧ s.needIndentCheck = false)
    (hi : i < (vals s).length) (hc : cl 0 (ML (some i) (vals s)) = true) :
    cl 0 (vals s') = true := by
  by_cases hska : s.simpleKeyAllowed = true
  · exfalso
    obtain ⟨p, c, h_pre, -⟩ := step_kind h_ok
    exact hnc (dangling_none_of_step h_ok h_pre (preprocess_simpleKeyAllowed_mono hska h_pre))
  have hska : s.simpleKeyAllowed = false := by simpa using hska
  obtain ⟨hKey, hcol, hnic⟩ := hK hska
  rcases pend_block path hL h_ok h0 hKey hnc hcol hnic hska hi hc with h | ⟨-, p, c, sp, sp',
    h_pre, h_tok, -, h_ska, -, -, h_corr, h_corr', h_ws, -, hk⟩
  · exact h
  exfalso
  have hne : sp.col ≠ 0 := by rw [h_corr.col_eq]; omega
  have hstop := (nodeRest_of_prefix path h0 h_nl h_corr).resolve_left hne
  have hhead := L4YAML.Proofs.LineOpenGuard.head_of_peek h_corr' (preprocess_some_peek h_pre)
  have hpfl : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ h_pre).trans h0
  have h_nf : p.inFlow = false := by unfold ScannerState.inFlow; simp [hpfl]
  rcases hk with hf | ⟨-, hcc⟩ | ⟨hG, hb, hC⟩
  · exact L4YAML.Proofs.LineOpenGuard.LineNoOpen.no_open_across_whites hstop.toLineNoOpen h_ws hhead
      (flow_dispatch_bracket hf (by rw [adOf_flowLevel, hpfl]))
  · exact L4YAML.Proofs.LineOpenGuard.LineNodeStop.no_indicator_across_whites hstop h_ws hhead hcc
  · obtain ⟨-, h_adj⟩ := content_step_parts h_ok h_pre hG hb
    obtain ⟨h_nw, h_colon⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hC.2.2
    obtain rfl : c = ':' := h_colon (hstop.across_whites h_ws hhead h_nw)
    obtain ⟨h_ct, -⟩ := h_nl.completedTail
    obtain ⟨t, h_t, h_comp⟩ := h_ct.2
    unfold scanNextToken_checkAdjacentValue at h_adj
    have h1 : (adOf p).inFlow = false := by unfold adOf; split <;> exact h_nf
    have h2 : (adOf p).simpleKeyAllowed = false := by unfold adOf; split <;> exact h_ska
    have h3 : lastRealTokenVal? (adOf p).tokens = some t := by
      rw [adOf_tokens, h_tok]; exact h_t
    rw [h1, h2, h3] at h_adj
    simp [h_comp] at h_adj

/-- A step inside a flow collection keeps directives off; the base close disarms the key and the
indentation check. -/
lemma flow_step_state {s s' : ScannerState} (h_ok : scanNextToken s = .ok (some s'))
    (h1 : 1 ≤ s.flowLevel) (h_ad : s.allowDirectives = false) :
    s'.allowDirectives = false ∧
      (s'.flowLevel = 0 → s'.simpleKeyAllowed = false ∧ s'.needIndentCheck = false) := by
  obtain ⟨p, c, hp, -, hk⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : p.flowLevel = s.flowLevel := preprocess_preserves_flowLevel _ _ _ hp
  have hpa : p.allowDirectives = false := (preprocess_preserves_allowDirectives _ _ _ hp).trans h_ad
  have hinp : p.inFlow = true := by unfold ScannerState.inFlow; simp; omega
  rcases hk with hk | ⟨sa, hsa, hk⟩
  · exact absurd hk (dispatchStructural_inFlow_no_success p s' c hinp hpa)
  have hfa : sa.flowLevel = s.flowLevel := by rcases hsa with rfl | rfl <;> exact hfl
  have haa : sa.allowDirectives = false := by rcases hsa with rfl | rfl <;> first | exact hpa | rfl
  rcases hk with hf | hi | hc
  · refine ⟨(dispatchFlowIndicators_preserves_allowDirectives hf).trans haa, ?_⟩
    intro h0
    unfold scanNextToken_dispatchFlowIndicators at hf
    simp only [bind, Except.bind, pure, Except.pure] at hf
    split at hf
    · cases hf
    · repeat' split at hf
      all_goals first
        | cases hf
        | (simp only [Except.ok.injEq, Option.some.injEq] at hf; subst hf)
        | skip
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel sa; omega
      · exact ⟨rfl, rfl⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel sa; omega
      · exact ⟨rfl, rfl⟩
      · rename_i hfe
        have := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hfe; omega
  · refine ⟨(dispatchBlockIndicators_preserves_allowDirectives hi).trans haa, fun h0 => ?_⟩
    have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi
    omega
  · refine ⟨(dispatchContent_preserves_allowDirectives _ _ _ hc).trans haa, fun h0 => ?_⟩
    have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc
    omega

/-- The pending repeat inside its node's flow collection, one step on. -/
lemma pend_flow {input : String} {s s' : ScannerState} {i : Nat} (path : ScanPrefix input s)
    (hL : LastProp s) (h_ok : scanNextToken s = .ok (some s')) (h1 : 1 ≤ s.flowLevel)
    (h_ad : s.allowDirectives = false) {k : SimpleKeyState} (hk0 : s.simpleKeyStack[0]? = some k)
    (hK : KeyOK k s i) {sc0 : ScannerState} (hA : AnchorHeld sc0 s (s.flowLevel - 1))
    (hi : i < (vals s).length) (hc : cl 0 (ML (some i) (vals s)) = true) :
    cl 0 (ML (some i) (vals s')) = true ∧ Pend s' i := by
  have hcl : cl 0 (ML (some i) (vals s')) = true := by
    rcases cl_step_or_conflict h_ok hc (fun j hj => by cases hj; exact hi) with h | h
    · exact h
    · have := (conflict_fresh path hL h).1; omega
  refine ⟨hcl, ?_⟩
  have B := bundle_of_prefix path
  have hsz := B.lkt.2.2
  have hsz' := (B.step h_ok).lkt.2.2
  have hM' : Marks s' (· < k.pos.line) := Marks.step h_ok hK.2.2 (fun p c hp hnf _ _ => by
    exfalso
    have := preprocess_preserves_flowLevel _ _ _ hp
    unfold ScannerState.inFlow at hnf; simp at hnf; omega)
  obtain ⟨had', hcz⟩ := flow_step_state h_ok h1 h_ad
  obtain ⟨hkeep, hclose⟩ := anchorHeld_of_flow_step h_ok h1 h_ad hA
  obtain ⟨p, c, hp, hks⟩ := scanNextToken_keyStack h_ok
  have hk0' : 0 < s.simpleKeyStack.size := by omega
  have hk0g : s.simpleKeyStack[0] = k := by
    have := hk0; rw [Array.getElem?_eq_getElem hk0'] at this; exact Option.some.inj this
  by_cases h0 : s'.flowLevel = 0
  · obtain ⟨hska, hnic⟩ := hcz h0
    obtain ⟨t, ht, htc⟩ := close_step_last h_ok h1 h0
    have hkey : s'.simpleKey = k := by
      rcases hks with h | ⟨h, hk'⟩ | h
      · have := congrArg Array.size h; simp at this; omega
      · have hs1 : s.simpleKeyStack.size = 1 := by
          have := congrArg Array.size h; simp at this; omega
        rw [hk', Array.back?_eq_getElem?, hs1]; simp [hk0]
      · have := congrArg Array.size h; omega
    refine .inr (.inl ⟨h0, ⟨t, ht, ?_⟩, hclose h0, fun _ =>
      ⟨⟨by rw [hkey]; exact hK.1, by rw [hkey]; exact hK.2.1, by rw [hkey]; exact hM'⟩,
        Nat.pos_of_ne_zero (close_step_col h_ok h1 h0), hnic⟩⟩)
    cases hv : t.val <;> simp_all [YamlToken.isFlowClose]
  · refine .inr (.inr ⟨by omega, had', ⟨k, ?_, hK.1, hK.2.1, hM'⟩, sc0, hkeep (by omega)⟩)
    rcases hks with h | ⟨h, -⟩ | h
    · rw [h, Array.getElem?_push_lt hk0']; simp [hk0g]
    · have hs2 : 0 < s.simpleKeyStack.size - 1 := by
        have := congrArg Array.size h; simp at this; omega
      rw [h]; simp [hs2]; exact hk0g
    · rw [h]; exact hk0

lemma step_len {s s' : ScannerState} (h_ok : scanNextToken s = .ok (some s')) :
    (vals s).length ≤ (vals s').length := by
  obtain ⟨p, c, -, hext, hk⟩ := step_shape h_ok
  obtain ⟨M0, hv0, -⟩ := hext.plainExt
  have h1 : (vals s).length ≤ (vals p).length := by rw [hv0, List.length_append]; omega
  rcases hk with hd | hr | ⟨-, -, hcs⟩
  · obtain ⟨M, hv, -⟩ := directive_plainExt hd
    rw [hv, List.length_append]; omega
  · obtain ⟨R, N, t, hR, hv, -⟩ := hr
    have := hR.length
    rw [hv]; simp only [List.length_append]; omega
  · obtain ⟨t, -, ht⟩ := dispatchContent_tokens_push_node hcs.2.2
    have : (vals s').length = (vals p).length + 1 := by simp [vals, toks, ht, adOf_tokens]
    omega

/-- One scanner step keeps the masked reading clean. -/
lemma Inv.step {input : String} {s s' : ScannerState} (path : ScanPrefix input s)
    (hL : LastProp s) (h_ok : scanNextToken s = .ok (some s')) (hI : Inv s) : Inv s' := by
  obtain ⟨m, hc, hm⟩ := hI
  cases m with
  | none =>
    rcases cl_step_or_conflict (m := none) h_ok hc (fun _ h => by cases h) with h | h
    · exact ⟨none, h, fun _ h => by cases h⟩
    · obtain ⟨i, hi, hci, hp⟩ := pend_of_conflict path h_ok hL hc h
      exact ⟨some i, hci, fun j hj => by cases hj; exact ⟨hi, hp⟩⟩
  | some i =>
    obtain ⟨hi, hp⟩ := hm i rfl
    have keep : cl 0 (ML (some i) (vals s')) = true → Pend s' i → Inv s' := fun h1 h2 =>
      ⟨some i, h1, fun j hj => by
        cases hj
        refine ⟨?_, h2⟩
        have := step_len h_ok; omega⟩
    have done : cl 0 (vals s') = true → Inv s' := fun h => ⟨none, h, fun _ h => by cases h⟩
    rcases hp with ⟨h0, hK, hlk, hd, hx⟩ | ⟨h0, hnl, hnc, hK⟩ | ⟨h1, had, ⟨k, hk0, hK⟩, sc0, hA⟩
    · rcases pend_prop path hL h_ok h0 hK hlk hd hx hi hc with h | ⟨h1, h2⟩
      · exact done h
      · exact keep h1 h2
    · exact done (pend_node path hL h_ok h0 hnl hnc hK hi hc)
    · obtain ⟨h1', h2⟩ := pend_flow path hL h_ok h1 had hk0 hK hA hi hc
      exact keep h1' h2

lemma Inv_scanLoop {input : String} : ∀ (fuel : Nat) (s : ScannerState)
    (ts : Array (Positioned YamlToken)), ScanPrefix input s → LastProp s → Inv s →
    scanLoop s fuel = .ok ts → cl 0 (toks ts) = true := by
  intro fuel
  induction fuel with
  | zero => intro s ts _ _ _ h; simp [scanLoop] at h
  | succ n ih =>
    intro s ts path hL hI h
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
            · rename_i _ _ hdn _ _ hfv
              simp only [Except.ok.injEq] at h; subst h
              have hd : danglingNodePos? s = none := by
                unfold scanLoop_checkDanglingNode at hdn; split at hdn
                · cases hdn
                · assumption
              have hu : underIndentedFlowValuePos? s = none := by
                unfold scanLoop_checkFlowValueIndent at hfv; split at hfv
                · cases hfv
                · assumption
              obtain ⟨m, hc, hm⟩ := hI
              have hc0 : cl 0 (vals s) = true := by
                cases m with
                | none => exact hc
                | some i =>
                  exfalso
                  rcases (hm i rfl).2 with ⟨-, -, -, hd', -⟩ | ⟨-, -, hnc, -⟩ | ⟨h1, -⟩
                  · exact hd' hd
                  · exact hnc ⟨hd, hu⟩
                  · omega
              obtain ⟨M, hv, hM⟩ := unwindIndents_plainExt s (-1)
              show cl 0 (vals ((unwindIndents s (-1)).emit .streamEnd)) = true
              rw [vals_emit, hv, cl_append, cl_append, hc0, cl_plain _ M hM]
              simp [cl, nonPh, kind]
    · rename_i s' hs'
      exact ih s' ts (path.step hs') (hL.step hs') (hI.step path hL hs') h

lemma Inv_seed (input : String) : LastProp (scanSeed input) ∧ Inv (scanSeed input) := by
  have hv : vals (scanSeed input) = [.streamStart] := by
    unfold scanSeed
    split <;> simp [vals, toks, L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens, ScannerState.emit, ScannerState.mk']
  exact ⟨fun h => absurd (by rw [hv]; simp [lk, nonPh, kind]) h,
    none, by rw [ML, hv]; simp [cl, nonPh, kind], fun _ h => by cases h⟩

/-- `scanFiltered`'s output has no two adjacent real properties of one kind. -/
lemma scanFiltered_cl (input : String) (ts : Array (Positioned YamlToken))
    (h : scanFiltered input = .ok ts) : cl 0 (toks ts) = true := by
  unfold scanFiltered at h
  split at h
  · rename_i ts0 h0
    simp only [Except.ok.injEq] at h; subst h
    rw [toks_filter, cl_filter]
    exact Inv_scanLoop _ _ ts0 .seed (Inv_seed input).1 (Inv_seed input).2 h0
  · contradiction

/-- **`scanFiltered` repeats no property**: of two adjacent tokens of its output, the first is no
property or the two differ in kind. -/
lemma scanFiltered_noRepeat (input : String) (ts : Array (Positioned YamlToken))
    (h : scanFiltered input = .ok ts) (i : Nat) (a b : YamlToken)
    (ha : (toks ts)[i]? = some a) (hb : (toks ts)[i + 1]? = some b) :
    kind a = 0 ∨ kind a ≠ kind b := by
  have hc := scanFiltered_cl input ts h
  refine cl_adjacent (toks ts) 0 (fun t ht => ?_) hc i a b ha hb
  unfold scanFiltered at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h
    rw [toks_filter] at ht
    exact (List.mem_filter.mp ht).2
  · contradiction

end StepS

end L4YAML.Proofs.PropsAdjacent

end Blanket
