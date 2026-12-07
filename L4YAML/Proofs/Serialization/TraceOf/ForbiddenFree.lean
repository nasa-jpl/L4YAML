/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Production.Acceptance.Quoted

/-!
# `[206] c-forbidden`-free spans (item 574)

`SForbiddenFree`, the premise item 572 priced for
`[207] l-bare-document`, and its algebra: empty spans, shorter spans, a span's tail, two spans joined, a span
that crosses no break, and the reading of `[206]` as `Grammar.isCForbiddenPrefix`.  No grammar
statement uses the predicate yet.

Capstone: 7.7 (`parse_iff_grammar`, `IffGap.verdict`), through item 572's NEXT.
-/

@[expose] public section

namespace L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates L4YAML.Proofs.Acceptance

/-- A line start inside the text of `s`: the split point `pre` is the start of `s` at column 0,
    or stands right behind a line break. -/
def SLineStart (s : SurfPos) (pre : List Char) : Prop :=
  (pre = [] ∧ s.col = 0) ∨ ∃ b, pre.getLast? = some b ∧ isLineBreakProp b

/-- The span from `s` to `s'` holds no `[206] c-forbidden`: no line start strictly inside it
    begins `---` / `...` followed by white space, a break or the end of input.  The exclusion
    `[207] l-bare-document` states of its content (§9.1.2).  Declared here, beside its algebra,
    and not yet a premise of `SLBareDocument` (item 572 priced that change; the flip moves the
    two definitions to `Surface/Document.lean`). -/
def SForbiddenFree (s s' : SurfPos) : Prop :=
  ∀ pre post, s.chars = pre ++ post →
    pre.length < s.chars.length - s'.chars.length →
    SLineStart s pre → ¬ SCForbidden ⟨post, 0⟩

/-- The follower test of `[206]`, `Prop` and `Bool` readings. -/
lemma isMarkerFollower_iff (l : List Char) :
    Surface.isMarkerFollower l ↔ Grammar.isMarkerFollower l = true := by
  cases l with
  | nil => simp [Surface.isMarkerFollower, Grammar.isMarkerFollower]
  | cons c t =>
    simp [Surface.isMarkerFollower, Grammar.isMarkerFollower, isWhiteSpaceProp, isSpaceProp,
      isTabProp, isLineBreakProp, isLineFeedProp, isCarriageReturnProp, or_assoc]

/-- `[206]` at a column-0 text, read as the executable prefix test. -/
lemma sCForbidden_iff (l : List Char) :
    SCForbidden ⟨l, 0⟩ ↔ Grammar.isCForbiddenPrefix l = true := by
  constructor
  · intro h
    cases h with
    | directivesEnd rest hF => simpa [Grammar.isCForbiddenPrefix] using (isMarkerFollower_iff rest).1 hF
    | documentEnd rest hF => simpa [Grammar.isCForbiddenPrefix] using (isMarkerFollower_iff rest).1 hF
  · intro h
    unfold Grammar.isCForbiddenPrefix at h
    split at h
    · exact .directivesEnd _ ((isMarkerFollower_iff _).2 h)
    · exact .documentEnd _ ((isMarkerFollower_iff _).2 h)
    · exact absurd h (by simp)

/-- The scanner's conservative exclusion (`NotDocMarker`) excludes `[206]`. -/
lemma not_sCForbidden_of_notDocMarker {sp : SurfPos} (h : NotDocMarker sp) (h0 : sp.col = 0) :
    ¬ SCForbidden ⟨sp.chars, 0⟩ := by
  intro hf
  obtain ⟨hd, he⟩ := h h0
  generalize hc : sp.chars = l at hf hd he
  cases hf with
  | directivesEnd rest _ => exact hd rest rfl
  | documentEnd rest _ => exact he rest rfl

private lemma getLast?_append_ne {p q : List Char} (h : q ≠ []) :
    (p ++ q).getLast? = q.getLast? := by
  rw [List.getLast?_append]
  cases hq : q.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hq) h
  | some x => rfl

/-- A span with no text is free. -/
lemma nil {s s' : SurfPos} (h : s.chars.length ≤ s'.chars.length) : SForbiddenFree s s' := by
  intro pre post _ hlt _
  omega

/-- A shorter span of the same start is free. -/
lemma shorten {s s' s'' : SurfPos} (h : SForbiddenFree s s')
    (hle : s'.chars.length ≤ s''.chars.length) : SForbiddenFree s s'' := by
  intro pre post hs hlt hl
  exact h pre post hs (by omega) hl

/-- The tail of a free span is free: `m` stands `p` behind `s`, and is at column 0 only at a
    line start of `s`. -/
lemma tail {s m s' : SurfPos} {p : List Char} (h : SForbiddenFree s s')
    (hs : s.chars = p ++ m.chars) (hcol : m.col = 0 → SLineStart s p) : SForbiddenFree m s' := by
  intro pre post hm hlt hl
  refine h (p ++ pre) post (by rw [hs, hm, List.append_assoc]) ?_ ?_
  · rw [hs] at *; simp only [List.length_append] at *; omega
  · rcases hl with ⟨rfl, h0⟩ | ⟨b, hb, hbr⟩
    · simpa using hcol h0
    · refine Or.inr ⟨b, ?_, hbr⟩
      have hne : pre ≠ [] := by rintro rfl; simp at hb
      rw [getLast?_append_ne hne]; exact hb

/-- Two free spans joined are free: a line start of `s` at the joint puts `m` at column 0. -/
lemma append {s m s' : SurfPos} {p : List Char} (h₁ : SForbiddenFree s m)
    (h₂ : SForbiddenFree m s') (hs : s.chars = p ++ m.chars)
    (hcol : SLineStart s p → m.col = 0) : SForbiddenFree s s' := by
  intro pre post hpre hlt hl
  by_cases hlen : pre.length < p.length
  · exact h₁ pre post hpre (by rw [hs]; simp only [List.length_append]; omega) hl
  · have hpp : p ++ m.chars = pre ++ post := by rw [← hs, hpre]
    obtain ⟨q, rfl, hq⟩ : ∃ q, pre = p ++ q ∧ m.chars = q ++ post := by
      rcases List.append_eq_append_iff.1 hpp with ⟨a, ha, hb⟩ | ⟨c, hc, hd⟩
      · exact ⟨a, ha, hb⟩
      · have : c = [] := by
          have := congrArg List.length hc; simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst this
        exact ⟨[], by simpa using hc.symm, by simpa using hd.symm⟩
    refine h₂ q post hq ?_ ?_
    · rw [hs] at hlt; simp only [List.length_append] at hlt; omega
    · rcases hl with ⟨hnil, h0⟩ | ⟨b, hb, hbr⟩
      · have hp : p = [] ∧ q = [] := by simpa using hnil
        obtain ⟨rfl, rfl⟩ := hp
        exact Or.inl ⟨rfl, hcol (Or.inl ⟨rfl, h0⟩)⟩
      · by_cases hq0 : q = []
        · subst hq0
          exact Or.inl ⟨rfl, hcol (Or.inr ⟨b, by simpa using hb, hbr⟩)⟩
        · exact Or.inr ⟨b, by rw [getLast?_append_ne hq0] at hb; exact hb, hbr⟩

/-- A span with no line break before its last character is free when its start is not `[206]`:
    a line's text, with or without the break that ends it. -/
lemma oneLine {s s' : SurfPos} {body : List Char} (hs : s.chars = body ++ s'.chars)
    (hbody : ∀ c ∈ body.dropLast, ¬ isLineBreakProp c)
    (h0 : s.col = 0 → ¬ SCForbidden ⟨s.chars, 0⟩) : SForbiddenFree s s' := by
  intro pre post hpre hlt hl
  rcases hl with ⟨rfl, hc⟩ | ⟨b, hb, hbr⟩
  · have : post = s.chars := by simpa using hpre.symm
    rw [this]; exact h0 hc
  · exfalso
    have hlen : pre.length < body.length := by
      rw [hs] at hlt; simp only [List.length_append] at hlt; omega
    have hpb : pre <+: body :=
      List.prefix_of_prefix_length_le ⟨post, hpre.symm⟩ ⟨s'.chars, hs.symm⟩ (Nat.le_of_lt hlen)
    have hpd : pre <+: body.dropLast := by
      obtain ⟨t, rfl⟩ := hpb
      have ht : t ≠ [] := by rintro rfl; simp at hlen
      rw [List.dropLast_append_of_ne_nil ht]
      exact List.prefix_append _ _
    exact hbody b (hpd.subset (List.mem_of_getLast? hb)) hbr

/-- The dispatch half of the scanner-side fact: at column 0 on `[206]`, a structural dispatch
    that does not refuse IS the marker's own step (`---` or `...`); no content step starts
    there. -/
lemma dispatchStructural_of_boundary {s : ScannerState} {c : Char} {r : Option ScannerState}
    (h0 : s.col = 0) (hb : atDocumentBoundary s = true)
    (h : scanNextToken_dispatchStructural s c = .ok r) :
    (atDocumentStart s = true ∧ r = some (scanDocumentStart s)) ∨
      (atDocumentEnd s = true ∧ ∃ s', scanDocumentEnd s = .ok s' ∧ r = some s') := by
  have hc : (s.col == 0) = true := by simp [h0]
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · by_cases hs : atDocumentStart s = true
      · simp only [hc, hs, Bool.and_self, ite_true] at h
        exact Or.inl ⟨hs, by injection h with h; exact h.symm⟩
      · have he : atDocumentEnd s = true := by
          simp only [atDocumentBoundary, Bool.or_eq_true] at hb
          exact hb.resolve_left hs
        simp only [hc, hs, he, Bool.and_self, Bool.and_false, Bool.false_eq_true, ite_false,
          ite_true] at h
        cases hd : scanDocumentEnd s with
        | error e => rw [hd] at h; exact absurd h (by simp)
        | ok s' =>
          rw [hd] at h
          exact Or.inr ⟨he, s', rfl, by injection h with h; exact h.symm⟩

end L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
