/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
public import L4YAML.Proofs.Serialization.TraceOf.StopCut

/-!
# Truncation: a derivation does not read behind its end

`cut t p` drops the last `t` characters of the text at `p`.  A production derived from `s` to `m`
is derived from `cut t s` to `cut t m` when `t` characters are left at `m` and the cut is at a
line start of the text at `s` (`LineAt`).  Every lookahead of the grammar holds at the end of
input; the line start is what a plain scalar's `-x`, `:x`, `?x` need.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan

/-- The position `p` in the text without its last `t` characters. -/
def cut (t : Nat) (p : SurfPos) : SurfPos := ⟨p.chars.take (p.chars.length - t), p.col⟩

/-- The last `t` characters of `cs` start a line, or are none or all of `cs`. -/
def LineAt (t : Nat) (cs : List Char) : Prop :=
  0 < t → t < cs.length → ∃ b, cs[cs.length - t - 1]? = some b ∧ (b = '\n' ∨ b = '\r')

/-- `R` survives the removal of the text behind its end, at a line start. -/
abbrev Tr (R : SurfPos → SurfPos → Prop) : Prop :=
  ∀ {t : Nat} {s m : SurfPos}, R s m → t ≤ m.chars.length → LineAt t s.chars →
    R (cut t s) (cut t m)

/-- `Tr` for an event-annotated relation. -/
abbrev TrT (R : TRel) : Prop :=
  ∀ {t : Nat} {s m : SurfPos} {ev : List Event}, R s m ev → t ≤ m.chars.length →
    LineAt t s.chars → R (cut t s) (cut t m) ev

/-- `TrT` with explicit binders, for the combinators. -/
abbrev TrE (R : TRel) : Prop :=
  ∀ (t : Nat) (s m : SurfPos) (ev : List Event), R s m ev → t ≤ m.chars.length →
    LineAt t s.chars → R (cut t s) (cut t m) ev

/-- A lookahead that survives the removal of text behind it. -/
abbrev TrAt (P : SurfPos → Prop) : Prop :=
  ∀ {t : Nat} {s : SurfPos}, P s → t ≤ s.chars.length → P (cut t s)

lemma LineAt.suffix {t : Nat} {cs cs' : List Char} (h : LineAt t cs) (hs : cs' <:+ cs) :
    LineAt t cs' := by
  intro h0 hlt
  obtain ⟨pre, rfl⟩ := hs
  obtain ⟨b, hb, hbr⟩ := h h0 (by simp only [List.length_append]; omega)
  refine ⟨b, ?_, hbr⟩
  rw [← hb, List.length_append, List.getElem?_append_right (by omega)]
  congr 1; omega

@[simp] lemma cut_col (t : Nat) (p : SurfPos) : (cut t p).col = p.col := rfl

lemma cut_zero (p : SurfPos) : cut 0 p = p := by simp [cut]

lemma cut_cons {t : Nat} {c : Char} {rest : List Char} {col col' : Nat} (h : t ≤ rest.length) :
    cut t ⟨c :: rest, col⟩ = ⟨c :: (cut t ⟨rest, col'⟩).chars, col⟩ := by
  simp only [cut, List.length_cons, SurfPos.mk.injEq, and_true]
  rw [show rest.length + 1 - t = (rest.length - t) + 1 by omega, List.take_succ_cons]

lemma cut_nil {t : Nat} {col : Nat} : cut t ⟨[], col⟩ = ⟨[], col⟩ := by simp [cut]

/-- The cut text at `p` is empty or starts as the text at `p` does. -/
lemma cut_cases (t : Nat) (p : SurfPos) :
    (cut t p).chars = [] ∨
      ∃ c r, p.chars = c :: r ∧ t ≤ r.length ∧ (cut t p).chars = c :: (cut t ⟨r, 0⟩).chars := by
  obtain ⟨cs, col⟩ := p
  cases cs with
  | nil => left; simp [cut]
  | cons c rest =>
    by_cases h : t ≤ rest.length
    · right; exact ⟨c, rest, rfl, h, by rw [cut_cons (col' := 0) h]⟩
    · left; simp only [cut, List.length_cons]
      rw [show rest.length + 1 - t = 0 by omega]; rfl

/-- The span between two positions is the span between their cuts. -/
lemma cut_span {t : Nat} {s m : SurfPos} {run : List Char} (h : s.chars = run ++ m.chars)
    (ht : t ≤ m.chars.length) : (cut t s).chars = run ++ (cut t m).chars := by
  simp only [cut, h, List.length_append]
  rw [show run.length + m.chars.length - t = run.length + (m.chars.length - t) by omega,
    List.take_length_add_append]

lemma cut_append {t : Nat} {pre rest : List Char} {col col' : Nat} (h : t ≤ rest.length) :
    cut t ⟨pre ++ rest, col⟩ = ⟨pre ++ (cut t ⟨rest, col'⟩).chars, col⟩ := by
  have := cut_span (t := t) (s := ⟨pre ++ rest, col⟩) (m := ⟨rest, col'⟩) rfl h
  rw [← this]; rfl

lemma span_cut {t : Nat} {a b : SurfPos} (hb : t ≤ b.chars.length)
    (hab : b.chars.length ≤ a.chars.length) : span (cut t a) (cut t b) = span a b := by
  simp only [span, cut, List.length_take, List.take_take]
  congr 1; omega

/-- A character that is no line break is not cut off behind its predecessor. -/
lemma lineAt_cons {t : Nat} {c d : Char} {rest : List Char} (hl : LineAt t (c :: d :: rest))
    (ht : t ≤ rest.length + 1) (hc : c ≠ '\n' ∧ c ≠ '\r') : t ≤ rest.length := by
  by_cases h : t ≤ rest.length
  · exact h
  · obtain ⟨b, hb, hbr⟩ := hl (by omega) (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at hb
    rw [show rest.length + 1 + 1 - t - 1 = 0 by omega] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    rcases hbr with e | e
    · exact absurd e hc.1
    · exact absurd e hc.2

/-! ## Combinators -/

lemma gchar_cut {p : Char → Prop} : Tr (GChar p) := by
  intro t s m h ht _
  match h with
  | .mk c rest col hc => rw [cut_cons (col' := col + 1) ht]; exact .mk c _ col hc

lemma glit_cut {ch : Char} : Tr (GLit ch) := by
  intro t s m h ht _
  match h with
  | .mk rest col => rw [cut_cons (col' := col + 1) ht]; exact .mk _ col

lemma gnot_gchar_cut {p : Char → Prop} : TrAt (GNot (GChar p)) := by
  intro t s h ht s' h'
  obtain ⟨cs, col⟩ := s
  rcases cut_cases t ⟨cs, col⟩ with e | ⟨c, r, e₁, hr, e₂⟩
  · generalize hq : cut t ⟨cs, col⟩ = q at h' e
    cases h'; cases e
  · simp only at e₁; subst e₁
    rw [cut_cons (col' := col + 1) hr] at h'
    match h' with
    | .mk _ _ _ hc => exact h _ (.mk c r col hc)

lemma gstar_cut {P : SurfPos → SurfPos → Prop} (hP : Tr P)
    (hS : ∀ a b, P a b → b.chars <:+ a.chars) : Tr (GStar P) := by
  intro t s m h ht hl
  induction h with
  | nil s => exact .nil _
  | cons s₁ s₂ s₃ hp hs ih =>
    exact .cons _ _ _ (hP hp (Nat.le_trans ht (gstar_suffix hS hs).length_le) hl)
      (ih ht (hl.suffix (hS _ _ hp)))

lemma gplus_cut {P : SurfPos → SurfPos → Prop} (hP : Tr P)
    (hS : ∀ a b, P a b → b.chars <:+ a.chars) : Tr (GPlus P) := by
  intro t s m h ht hl
  match h with
  | .mk _ s₂ _ hp hs =>
    exact .mk _ _ _ (hP hp (Nat.le_trans ht (gstar_suffix hS hs).length_le) hl)
      (gstar_cut hP hS hs ht (hl.suffix (hS _ _ hp)))

lemma gopt_cut {P : SurfPos → SurfPos → Prop} (hP : Tr P) : Tr (GOpt P) := by
  intro t s m h ht hl
  match h with
  | .none _ => exact .none _
  | .some _ _ hp => exact .some _ _ (hP hp ht hl)

lemma gseq_cut {P Q : SurfPos → SurfPos → Prop} (hP : Tr P) (hQ : Tr Q)
    (hSP : ∀ a b, P a b → b.chars <:+ a.chars)
    (hS : ∀ a b, Q a b → b.chars <:+ a.chars) : Tr (GSeq P Q) := by
  intro t s m h ht hl
  match h with
  | .mk _ s₂ _ hp hq =>
    exact .mk _ _ _ (hP hp (Nat.le_trans ht (hS _ _ hq).length_le) hl)
      (hQ hq ht (hl.suffix (hSP _ _ hp)))

lemma galt_cut {P Q : SurfPos → SurfPos → Prop} (hP : Tr P) (hQ : Tr Q) : Tr (GAlt P Q) := by
  intro t s m h ht hl
  match h with
  | .left _ _ hp => exact .left _ _ (hP hp ht hl)
  | .right _ _ hq => exact .right _ _ (hQ hq ht hl)

lemma galt_suf {P Q : SurfPos → SurfPos → Prop} (hP : ∀ a b, P a b → b.chars <:+ a.chars)
    (hQ : ∀ a b, Q a b → b.chars <:+ a.chars) : ∀ a b, GAlt P Q a b → b.chars <:+ a.chars := by
  intro a b h
  match h with
  | .left _ _ hp => exact hP _ _ hp
  | .right _ _ hq => exact hQ _ _ hq

/-! ## Chapters 5–6 -/

lemma sbBreak_cut : Tr SBBreak := by
  intro t s m h ht _
  match h with
  | .crLf rest col =>
    rw [cut_cons (col' := 0) (Nat.le_succ_of_le ht), cut_cons (c := '\n') (col' := 0) ht]
    exact .crLf _ col
  | .cr rest col => rw [cut_cons (col' := 0) ht]; exact .cr _ col
  | .lf rest col => rw [cut_cons (col' := 0) ht]; exact .lf _ col

lemma sbComment_cut : Tr SBComment := by
  intro t s m h ht hl
  match h with
  | .break _ _ hb => exact .break _ _ (sbBreak_cut hb ht hl)
  | .eof col => rw [cut_nil]; exact .eof col

lemma sswhite_cut : Tr SSWhite := by
  intro t s m h ht _
  match h with
  | .space rest col => rw [cut_cons (col' := col + 1) ht]; exact .space _ col
  | .tab rest col => rw [cut_cons (col' := col + 1) ht]; exact .tab _ col

lemma sIndent_cut {n : Nat} : Tr (SIndent n) := by
  intro t s m h ht hl
  clear hl
  induction h with
  | zero s => exact .zero _
  | succ n rest col s' hi ih =>
    rw [cut_cons (col' := col + 1) (Nat.le_trans ht (sIndent_suffix hi).length_le)]
    exact .succ n _ col _ (ih ht)

lemma sIndentLt_cut {n : Nat} : Tr (SIndentLt n) := by
  rintro t s m ⟨k, hk, h⟩ ht hl; exact ⟨k, hk, sIndent_cut h ht hl⟩

lemma sIndentLe_cut {n : Nat} : Tr (SIndentLe n) := by
  rintro t s m ⟨k, hk, h⟩ ht hl; exact ⟨k, hk, sIndent_cut h ht hl⟩

lemma indentLeEnd_cut {n : Nat} : Tr (fun a b => SIndentLe n a b ∧ b.chars = []) := by
  rintro t s m ⟨h, he⟩ ht _
  have : t = 0 := by rw [he] at ht; simpa using ht
  subst this
  rw [cut_zero, cut_zero]; exact ⟨h, he⟩

lemma indentLeEnd_suffix {n : Nat} :
    ∀ a b, (fun a b => SIndentLe n a b ∧ b.chars = []) a b → b.chars <:+ a.chars :=
  fun _ _ h => sIndentLe_suffix h.1

lemma sSeparateInLine_cut : Tr SSeparateInLine := by
  intro t s m h ht hl
  match h with
  | .whites _ _ hw =>
    exact .whites _ _ (gplus_cut sswhite_cut (fun _ _ => sswhite_suffix) hw ht hl)
  | .startOfLine chars => exact .startOfLine _

lemma sFlowLinePrefix_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SFlowLinePrefix n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SFlowLinePrefix n (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ _ h0 h1 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparateInLine_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ (cut t s₁) _
      (sIndent_cut h0 (by omega) hl)
      ((gopt_cut sSeparateInLine_cut) h1 (by omega) a0)

lemma sLEmpty_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SLEmpty n c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SLEmpty n c (cut t s) (cut t m) := by
  match h with
  | .block _ _ s₁ _ _ p_hc h0 h1 =>
    have u0 := gopt_suffix (fun _ _ h => sIndentLe_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sbBreak_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .block _ _ (cut t s₁) _ _ p_hc
      ((gopt_cut sIndentLe_cut) h0 (by omega) hl)
      (sbBreak_cut h1 (by omega) a0)
  | .flow _ _ s₁ _ _ p_hc h0 h1 =>
    have u0 := gopt_suffix (fun _ _ h => sFlowLinePrefix_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sbBreak_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .flow _ _ (cut t s₁) _ _ p_hc
      ((gopt_cut sFlowLinePrefix_cut) h0 (by omega) hl)
      (sbBreak_cut h1 (by omega) a0)
  | .flowLt _ _ s₁ _ _ p_hc h0 h1 =>
    have u0 := sIndentLt_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sbBreak_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .flowLt _ _ (cut t s₁) _ _ p_hc
      (sIndentLt_cut h0 (by omega) hl)
      (sbBreak_cut h1 (by omega) a0)

lemma scNbCommentText_cut : Tr SCNbCommentText := by
  intro t s m h ht hl
  match h with
  | .mk rest col _ h0 =>
    have u0 := gstar_suffix (fun _ _ h => gchar_suffix h) h0
    have l0 : m.chars.length ≤ rest.length := u0.length_le
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .mk _ col _ (gstar_cut gchar_cut (fun _ _ h => gchar_suffix h) h0 ht
      (hl.suffix (List.suffix_cons _ _)))

lemma ssbComment_cut {t : Nat} {s m : SurfPos}
    (h : SSBComment s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SSBComment (cut t s) (cut t m) := by
  match h with
  | .withSep _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := sSeparateInLine_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => scNbCommentText_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := sbComment_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .withSep _ (cut t s₁) (cut t s₂) _
      (sSeparateInLine_cut h0 (by omega) hl)
      ((gopt_cut scNbCommentText_cut) h1 (by omega) a0)
      (sbComment_cut h2 (by omega) a1)
  | .noSep _ _ h0 =>
    have u0 := sbComment_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .noSep _ _ (sbComment_cut h0 (by omega) hl)

lemma slComment_cut {t : Nat} {s m : SurfPos}
    (h : SLComment s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SLComment (cut t s) (cut t m) := by
  match h with
  | .mk _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := sSeparateInLine_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => scNbCommentText_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := sbComment_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .mk _ (cut t s₁) (cut t s₂) _
      (sSeparateInLine_cut h0 (by omega) hl)
      ((gopt_cut scNbCommentText_cut) h1 (by omega) a0)
      (sbComment_cut h2 (by omega) a1)

lemma sslComments_cut : Tr SSLComments := by
  intro t s m h ht hl
  match h with
  | .withComment _ _ _ h0 h1 =>
    have u1 := gstar_suffix (fun _ _ h => slComment_suffix h) h1
    exact .withComment _ _ _ (ssbComment_cut h0 (Nat.le_trans ht u1.length_le) hl)
      (gstar_cut slComment_cut (fun _ _ h => slComment_suffix h) h1 ht
        (hl.suffix (ssbComment_suffix h0)))
  | .startOfLine chars _ h0 =>
    exact .startOfLine _ _ (gstar_cut slComment_cut (fun _ _ h => slComment_suffix h) h0 ht hl)

lemma sSeparateLines_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SSeparateLines n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SSeparateLines n (cut t s) (cut t m) := by
  match h with
  | .commented _ _ s₁ _ h0 h1 =>
    have u0 := sslComments_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sFlowLinePrefix_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .commented _ _ (cut t s₁) _
      (sslComments_cut h0 (by omega) hl)
      (sFlowLinePrefix_cut h1 (by omega) a0)
  | .inline _ _ _ h0 =>
    have u0 := sSeparateInLine_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .inline _ _ _ (sSeparateInLine_cut h0 (by omega) hl)

lemma sSeparate_cut {n : Nat} {c : YamlContext} : Tr (SSeparate n c) := by
  intro t s m h ht hl
  cases c <;> first | exact sSeparateLines_cut h ht hl | exact sSeparateInLine_cut h ht hl


/-! ## Properties -/

lemma uriEscapes_cut {t : Nat} {s m : SurfPos} (h : UriEscapes s.chars m.chars)
    (ht : t ≤ m.chars.length) : UriEscapes (cut t s).chars (cut t m).chars := by
  obtain ⟨run, e, ok⟩ := h
  exact ⟨run, cut_span e ht, ok⟩

lemma scNsTagProperty_cut : Tr SCNsTagProperty := by
  intro t s m h ht hl
  match h with
  | .verbatim rest col s₁ s₂ _ h0 h1 h2 hu =>
    have u0 := glit_suffix h0
    have u1 := gplus_suffix (fun _ _ h => gchar_suffix h) h1
    have u2 := glit_suffix h2
    have l0 : s₁.chars.length ≤ rest.length := u0.length_le
    have l1 := u1.length_le
    have l2 := u2.length_le
    have a : LineAt t rest := hl.suffix (List.suffix_cons _ _)
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .verbatim _ col _ _ _ (glit_cut h0 (by omega) a)
      (gplus_cut gchar_cut (fun _ _ h => gchar_suffix h) h1 (by omega) (a.suffix u0))
      (glit_cut h2 ht ((a.suffix u0).suffix u1)) (uriEscapes_cut hu (by omega))
  | .secondary srest col _ h0 h1 hu =>
    have u0 := gstar_suffix (fun _ _ h => gchar_suffix h) h0
    have l0 : m.chars.length ≤ srest.length := u0.length_le
    show SCNsTagProperty (cut t ⟨['!', '!'] ++ srest, col⟩) _
    rw [cut_append (col' := col + 2) (by omega)]
    exact .secondary _ col _
      (gstar_cut gchar_cut (fun _ _ h => gchar_suffix h) h0 ht
        (hl.suffix ((List.suffix_cons _ _).trans (List.suffix_cons _ _))))
      (gnot_gchar_cut h1 ht) (uriEscapes_cut (s := ⟨srest, col + 2⟩) hu ht)
  | .named rest col s₁ s₂ _ h0 h1 h2 h3 hu =>
    have u0 := gplus_suffix (fun _ _ h => gchar_suffix h) h0
    have u1 := glit_suffix h1
    have u2 := gstar_suffix (fun _ _ h => gchar_suffix h) h2
    have l0 : s₁.chars.length ≤ rest.length := u0.length_le
    have l1 := u1.length_le
    have l2 := u2.length_le
    have a : LineAt t rest := hl.suffix (List.suffix_cons _ _)
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .named _ col _ _ _ (gplus_cut gchar_cut (fun _ _ h => gchar_suffix h) h0 (by omega) a)
      (glit_cut h1 (by omega) (a.suffix u0))
      (gstar_cut gchar_cut (fun _ _ h => gchar_suffix h) h2 ht ((a.suffix u0).suffix u1))
      (gnot_gchar_cut h3 ht) (uriEscapes_cut hu ht)
  | .nonSpecific rest col h0 =>
    rw [cut_cons (col' := col + 1) ht]
    exact .nonSpecific _ col (gnot_gchar_cut h0 ht)
  | .primary rest col _ h0 h1 hu =>
    have u0 := gplus_suffix (fun _ _ h => gchar_suffix h) h0
    have l0 : m.chars.length ≤ rest.length := u0.length_le
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .primary _ col _ (gplus_cut gchar_cut (fun _ _ h => gchar_suffix h) h0 ht (hl.suffix (List.suffix_cons _ _)))
      (gnot_gchar_cut h1 ht) (uriEscapes_cut (s := ⟨rest, col + 1⟩) hu ht)

lemma scNsAnchorProperty_cut : Tr SCNsAnchorProperty := by
  intro t s m h ht hl
  match h with
  | .mk rest col _ h0 h1 =>
    have u0 := gplus_suffix (fun _ _ h => gchar_suffix h) h0
    have l0 : m.chars.length ≤ rest.length := u0.length_le
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .mk _ col _ (gplus_cut gchar_cut (fun _ _ h => gchar_suffix h) h0 ht (hl.suffix (List.suffix_cons _ _)))
      (gnot_gchar_cut h1 ht)

lemma scNsAliasNode_cut : Tr SCNsAliasNode := by
  intro t s m h ht hl
  match h with
  | .mk rest col _ h0 h1 =>
    have u0 := gplus_suffix (fun _ _ h => gchar_suffix h) h0
    have l0 : m.chars.length ≤ rest.length := u0.length_le
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .mk _ col _ (gplus_cut gchar_cut (fun _ _ h => gchar_suffix h) h0 ht (hl.suffix (List.suffix_cons _ _)))
      (gnot_gchar_cut h1 ht)

/-! ## Scalars -/

lemma snbDoubleChar_cut : Tr SNbDoubleChar := by
  intro t s m h ht _
  match h with
  | .plain c rest col h1 h2 h3 =>
    rw [cut_cons (col' := col + 1) ht]; exact .plain c _ col h1 h2 h3
  | .escape ec rest col hv =>
    show SNbDoubleChar (cut t ⟨['\\', ec] ++ rest, col⟩) _
    rw [cut_append (col' := col + 2) ht]; exact .escape ec _ col hv
  | .hexEscape2 rest col h1 h2 x1 x2 =>
    show SNbDoubleChar (cut t ⟨['\\', 'x', h1, h2] ++ rest, col⟩) _
    rw [cut_append (col' := col + 4) ht]; exact .hexEscape2 _ col h1 h2 x1 x2
  | .hexEscape4 rest col h1 h2 h3 h4 x1 x2 x3 x4 hV =>
    show SNbDoubleChar (cut t ⟨['\\', 'u', h1, h2, h3, h4] ++ rest, col⟩) _
    rw [cut_append (col' := col + 6) ht]; exact .hexEscape4 _ col h1 h2 h3 h4 x1 x2 x3 x4 hV
  | .hexEscape8 rest col h1 h2 h3 h4 h5 h6 h7 h8 x1 x2 x3 x4 x5 x6 x7 x8 hV =>
    show SNbDoubleChar (cut t ⟨['\\', 'U', h1, h2, h3, h4, h5, h6, h7, h8] ++ rest, col⟩) _
    rw [cut_append (col' := col + 10) ht]
    exact .hexEscape8 _ col h1 h2 h3 h4 h5 h6 h7 h8 x1 x2 x3 x4 x5 x6 x7 x8 hV

lemma ssDoubleEscaped_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SSDoubleEscaped n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SSDoubleEscaped n (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ s₂ s₃ s₄ _ h0 h1 h2 h3 h4 =>
    have u0 := gstar_suffix (fun _ _ h => sswhite_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := glit_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := sbBreak_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gstar_suffix (fun _ _ h => sLEmpty_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := sFlowLinePrefix_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .mk _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _
      ((gstar_cut sswhite_cut (fun _ _ h => sswhite_suffix h)) h0 (by omega) hl)
      (glit_cut h1 (by omega) a0)
      (sbBreak_cut h2 (by omega) a1)
      ((gstar_cut sLEmpty_cut (fun _ _ h => sLEmpty_suffix h)) h3 (by omega) a2)
      (sFlowLinePrefix_cut h4 (by omega) a3)

lemma ssDoubleBreak_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SSDoubleBreak n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SSDoubleBreak n (cut t s) (cut t m) := by
  match h with
  | .escaped _ _ _ h0 =>
    have u0 := ssDoubleEscaped_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .escaped _ _ _ (ssDoubleEscaped_cut h0 (by omega) hl)
  | .flowFold _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := sbBreak_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gstar_suffix (fun _ _ h => sLEmpty_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := sFlowLinePrefix_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .flowFold _ _ (cut t s₁) (cut t s₂) _
      (sbBreak_cut h0 (by omega) hl)
      ((gstar_cut sLEmpty_cut (fun _ _ h => sLEmpty_suffix h)) h1 (by omega) a0)
      (sFlowLinePrefix_cut h2 (by omega) a1)

lemma snbDoubleMultiLine_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SNbDoubleMultiLine n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SNbDoubleMultiLine n (cut t s) (cut t m) := by
  match h with
  | .single _ _ _ h0 =>
    have u0 := gstar_suffix (fun _ _ h => snbDoubleChar_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .single _ _ _
      ((gstar_cut snbDoubleChar_cut (fun _ _ h => snbDoubleChar_suffix h)) h0 (by omega) hl)
  | .multi _ _ s₁ s₂ s₃ _ h0 h1 h2 =>
    have u0 := gstar_suffix (fun _ _ h => snbDoubleChar_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := ssDoubleBreak_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := snbDoubleMultiLine_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .multi _ _ (cut t s₁) (cut t s₂) (cut t s₃) _
      ((gstar_cut snbDoubleChar_cut (fun _ _ h => snbDoubleChar_suffix h)) h0 (by omega) hl)
      (ssDoubleBreak_cut h1 (by omega) a0)
      (snbDoubleMultiLine_cut h2 (by omega) a1)

lemma snbDoubleText_cut {n : Nat} {c : YamlContext} : Tr (SNbDoubleText n c) := by
  intro t s m h ht hl
  cases c <;> first
    | exact snbDoubleMultiLine_cut h ht hl
    | exact gstar_cut snbDoubleChar_cut (fun _ _ h => snbDoubleChar_suffix h) h ht hl

lemma scDoubleQuoted_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SCDoubleQuoted n c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SCDoubleQuoted n c (cut t s) (cut t m) := by
  match h with
  | .mk _ _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := snbDoubleText_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .mk _ _ _ (cut t s₁) (cut t s₂) _
      (glit_cut h0 (by omega) hl)
      (snbDoubleText_cut h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)

lemma snbSingleChar_cut : Tr SNbSingleChar := by
  intro t s m h ht _
  match h with
  | .plain c rest col h1 h2 => rw [cut_cons (col' := col + 1) ht]; exact .plain c _ col h1 h2
  | .escapedQuote rest col =>
    show SNbSingleChar (cut t ⟨['\'', '\''] ++ rest, col⟩) _
    rw [cut_append (col' := col + 2) ht]; exact .escapedQuote _ col

lemma snbSingleMultiLine_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SNbSingleMultiLine n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SNbSingleMultiLine n (cut t s) (cut t m) := by
  match h with
  | .single _ _ _ h0 =>
    have u0 := gstar_suffix (fun _ _ h => snbSingleChar_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .single _ _ _
      ((gstar_cut snbSingleChar_cut (fun _ _ h => snbSingleChar_suffix h)) h0 (by omega) hl)
  | .multi _ _ s₁ s₂ s₃ s₄ _ h0 h1 h2 h3 h4 =>
    have u0 := gstar_suffix (fun _ _ h => snbSingleChar_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sbBreak_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := gstar_suffix (fun _ _ h => sLEmpty_suffix h) h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := sFlowLinePrefix_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := snbSingleMultiLine_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .multi _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _
      ((gstar_cut snbSingleChar_cut (fun _ _ h => snbSingleChar_suffix h)) h0 (by omega) hl)
      (sbBreak_cut h1 (by omega) a0)
      ((gstar_cut sLEmpty_cut (fun _ _ h => sLEmpty_suffix h)) h2 (by omega) a1)
      (sFlowLinePrefix_cut h3 (by omega) a2)
      (snbSingleMultiLine_cut h4 (by omega) a3)

lemma snbSingleText_cut {n : Nat} {c : YamlContext} : Tr (SNbSingleText n c) := by
  intro t s m h ht hl
  cases c <;> first
    | exact snbSingleMultiLine_cut h ht hl
    | exact gstar_cut snbSingleChar_cut (fun _ _ h => snbSingleChar_suffix h) h ht hl

lemma scSingleQuoted_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SCSingleQuoted n c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SCSingleQuoted n c (cut t s) (cut t m) := by
  match h with
  | .mk _ _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := snbSingleText_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .mk _ _ _ (cut t s₁) (cut t s₂) _
      (glit_cut h0 (by omega) hl)
      (snbSingleText_cut h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)

/-- A plain scalar's `-x`, `:x`, `?x` read two characters: the cut is not between them. -/
lemma snsPlainFirst_cut {c : YamlContext} : Tr (SNsPlainFirst c) := by
  intro t s m h ht hl
  match h with
  | .nonIndicator _ ch rest col h1 h2 =>
    rw [cut_cons (col' := col + 1) ht]; exact .nonIndicator _ ch _ col h1 h2
  | .dashSafe _ next rest col hs =>
    have hr := lineAt_cons hl ht (by decide)
    rw [cut_cons (c := '-') (col' := col + 1) ht, cut_cons (c := next) (col := col + 1) (col' := 0) hr]
    exact .dashSafe _ next _ col hs
  | .colonSafe _ next rest col hs =>
    have hr := lineAt_cons hl ht (by decide)
    rw [cut_cons (c := ':') (col' := col + 1) ht, cut_cons (c := next) (col := col + 1) (col' := 0) hr]
    exact .colonSafe _ next _ col hs
  | .questionSafe _ next rest col hs =>
    have hr := lineAt_cons hl ht (by decide)
    rw [cut_cons (c := '?') (col' := col + 1) ht, cut_cons (c := next) (col := col + 1) (col' := 0) hr]
    exact .questionSafe _ next _ col hs

lemma snsPlainChar_cut {c : YamlContext} : Tr (SNsPlainChar c) := by
  intro t s m h ht hl
  match h with
  | .safe _ ch rest col h1 h2 h3 =>
    rw [cut_cons (col' := col + 1) ht]; exact .safe _ ch _ col h1 h2 h3
  | .colonSafe _ prev next rest col hs =>
    have hr := lineAt_cons hl ht (by decide)
    rw [cut_cons (c := ':') (col' := col + 1) ht, cut_cons (c := next) (col := col + 1) (col' := 0) hr]
    exact .colonSafe _ prev next _ col hs

lemma snbNsPlainInLineEntry_cut {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SNbNsPlainInLineEntry c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SNbNsPlainInLineEntry c (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ _ h0 h1 =>
    have u0 := gstar_suffix (fun _ _ h => sswhite_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := snsPlainChar_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ (cut t s₁) _
      ((gstar_cut sswhite_cut (fun _ _ h => sswhite_suffix h)) h0 (by omega) hl)
      (snsPlainChar_cut h1 (by omega) a0)
  | .hash _ _ _ h0 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .hash _ _ _ (glit_cut h0 (by omega) hl)

lemma snsPlainOneLine_cut {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SNsPlainOneLine c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SNsPlainOneLine c (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ _ h0 h1 =>
    have u0 := snsPlainFirst_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ (cut t s₁) _
      (snsPlainFirst_cut h0 (by omega) hl)
      ((gstar_cut snbNsPlainInLineEntry_cut (fun _ _ h => snbNsPlainInLineEntry_suffix h)) h1 (by omega) a0)

lemma ssNsPlainNextLine_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SSNsPlainNextLine n c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SSNsPlainNextLine n c (cut t s) (cut t m) := by
  match h with
  | .mk _ _ _ s_ws s₁ s₂ s₃ s₄ _ h0 h1 h2 h3 h4 h5 =>
    have u0 := gstar_suffix (fun _ _ h => sswhite_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sbBreak_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := gstar_suffix (fun _ _ h => sLEmpty_suffix h) h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := sFlowLinePrefix_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := snsPlainChar_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    have u5 := gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) h5
    have l5 := u5.length_le
    have a5 := a4.suffix u5
    exact .mk _ _ _ (cut t s_ws) (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _
      ((gstar_cut sswhite_cut (fun _ _ h => sswhite_suffix h)) h0 (by omega) hl)
      (sbBreak_cut h1 (by omega) a0)
      ((gstar_cut sLEmpty_cut (fun _ _ h => sLEmpty_suffix h)) h2 (by omega) a1)
      (sFlowLinePrefix_cut h3 (by omega) a2)
      (snsPlainChar_cut h4 (by omega) a3)
      ((gstar_cut snbNsPlainInLineEntry_cut (fun _ _ h => snbNsPlainInLineEntry_suffix h)) h5 (by omega) a4)

lemma snsPlainMultiLine_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos}
    (h : SNsPlainMultiLine n c s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SNsPlainMultiLine n c (cut t s) (cut t m) := by
  match h with
  | .mk _ _ _ s₁ _ h0 h1 =>
    have u0 := snsPlainOneLine_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ _ (cut t s₁) _
      (snsPlainOneLine_cut h0 (by omega) hl)
      ((gstar_cut ssNsPlainNextLine_cut (fun _ _ h => ssNsPlainNextLine_suffix h)) h1 (by omega) a0)

lemma snsPlain_cut {n : Nat} {c : YamlContext} : Tr (SNsPlain n c) := by
  intro t s m h ht hl
  cases c <;> first | exact snsPlainMultiLine_cut h ht hl | exact snsPlainOneLine_cut h ht hl

lemma scIndentationIndicator_cut {t : Nat} {s m : SurfPos}
    (h : SCIndentationIndicator s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SCIndentationIndicator (cut t s) (cut t m) := by
  match h with
  | .empty _ =>
    exact .empty _ 
  | .digit _ _ h0 =>
    have u0 := gchar_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .digit _ _ (gchar_cut h0 (by omega) hl)

lemma scChompingIndicator_cut {t : Nat} {s m : SurfPos}
    (h : SCChompingIndicator s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SCChompingIndicator (cut t s) (cut t m) := by
  match h with
  | .empty _ =>
    exact .empty _ 
  | .strip _ _ h0 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .strip _ _ (glit_cut h0 (by omega) hl)
  | .keep _ _ h0 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .keep _ _ (glit_cut h0 (by omega) hl)

lemma scbBlockHeader_cut {t : Nat} {s m : SurfPos}
    (h : SCBBlockHeader s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SCBBlockHeader (cut t s) (cut t m) := by
  match h with
  | .mk _ s₁ _ h0 h1 =>
    have u0 := (galt_suf (fun _ _ h => gseq_suffix (fun _ _ h => scIndentationIndicator_suffix h) (fun _ _ h => scChompingIndicator_suffix h) h) (fun _ _ h => gseq_suffix (fun _ _ h => scChompingIndicator_suffix h) (fun _ _ h => scIndentationIndicator_suffix h) h)) _ _ h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := ssbComment_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ (cut t s₁) _
      ((galt_cut (gseq_cut scIndentationIndicator_cut scChompingIndicator_cut (fun _ _ h => scIndentationIndicator_suffix h) (fun _ _ h => scChompingIndicator_suffix h)) (gseq_cut scChompingIndicator_cut scIndentationIndicator_cut (fun _ _ h => scChompingIndicator_suffix h) (fun _ _ h => scIndentationIndicator_suffix h))) h0 (by omega) hl)
      (ssbComment_cut h1 (by omega) a0)

lemma slNbLiteralText_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SLNbLiteralText n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SLNbLiteralText n (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ _ h0 h1 h2 =>
    have u0 := gstar_suffix (fun _ _ h => sLEmpty_suffix h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gseq_suffix (fun _ _ h => sIndent_suffix h) (fun _ _ h => gplus_suffix (fun _ _ h => gchar_suffix h) h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ (cut t s₁) _
      ((gstar_cut sLEmpty_cut (fun _ _ h => sLEmpty_suffix h)) h0 (by omega) hl)
      ((gseq_cut sIndent_cut (gplus_cut gchar_cut (fun _ _ h => gchar_suffix h)) (fun _ _ h => sIndent_suffix h) (fun _ _ h => gplus_suffix (fun _ _ h => gchar_suffix h) h)) h1 (by omega) a0)
      (gnot_gchar_cut h2 (by omega))

lemma sbNbLiteralNext_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SBNbLiteralNext n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SBNbLiteralNext n (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ _ h0 h1 =>
    have u0 := sbBreak_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := slNbLiteralText_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ (cut t s₁) _ (sbBreak_cut h0 (by omega) hl) (slNbLiteralText_cut h1 (by omega) a0)

lemma slTrailComments_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SLTrailComments n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SLTrailComments n (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ s₂ s₃ _ h0 h1 h2 h3 =>
    have u0 := sIndentLt_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := scNbCommentText_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := sbComment_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gstar_suffix (fun _ _ h => slComment_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .mk _ _ (cut t s₁) (cut t s₂) (cut t s₃) _
      (sIndentLt_cut h0 (by omega) hl)
      (scNbCommentText_cut h1 (by omega) a0)
      (sbComment_cut h2 (by omega) a1)
      ((gstar_cut slComment_cut (fun _ _ h => slComment_suffix h)) h3 (by omega) a2)

lemma slLiteralContent_cut {n : Nat} {t : Nat} {s m : SurfPos}
    (h : SLLiteralContent n s m) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    SLLiteralContent n (cut t s) (cut t m) := by
  match h with
  | .mk _ _ s₁ s₂ s₃ s₄ _ h0 h1 h2 h3 h4 =>
    have u0 := gopt_suffix (fun _ _ h => gseq_suffix (fun _ _ h => slNbLiteralText_suffix h) (fun _ _ h => gstar_suffix (fun _ _ h => sbNbLiteralNext_suffix h) h) h) h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sbBreak_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := gstar_suffix (fun _ _ h => sLEmpty_suffix h) h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => slTrailComments_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := gopt_suffix indentLeEnd_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .mk _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _
      ((gopt_cut (gseq_cut slNbLiteralText_cut (gstar_cut sbNbLiteralNext_cut (fun _ _ h => sbNbLiteralNext_suffix h)) (fun _ _ h => slNbLiteralText_suffix h) (fun _ _ h => gstar_suffix (fun _ _ h => sbNbLiteralNext_suffix h) h))) h0 (by omega) hl)
      ((gopt_cut sbBreak_cut) h1 (by omega) a0)
      ((gstar_cut sLEmpty_cut (fun _ _ h => sLEmpty_suffix h)) h2 (by omega) a1)
      ((gopt_cut slTrailComments_cut) h3 (by omega) a2)
      ((gopt_cut indentLeEnd_cut) h4 (by omega) a3)

lemma sclLiteral_cut {n : Nat} : Tr (SCLLiteral n) := by
  intro t s m h ht hl
  match h with
  | .mk _ k rest col s₁ _ h0 h1 =>
    have u0 := scbBlockHeader_suffix h0
    have u1 := slLiteralContent_suffix h1
    have l0 : s₁.chars.length ≤ rest.length := u0.length_le
    have l1 := u1.length_le
    have a : LineAt t rest := hl.suffix (List.suffix_cons _ _)
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .mk _ k _ col _ _ (scbBlockHeader_cut h0 (by omega) a)
      (slLiteralContent_cut h1 ht (a.suffix u0))

lemma sclFolded_cut {n : Nat} : Tr (SCLFolded n) := by
  intro t s m h ht hl
  match h with
  | .mk _ k rest col s₁ _ h0 h1 =>
    have u0 := scbBlockHeader_suffix h0
    have u1 := slLiteralContent_suffix h1
    have l0 : s₁.chars.length ≤ rest.length := u0.length_le
    have l1 := u1.length_le
    have a : LineAt t rest := hl.suffix (List.suffix_cons _ _)
    rw [cut_cons (col' := col + 1) (by omega)]
    exact .mk _ k _ col _ _ (scbBlockHeader_cut h0 (by omega) a)
      (slLiteralContent_cut h1 ht (a.suffix u0))

/-! ## The trace grammar -/

lemma lift_cut {P : SurfPos → SurfPos → Prop} (hP : Tr P) : TrE (Lift P) := by
  rintro t s m ev ⟨h, rfl⟩ ht hl; exact ⟨hP h ht hl, rfl⟩

lemma lift_suf {P : SurfPos → SurfPos → Prop} (hP : ∀ a b, P a b → b.chars <:+ a.chars) :
    ∀ a b ev, Lift P a b ev → b.chars <:+ a.chars := fun _ _ _ h => hP _ _ h.1

lemma topt_cut {P : TRel} (hP : TrE P) : TrE (TOpt P) := by
  intro t s m ev h ht hl
  match h with
  | .none _ => exact .none _
  | .some _ _ _ hp => exact .some _ _ _ (hP _ _ _ _ hp ht hl)

lemma topt_suf {P : TRel} (hP : ∀ a b ev, P a b ev → b.chars <:+ a.chars) :
    ∀ a b ev, TOpt P a b ev → b.chars <:+ a.chars := by
  intro a b ev h
  match h with
  | .none _ => exact List.suffix_refl _
  | .some _ _ _ hp => exact hP _ _ _ hp

lemma tseq_cut {P Q : TRel} (hP : TrE P) (hQ : TrE Q)
    (hSP : ∀ a b ev, P a b ev → b.chars <:+ a.chars)
    (hS : ∀ a b ev, Q a b ev → b.chars <:+ a.chars) : TrE (TSeq P Q) := by
  intro t s m ev h ht hl
  match h with
  | .mk _ s₂ _ _ _ hp hq =>
    exact .mk _ _ _ _ _ (hP _ _ _ _ hp (Nat.le_trans ht (hS _ _ _ hq).length_le) hl)
      (hQ _ _ _ _ hq ht (hl.suffix (hSP _ _ _ hp)))

lemma tseq_suf {P Q : TRel} (hP : ∀ a b ev, P a b ev → b.chars <:+ a.chars)
    (hQ : ∀ a b ev, Q a b ev → b.chars <:+ a.chars) :
    ∀ a b ev, TSeq P Q a b ev → b.chars <:+ a.chars := by
  intro a b ev h
  match h with
  | .mk _ _ _ _ _ hp hq => exact (hQ _ _ _ hq).trans (hP _ _ _ hp)

lemma tTag_suffix {a b : SurfPos} {ev : List Event} (h : TCNsTagProperty a b ev) :
    b.chars <:+ a.chars := scNsTagProperty_suffix h.1

lemma tAnchor_suffix {a b : SurfPos} {ev : List Event} (h : TCNsAnchorProperty a b ev) :
    b.chars <:+ a.chars := scNsAnchorProperty_suffix h.1

lemma tAlias_suffix {a b : SurfPos} {ev : List Event} (h : TCNsAliasNode a b ev) :
    b.chars <:+ a.chars := scNsAliasNode_suffix h.1

lemma tTag_cut : TrT TCNsTagProperty := by
  rintro t s m ev ⟨h, rfl⟩ ht hl
  exact ⟨scNsTagProperty_cut h ht hl,
    by rw [span_cut ht (scNsTagProperty_suffix h).length_le]⟩

lemma tAnchor_cut : TrT TCNsAnchorProperty := by
  rintro t s m ev ⟨h, rfl⟩ ht hl
  exact ⟨scNsAnchorProperty_cut h ht hl,
    by rw [span_cut ht (scNsAnchorProperty_suffix h).length_le]⟩

lemma tAlias_cut : TrT TCNsAliasNode := by
  rintro t s m ev ⟨h, rfl⟩ ht hl
  exact ⟨scNsAliasNode_cut h ht hl,
    by rw [span_cut ht (scNsAliasNode_suffix h).length_le]⟩

lemma tprops_cut {n : Nat} {c : YamlContext} : TrT (TCNsProperties n c) := by
  intro t s m ev h ht hl
  match h with
  | .tagFirst _ s₁ _ _ _ h0 h1 =>
    have u1 := topt_suf (tseq_suf (lift_suf (fun _ _ h => sSeparate_suffix h))
      (fun _ _ _ h => tAnchor_suffix h)) _ _ _ h1
    exact .tagFirst _ _ _ _ _ (tTag_cut h0 (Nat.le_trans ht u1.length_le) hl)
      (topt_cut (tseq_cut (lift_cut sSeparate_cut) (fun _ _ _ _ h a b => tAnchor_cut h a b)
        (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tAnchor_suffix h))
        _ _ _ _ h1 ht (hl.suffix (tTag_suffix h0)))
  | .anchorFirst _ s₁ _ _ _ h0 h1 =>
    have u1 := topt_suf (tseq_suf (lift_suf (fun _ _ h => sSeparate_suffix h))
      (fun _ _ _ h => tTag_suffix h)) _ _ _ h1
    exact .anchorFirst _ _ _ _ _ (tAnchor_cut h0 (Nat.le_trans ht u1.length_le) hl)
      (topt_cut (tseq_cut (lift_cut sSeparate_cut) (fun _ _ _ _ h a b => tTag_cut h a b)
        (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tTag_suffix h))
        _ _ _ _ h1 ht (hl.suffix (tAnchor_suffix h0)))

/-! ## Lookaheads of the trace grammar -/

lemma cut_head (t : Nat) (p : SurfPos) :
    (cut t p).chars.head? = none ∨ (cut t p).chars.head? = p.chars.head? := by
  rcases cut_cases t p with e | ⟨c, r, e₁, -, e₂⟩
  · left; rw [e]; rfl
  · right; rw [e₂, e₁]; rfl

lemma blockQuestionAt_cut : TrAt BlockQuestionAt := by
  intro t s h _
  unfold BlockQuestionAt NoTabAt at *
  rcases cut_head t s with e | e <;> rw [e]
  · exact ⟨by simp, rfl⟩
  · exact h

lemma blockExplicitValueAt_cut : TrAt BlockExplicitValueAt := blockQuestionAt_cut

lemma laterColonOk_cut : TrAt LaterColonOk := by
  intro t s h _ hc
  apply h
  have hp : (cut t s).chars <+: s.chars := List.take_prefix _ _
  obtain ⟨r, hr⟩ := hp
  rw [← hr]
  rw [List.take_append_of_le_length (by
    have := congrArg List.length hc
    simp only [List.length_take, List.length_cons, List.length_nil] at this
    omega)]
  exact hc

/-- An indentation of the cut text is the cut of an indentation. -/
lemma sIndent_uncut {n t : Nat} {s q : SurfPos} (h : SIndent n (cut t s) q)
    (ht : t ≤ s.chars.length) :
    ∃ s₁, SIndent n s s₁ ∧ q = cut t s₁ ∧ t ≤ s₁.chars.length := by
  induction n generalizing s q with
  | zero => cases h; exact ⟨s, .zero _, rfl, ht⟩
  | succ n ih =>
    obtain ⟨cs, col⟩ := s
    rcases cut_cases t ⟨cs, col⟩ with e | ⟨c, r, e₁, hr, e₂⟩
    · generalize hq : cut t ⟨cs, col⟩ = x at h e
      cases h; cases e
    · simp only at e₁; subst e₁
      rw [cut_cons (col' := col + 1) hr] at h
      generalize hx : (cut t ⟨r, col + 1⟩).chars = x at h
      cases h with
      | succ _ _ _ _ hi =>
        have hi' : SIndent n (cut t ⟨r, col + 1⟩) q := by
          have : cut t ⟨r, col + 1⟩ = ⟨x, col + 1⟩ := by rw [← hx]; rfl
          rw [this]; exact hi
        obtain ⟨s₁, h₁, e, h₂⟩ := ih hi' hr
        exact ⟨s₁, .succ n r col s₁ h₁, e, h₂⟩

lemma laterColonAt_cut {n : Nat} : TrAt (LaterColonAt n) := by
  intro t s h ht q hq
  obtain ⟨s₁, h₁, rfl, h₂⟩ := sIndent_uncut hq ht
  exact laterColonOk_cut (h s₁ h₁) h₂

lemma keyOneLine_cut {t : Nat} {s s' : SurfPos} (h : KeyOneLine s s')
    (hs : s'.chars <:+ s.chars) (ht : t ≤ s'.chars.length) :
    KeyOneLine (cut t s) (cut t s') := by
  have hle := hs.length_le
  unfold KeyOneLine at h ⊢
  simp only [cut, List.length_take, List.take_take]
  rw [show min (min (s.chars.length - t) s.chars.length
        - min (s'.chars.length - t) s'.chars.length) (s.chars.length - t)
      = s.chars.length - s'.chars.length by omega]
  exact h

lemma topTabOk_cut {n t : Nat} {s s' : SurfPos} (h : TopTabOk n s s')
    (ht : t ≤ s'.chars.length) (hs : s'.chars.length ≤ s.chars.length) :
    TopTabOk n (cut t s) (cut t s') := by
  intro hn hled
  have hled' : lineTabLed s s' = true := by
    simpa only [lineTabLed, span_cut ht hs, cut_col] using hled
  have := h hn hled'
  rcases cut_cases t s' with e | ⟨c, r, e₁, -, e₂⟩
  · rw [e]; rfl
  · rw [e₂]; rw [e₁] at this; exact this

lemma blockScalarStopAt_cut : TrAt BlockScalarStopAt := by
  intro t s h _
  unfold BlockScalarStopAt at *
  have hp : (cut t s).chars <+: s.chars := List.take_prefix _ _
  obtain ⟨r, hr⟩ := hp
  rw [← hr] at h
  generalize (cut t s).chars = l at h
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, List.dropWhile_cons] at h ⊢
    by_cases hc : (c == ' ') = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact ih h
    · simp only [hc] at h ⊢; exact h

lemma cut_app (Y B : List Char) (c : Nat) : cut B.length ⟨Y ++ B, c⟩ = ⟨Y, c⟩ := by
  simp [cut]

/-- The scanner's block scalar stop, without the text behind it. -/
lemma blockScalarStop_cut {n t : Nat} {s p : SurfPos} (h : blockScalarStop n s = some p)
    (hh : Hd BarP s) (ht : t ≤ p.chars.length) (hl : LineAt t s.chars) :
    blockScalarStop n (cut t s) = some (cut t p) := by
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · rw [cut_zero, cut_zero]; exact h
  obtain ⟨ch, rest, col, rfl, hch⟩ := hh
  obtain ⟨hps, hst⟩ := blockScalarStop_suffix h
  have hlen := hps.length_le
  have e : rest = rest.take (rest.length - t) ++ rest.drop (rest.length - t) :=
    (List.take_append_drop _ _).symm
  have hB : (rest.drop (rest.length - t)).length = t := by rw [List.length_drop]; omega
  generalize rest.take (rest.length - t) = R at e
  generalize rest.drop (rest.length - t) = B at e hB
  subst e; subst hB
  obtain ⟨b, hb, hbr⟩ := hl h0 (by simp only [List.length_cons, List.length_append]; omega)
  have hi : (ch :: (R ++ B)).length - B.length - 1 = R.length := by
    simp only [List.length_cons, List.length_append]; omega
  rw [hi] at hb
  have hbrk : isLineBreakBool b = true := by rcases hbr with rfl | rfl <;> decide
  have hR : R ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    rcases hch with rfl | rfl <;> rcases hbr with h | h <;> cases h
  have hE : EndsLine R := by
    intro x hx
    rw [List.getLast?_eq_getElem?] at hx
    have hpos : 0 < R.length := List.length_pos_iff.mpr hR
    rw [show R.length = (R.length - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega), hx] at hb
    cases hb; exact hbrk
  obtain ⟨P, hP, hfin⟩ := blockScalarStop_cut_list hE hR h ht
  obtain ⟨pc, pcol⟩ := p
  simp only at hP; subst hP
  have c1 : cut B.length ⟨ch :: (R ++ B), col⟩ = ⟨ch :: R, col⟩ := cut_app (ch :: R) B col
  have c2 : cut B.length ⟨P ++ B, pcol⟩ = ⟨P, pcol⟩ := cut_app P B pcol
  rw [c1, c2]
  exact hfin (c2 ▸ blockScalarStopAt_cut hst ht)

/-- The one lemma of this file that reads the block scalar's end premise. -/
lemma blockScalarEnd_cut {P : SurfPos → SurfPos → Prop} (hP : Tr P) {n t : Nat} {s s' : SurfPos}
    (h : BlockScalarEnd P n s s') (ht : t ≤ s'.chars.length) (hl : LineAt t s.chars)
    (hS : ∀ a b, P a b → b.chars <:+ a.chars) (hH : ∀ a b, P a b → Hd BarP a) :
    BlockScalarEnd P n (cut t s) (cut t s') := by
  obtain ⟨p, hstop, hp, hc⟩ := h
  have u := sslComments_suffix hc
  exact ⟨cut t p, blockScalarStop_cut hstop (hH _ _ hp) (Nat.le_trans ht u.length_le) hl,
    hP hp (Nat.le_trans ht u.length_le) hl,
    sslComments_cut hc ht (hl.suffix (hS _ _ hp))⟩

/-! ## The block and flow rules -/

mutual

lemma tBlockNode_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockNode n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TBlockNode n c (cut t s) (cut t m) ev := by
  match h with
  | .blockLiteral _ _ _ s₁ s₂ _ _ h0 h1 h2 h3 h4 =>
    have u0 := sSeparate_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := (topt_suf (tseq_suf (fun _ _ _ h => tprops_suffix h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := sclLiteral_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    exact .blockLiteral _ _ _ (cut t s₁) (cut t s₂) _ _
      (sSeparate_cut h0 (by omega) hl)
      ((topt_cut (tseq_cut (fun _ _ _ _ h a b => tprops_cut h a b) (lift_cut sSeparate_cut) (fun _ _ _ h => tprops_suffix h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ _ h1 (by omega) a0)
      (topTabOk_cut h2 (by omega) (by omega))
      (sclLiteral_cut h3 (by omega) a1)
      (blockScalarEnd_cut sclLiteral_cut h4 (by omega) a1 (fun _ _ h => sclLiteral_suffix h) (fun _ _ h => scl_head (Or.inl h)))
  | .blockFolded _ _ _ s₁ s₂ _ _ h0 h1 h2 h3 h4 =>
    have u0 := sSeparate_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := (topt_suf (tseq_suf (fun _ _ _ h => tprops_suffix h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := sclFolded_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    exact .blockFolded _ _ _ (cut t s₁) (cut t s₂) _ _
      (sSeparate_cut h0 (by omega) hl)
      ((topt_cut (tseq_cut (fun _ _ _ _ h a b => tprops_cut h a b) (lift_cut sSeparate_cut) (fun _ _ _ h => tprops_suffix h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ _ h1 (by omega) a0)
      (topTabOk_cut h2 (by omega) (by omega))
      (sclFolded_cut h3 (by omega) a1)
      (blockScalarEnd_cut sclFolded_cut h4 (by omega) a1 (fun _ _ h => sclFolded_suffix h) (fun _ _ h => scl_head (Or.inr h)))
  | .blockSeq _ _ _ _ s₁ s₂ _ _ _ h0 h1 h2 =>
    have u0 := (topt_suf (tseq_suf (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tprops_suffix h))) _ _ _ h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sslComments_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tBlockSeqEntries_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .blockSeq _ _ _ _ (cut t s₁) (cut t s₂) _ _ _
      ((topt_cut (tseq_cut (lift_cut sSeparate_cut) (fun _ _ _ _ h a b => tprops_cut h a b) (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tprops_suffix h))) _ _ _ _ h0 (by omega) hl)
      (sslComments_cut h1 (by omega) a0)
      (tBlockSeqEntries_cut h2 (by omega) a1)
  | .blockMap _ _ _ _ s₁ s₂ _ _ _ h0 h1 h2 =>
    have u0 := (topt_suf (tseq_suf (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tprops_suffix h))) _ _ _ h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sslComments_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tBlockMapEntries_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .blockMap _ _ _ _ (cut t s₁) (cut t s₂) _ _ _
      ((topt_cut (tseq_cut (lift_cut sSeparate_cut) (fun _ _ _ _ h a b => tprops_cut h a b) (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tprops_suffix h))) _ _ _ _ h0 (by omega) hl)
      (sslComments_cut h1 (by omega) a0)
      (tBlockMapEntries_cut h2 (by omega) a1)
  | .flowInBlock _ _ _ s₁ s₂ _ _ h0 h1 h2 h3 =>
    have u0 := sSeparate_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a0.suffix u2
    have u3 := sslComments_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .flowInBlock _ _ _ (cut t s₁) (cut t s₂) _ _
      (sSeparate_cut h0 (by omega) hl)
      (topTabOk_cut h1 (by omega) (by omega))
      (tFlowNode_cut h2 (by omega) a0)
      (sslComments_cut h3 (by omega) a2)
  | .emptyNode _ _ _ _ h0 =>
    have u0 := sslComments_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .emptyNode _ _ _ _ (sslComments_cut h0 (by omega) hl)

lemma tBlockIndented_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockIndented n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TBlockIndented n c (cut t s) (cut t m) ev := by
  match h with
  | .compactSeq _ _ _ _ s₁ _ _ h0 h1 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := tCompactSeq_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .compactSeq _ _ _ _ (cut t s₁) _ _
      (sIndent_cut h0 (by omega) hl)
      (tCompactSeq_cut h1 (by omega) a0)
  | .compactMap _ _ _ _ s₁ _ _ h0 h1 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := tCompactMap_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .compactMap _ _ _ _ (cut t s₁) _ _
      (sIndent_cut h0 (by omega) hl)
      (tCompactMap_cut h1 (by omega) a0)
  | .node _ _ _ _ _ h0 =>
    have u0 := tBlockNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .node _ _ _ _ _ (tBlockNode_cut h0 (by omega) hl)
  | .empty _ _ _ _ h0 =>
    have u0 := sslComments_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .empty _ _ _ _ (sslComments_cut h0 (by omega) hl)

lemma tBlockSeqEntries_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockSeqEntries n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TBlockSeqEntries n (cut t s) (cut t m) ev := by
  match h with
  | .single _ _ s₁ s₂ s₃ _ _ h0 h1 h2 h3 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := glit_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := tBlockIndented_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    exact .single _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _
      (sIndent_cut h0 (by omega) hl)
      (glit_cut h1 (by omega) a0)
      (gnot_gchar_cut h2 (by omega))
      (tBlockIndented_cut h3 (by omega) a1)
  | .cons _ _ s₁ s₂ s₃ _ _ _ h0 h1 h2 h3 h4 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := glit_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := tBlockIndented_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    have u4 := tBlockSeqEntries_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .cons _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _ _
      (sIndent_cut h0 (by omega) hl)
      (glit_cut h1 (by omega) a0)
      (gnot_gchar_cut h2 (by omega))
      (tBlockIndented_cut h3 (by omega) a1)
      (tBlockSeqEntries_cut h4 (by omega) a3)

lemma tBlockMapEntry_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockMapEntry n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TBlockMapEntry n (cut t s) (cut t m) ev := by
  match h with
  | .explicit _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u2 := tBlockIndented_suffix h2
    have l2 := u2.length_le
    have a2 := a0.suffix u2
    have u3 := sIndent_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    have u6 := tBlockIndented_suffix h6
    have l6 := u6.length_le
    have a6 := a4.suffix u6
    exact .explicit _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (glit_cut h0 (by omega) hl)
      (blockQuestionAt_cut h1 (by omega))
      (tBlockIndented_cut h2 (by omega) a0)
      (sIndent_cut h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
      (blockExplicitValueAt_cut h5 (by omega))
      (tBlockIndented_cut h6 (by omega) a4)
  | .explicitEmpty _ _ s₁ _ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u2 := tBlockIndented_suffix h2
    have l2 := u2.length_le
    have a2 := a0.suffix u2
    exact .explicitEmpty _ _ (cut t s₁) _ _
      (glit_cut h0 (by omega) hl)
      (blockQuestionAt_cut h1 (by omega))
      (tBlockIndented_cut h2 (by omega) a0)
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ h0 h1 h2 =>
    have u0 := tImplicitKey_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := glit_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tBlockNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .implicitKeyNode _ _ (cut t s₁) (cut t s₂) _ _ _
      (tImplicitKey_cut h0 (by omega) hl)
      (glit_cut h1 (by omega) a0)
      (tBlockNode_cut h2 (by omega) a1)
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ h0 h1 h2 =>
    have u0 := tImplicitKey_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := glit_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := sslComments_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .implicitKeyEmpty _ _ (cut t s₁) (cut t s₂) _ _
      (tImplicitKey_cut h0 (by omega) hl)
      (glit_cut h1 (by omega) a0)
      (sslComments_cut h2 (by omega) a1)
  | .emptyKeyNode _ _ s₁ _ _ h0 h1 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := tBlockNode_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .emptyKeyNode _ _ (cut t s₁) _ _
      (glit_cut h0 (by omega) hl)
      (tBlockNode_cut h1 (by omega) a0)
  | .emptyKeyEmpty _ _ s₁ _ h0 h1 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sslComments_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .emptyKeyEmpty _ _ (cut t s₁) _
      (glit_cut h0 (by omega) hl)
      (sslComments_cut h1 (by omega) a0)

lemma tBlockMapEntries_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockMapEntries n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TBlockMapEntries n (cut t s) (cut t m) ev := by
  match h with
  | .single _ _ s₁ _ _ h0 h1 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := tBlockMapEntry_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .single _ _ (cut t s₁) _ _
      (sIndent_cut h0 (by omega) hl)
      (tBlockMapEntry_cut h1 (by omega) a0)
  | .cons _ _ s₁ s₂ _ _ _ h0 h1 h2 h3 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := tBlockMapEntry_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := tBlockMapEntries_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    exact .cons _ _ (cut t s₁) (cut t s₂) _ _ _
      (sIndent_cut h0 (by omega) hl)
      (tBlockMapEntry_cut h1 (by omega) a0)
      (laterColonAt_cut h2 (by omega))
      (tBlockMapEntries_cut h3 (by omega) a1)

lemma tCompactSeq_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactSeq n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TCompactSeq n (cut t s) (cut t m) ev := by
  match h with
  | .mk _ _ s₁ s₂ _ _ _ h0 h1 h2 h3 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u2 := tBlockIndented_suffix h2
    have l2 := u2.length_le
    have a2 := a0.suffix u2
    have u3 := tCompactSeqTail_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .mk _ _ (cut t s₁) (cut t s₂) _ _ _
      (glit_cut h0 (by omega) hl)
      (gnot_gchar_cut h1 (by omega))
      (tBlockIndented_cut h2 (by omega) a0)
      (tCompactSeqTail_cut h3 (by omega) a2)

lemma tCompactSeqTail_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactSeqTail n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TCompactSeqTail n (cut t s) (cut t m) ev := by
  match h with
  | .nil _ _ =>
    exact .nil _ _ 
  | .cons _ _ s₁ s₂ s₃ _ _ _ h0 h1 h2 h3 h4 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := glit_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := tBlockIndented_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    have u4 := tCompactSeqTail_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .cons _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _ _
      (sIndent_cut h0 (by omega) hl)
      (glit_cut h1 (by omega) a0)
      (gnot_gchar_cut h2 (by omega))
      (tBlockIndented_cut h3 (by omega) a1)
      (tCompactSeqTail_cut h4 (by omega) a3)

lemma tCompactMap_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactMap n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TCompactMap n (cut t s) (cut t m) ev := by
  match h with
  | .mk _ _ s₁ _ _ _ h0 h1 =>
    have u0 := tBlockMapEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := tCompactMapTail_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .mk _ _ (cut t s₁) _ _ _
      (tBlockMapEntry_cut h0 (by omega) hl)
      (tCompactMapTail_cut h1 (by omega) a0)

lemma tCompactMapTail_cut {n : Nat} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactMapTail n s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TCompactMapTail n (cut t s) (cut t m) ev := by
  match h with
  | .nil _ _ =>
    exact .nil _ _ 
  | .cons _ _ s₁ s₂ _ _ _ h0 h1 h2 h3 =>
    have u0 := sIndent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u2 := tBlockMapEntry_suffix h2
    have l2 := u2.length_le
    have a2 := a0.suffix u2
    have u3 := tCompactMapTail_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .cons _ _ (cut t s₁) (cut t s₂) _ _ _
      (sIndent_cut h0 (by omega) hl)
      (laterColonOk_cut h1 (by omega))
      (tBlockMapEntry_cut h2 (by omega) a0)
      (tCompactMapTail_cut h3 (by omega) a2)

lemma tImplicitKey_cut {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TImplicitKey s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TImplicitKey (cut t s) (cut t m) ev := by
  match h with
  | .jsonKey _ s₁ _ _ h0 h1 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparateInLine_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .jsonKey _ (cut t s₁) _ _
      (tFlowNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparateInLine_cut) h1 (by omega) a0)
  | .yamlKey _ s₁ _ h0 h1 =>
    have u0 := snsPlain_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparateInLine_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .yamlKey _ (cut t s₁) _
      (snsPlain_cut h0 (by omega) hl)
      ((gopt_cut sSeparateInLine_cut) h1 (by omega) a0)

lemma tFlowNode_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowNode n c (cut t s) (cut t m) ev := by
  match h with
  | .alias _ _ _ _ _ h0 =>
    have u0 := tAlias_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .alias _ _ _ _ _ (tAlias_cut h0 (by omega) hl)
  | .content _ _ _ _ _ h0 =>
    have u0 := tFlowContent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .content _ _ _ _ _ (tFlowContent_cut h0 (by omega) hl)
  | .propsContent _ _ _ s₁ s₂ _ _ _ h0 h1 h2 h3 =>
    have u0 := tprops_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u3 := tFlowContent_suffix h3
    have l3 := u3.length_le
    have a3 := a1.suffix u3
    exact .propsContent _ _ _ (cut t s₁) (cut t s₂) _ _ _
      (tprops_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (fun hc => topTabOk_cut (h2 hc) (by omega) (by omega))
      (tFlowContent_cut h3 (by omega) a1)
  | .propsEmpty _ _ _ _ _ h0 =>
    have u0 := tprops_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .propsEmpty _ _ _ _ _ (tprops_cut h0 (by omega) hl)

lemma tFlowContent_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowContent n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowContent n c (cut t s) (cut t m) ev := by
  match h with
  | .plain _ _ _ _ h0 =>
    have u0 := snsPlain_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .plain _ _ _ _ (snsPlain_cut h0 (by omega) hl)
  | .flowSeq _ _ _ _ _ h0 =>
    have u0 := tFlowSequence_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .flowSeq _ _ _ _ _ (tFlowSequence_cut h0 (by omega) hl)
  | .flowMap _ _ _ _ _ h0 =>
    have u0 := tFlowMapping_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .flowMap _ _ _ _ _ (tFlowMapping_cut h0 (by omega) hl)
  | .singleQ _ _ _ _ h0 =>
    have u0 := scSingleQuoted_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .singleQ _ _ _ _ (scSingleQuoted_cut h0 (by omega) hl)
  | .doubleQ _ _ _ _ h0 =>
    have u0 := scDoubleQuoted_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .doubleQ _ _ _ _ (scDoubleQuoted_cut h0 (by omega) hl)

lemma tCFlowJsonContent_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCFlowJsonContent n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TCFlowJsonContent n c (cut t s) (cut t m) ev := by
  match h with
  | .flowSeq _ _ _ _ _ h0 =>
    have u0 := tFlowSequence_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .flowSeq _ _ _ _ _ (tFlowSequence_cut h0 (by omega) hl)
  | .flowMap _ _ _ _ _ h0 =>
    have u0 := tFlowMapping_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .flowMap _ _ _ _ _ (tFlowMapping_cut h0 (by omega) hl)
  | .singleQ _ _ _ _ h0 =>
    have u0 := scSingleQuoted_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .singleQ _ _ _ _ (scSingleQuoted_cut h0 (by omega) hl)
  | .doubleQ _ _ _ _ h0 =>
    have u0 := scDoubleQuoted_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .doubleQ _ _ _ _ (scDoubleQuoted_cut h0 (by omega) hl)

lemma tCFlowJsonNode_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCFlowJsonNode n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TCFlowJsonNode n c (cut t s) (cut t m) ev := by
  match h with
  | .content _ _ _ _ _ h0 =>
    have u0 := tCFlowJsonContent_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .content _ _ _ _ _ (tCFlowJsonContent_cut h0 (by omega) hl)
  | .propsContent _ _ _ s₁ s₂ _ _ _ h0 h1 h2 =>
    have u0 := tprops_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tCFlowJsonContent_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .propsContent _ _ _ (cut t s₁) (cut t s₂) _ _ _
      (tprops_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tCFlowJsonContent_cut h2 (by omega) a1)

lemma tFlowSequence_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowSequence n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowSequence n c (cut t s) (cut t m) ev := by
  match h with
  | .empty _ _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .empty _ _ _ (cut t s₁) (cut t s₂) _
      (glit_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
  | .nonempty _ _ _ s₁ s₂ s₃ _ _ h0 h1 h2 h3 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowSeqEntries_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := glit_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .nonempty _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _
      (glit_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (tFlowSeqEntries_cut h2 (by omega) a1)
      (glit_cut h3 (by omega) a2)

lemma tFlowSeqEntries_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowSeqEntries n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowSeqEntries n c (cut t s) (cut t m) ev := by
  match h with
  | .single _ _ _ s₁ _ _ h0 h1 =>
    have u0 := tFlowSeqEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .single _ _ _ (cut t s₁) _ _
      (tFlowSeqEntry_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
  | .consMore _ _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 h2 h3 h4 =>
    have u0 := tFlowSeqEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowSeqEntries_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .consMore _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (tFlowSeqEntry_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (tFlowSeqEntries_cut h4 (by omega) a3)
  | .consEnd _ _ _ s₁ s₂ s₃ _ _ h0 h1 h2 h3 =>
    have u0 := tFlowSeqEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .consEnd _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _
      (tFlowSeqEntry_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)

lemma tFlowSeqEntry_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowSeqEntry n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowSeqEntry n c (cut t s) (cut t m) ev := by
  match h with
  | .node _ _ _ _ _ h0 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .node _ _ _ _ _ (tFlowNode_cut h0 (by omega) hl)
  | .pairValue _ _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 hkl h2 h3 h4 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := sSeparate_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowNode_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .pairValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (tFlowNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (keyOneLine_cut hkl (u1.trans u0) (by omega))
      (glit_cut h2 (by omega) a1)
      (sSeparate_cut h3 (by omega) a2)
      (tFlowNode_cut h4 (by omega) a3)
  | .pairEmpty _ _ _ s₁ s₂ _ _ h0 h1 hkl h2 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .pairEmpty _ _ _ (cut t s₁) (cut t s₂) _ _
      (tFlowNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (keyOneLine_cut hkl (u1.trans u0) (by omega))
      (glit_cut h2 (by omega) a1)
  | .pairJsonAdjacentValue _ _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 hkl h2 h3 h4 =>
    have u0 := tCFlowJsonNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowNode_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .pairJsonAdjacentValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (tCFlowJsonNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (keyOneLine_cut hkl (u1.trans u0) (by omega))
      (glit_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (tFlowNode_cut h4 (by omega) a3)
  | .explicitPairJsonAdjacentValue _ _ _ s₁ s₂ s₃ s₄ s₅ s₆ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tCFlowJsonNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    have u5 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h5
    have l5 := u5.length_le
    have a5 := a4.suffix u5
    have u6 := tFlowNode_suffix h6
    have l6 := u6.length_le
    have a6 := a5.suffix u6
    exact .explicitPairJsonAdjacentValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) (cut t s₅) (cut t s₆) _ _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tCFlowJsonNode_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
      ((gopt_cut sSeparate_cut) h5 (by omega) a4)
      (tFlowNode_cut h6 (by omega) a5)
  | .explicitPairValue _ _ _ s₁ s₂ s₃ s₄ s₅ s₆ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    have u5 := sSeparate_suffix h5
    have l5 := u5.length_le
    have a5 := a4.suffix u5
    have u6 := tFlowNode_suffix h6
    have l6 := u6.length_le
    have a6 := a5.suffix u6
    exact .explicitPairValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) (cut t s₅) (cut t s₆) _ _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
      (sSeparate_cut h5 (by omega) a4)
      (tFlowNode_cut h6 (by omega) a5)
  | .explicitPairEmpty _ _ _ s₁ s₂ s₃ s₄ _ _ h0 h1 h2 h3 h4 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .explicitPairEmpty _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
  | .explicitPairKeyOnly _ _ _ s₁ s₂ _ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .explicitPairKeyOnly _ _ _ (cut t s₁) (cut t s₂) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
  | .explicitPairEmptyNodes _ _ _ s₁ _ h0 h1 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .explicitPairEmptyNodes _ _ _ (cut t s₁) _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
  | .emptyKeyValue _ _ _ s₁ s₂ _ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .emptyKeyValue _ _ _ (cut t s₁) (cut t s₂) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
  | .emptyKeyEmpty _ _ _ _ h0 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .emptyKeyEmpty _ _ _ _ (glit_cut h0 (by omega) hl)
  | .explicitEmptyKeyValue _ _ _ s₁ s₂ s₃ s₄ _ _ h0 h1 h2 h3 h4 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := sSeparate_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowNode_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .explicitEmptyKeyValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      (sSeparate_cut h3 (by omega) a2)
      (tFlowNode_cut h4 (by omega) a3)
  | .explicitEmptyKeyEmpty _ _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .explicitEmptyKeyEmpty _ _ _ (cut t s₁) (cut t s₂) _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)

lemma tFlowMapping_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowMapping n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowMapping n c (cut t s) (cut t m) ev := by
  match h with
  | .empty _ _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .empty _ _ _ (cut t s₁) (cut t s₂) _
      (glit_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
  | .nonempty _ _ _ s₁ s₂ s₃ _ _ h0 h1 h2 h3 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowMapEntries_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := glit_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .nonempty _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _
      (glit_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (tFlowMapEntries_cut h2 (by omega) a1)
      (glit_cut h3 (by omega) a2)

lemma tFlowMapEntries_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowMapEntries n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowMapEntries n c (cut t s) (cut t m) ev := by
  match h with
  | .single _ _ _ s₁ _ _ h0 h1 =>
    have u0 := tFlowMapEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .single _ _ _ (cut t s₁) _ _
      (tFlowMapEntry_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
  | .consMore _ _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 h2 h3 h4 =>
    have u0 := tFlowMapEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowMapEntries_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .consMore _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (tFlowMapEntry_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (tFlowMapEntries_cut h4 (by omega) a3)
  | .consEnd _ _ _ s₁ s₂ s₃ _ _ h0 h1 h2 h3 =>
    have u0 := tFlowMapEntry_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    exact .consEnd _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) _ _
      (tFlowMapEntry_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)

lemma tFlowMapEntry_cut {n : Nat} {c : YamlContext} {t : Nat} {s m : SurfPos} {ev : List Event}
    (h : TFlowMapEntry n c s m ev) (ht : t ≤ m.chars.length) (hl : LineAt t s.chars) :
    TFlowMapEntry n c (cut t s) (cut t m) ev := by
  match h with
  | .explicitValue _ _ _ s₁ s₂ s₃ s₄ s₅ s₆ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    have u5 := sSeparate_suffix h5
    have l5 := u5.length_le
    have a5 := a4.suffix u5
    have u6 := tFlowNode_suffix h6
    have l6 := u6.length_le
    have a6 := a5.suffix u6
    exact .explicitValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) (cut t s₅) (cut t s₆) _ _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
      (sSeparate_cut h5 (by omega) a4)
      (tFlowNode_cut h6 (by omega) a5)
  | .explicitEmpty _ _ _ s₁ s₂ s₃ s₄ _ _ h0 h1 h2 h3 h4 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .explicitEmpty _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
  | .explicitKeyOnly _ _ _ s₁ s₂ _ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .explicitKeyOnly _ _ _ (cut t s₁) (cut t s₂) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
  | .implicitValue _ _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 h2 h3 h4 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := sSeparate_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowNode_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .implicitValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (tFlowNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      (sSeparate_cut h3 (by omega) a2)
      (tFlowNode_cut h4 (by omega) a3)
  | .implicitEmpty _ _ _ s₁ s₂ _ _ h0 h1 h2 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .implicitEmpty _ _ _ (cut t s₁) (cut t s₂) _ _
      (tFlowNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
  | .jsonKeyAdjacentValue _ _ _ s₁ s₂ s₃ s₄ _ _ _ h0 h1 h2 h3 h4 =>
    have u0 := tCFlowJsonNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowNode_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .jsonKeyAdjacentValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _ _
      (tCFlowJsonNode_cut h0 (by omega) hl)
      ((gopt_cut sSeparate_cut) h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (tFlowNode_cut h4 (by omega) a3)
  | .explicitJsonKeyAdjacentValue _ _ _ s₁ s₂ s₃ s₄ s₅ s₆ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tCFlowJsonNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := glit_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    have u5 := gopt_suffix (fun _ _ h => sSeparate_suffix h) h5
    have l5 := u5.length_le
    have a5 := a4.suffix u5
    have u6 := tFlowNode_suffix h6
    have l6 := u6.length_le
    have a6 := a5.suffix u6
    exact .explicitJsonKeyAdjacentValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) (cut t s₅) (cut t s₆) _ _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tCFlowJsonNode_cut h2 (by omega) a1)
      ((gopt_cut sSeparate_cut) h3 (by omega) a2)
      (glit_cut h4 (by omega) a3)
      ((gopt_cut sSeparate_cut) h5 (by omega) a4)
      (tFlowNode_cut h6 (by omega) a5)
  | .bareKey _ _ _ _ _ h0 =>
    have u0 := tFlowNode_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .bareKey _ _ _ _ _ (tFlowNode_cut h0 (by omega) hl)
  | .emptyKeyValue _ _ _ s₁ s₂ _ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := tFlowNode_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .emptyKeyValue _ _ _ (cut t s₁) (cut t s₂) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (tFlowNode_cut h2 (by omega) a1)
  | .emptyKeyEmpty _ _ _ _ h0 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    exact .emptyKeyEmpty _ _ _ _ (glit_cut h0 (by omega) hl)
  | .explicitEmptyNodes _ _ _ s₁ _ h0 h1 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    exact .explicitEmptyNodes _ _ _ (cut t s₁) _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
  | .explicitEmptyKeyValue _ _ _ s₁ s₂ s₃ s₄ _ _ h0 h1 h2 h3 h4 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    have u3 := sSeparate_suffix h3
    have l3 := u3.length_le
    have a3 := a2.suffix u3
    have u4 := tFlowNode_suffix h4
    have l4 := u4.length_le
    have a4 := a3.suffix u4
    exact .explicitEmptyKeyValue _ _ _ (cut t s₁) (cut t s₂) (cut t s₃) (cut t s₄) _ _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)
      (sSeparate_cut h3 (by omega) a2)
      (tFlowNode_cut h4 (by omega) a3)
  | .explicitEmptyKeyEmpty _ _ _ s₁ s₂ _ h0 h1 h2 =>
    have u0 := glit_suffix h0
    have l0 := u0.length_le
    have a0 := hl.suffix u0
    have u1 := sSeparate_suffix h1
    have l1 := u1.length_le
    have a1 := a0.suffix u1
    have u2 := glit_suffix h2
    have l2 := u2.length_le
    have a2 := a1.suffix u2
    exact .explicitEmptyKeyEmpty _ _ _ (cut t s₁) (cut t s₂) _
      (glit_cut h0 (by omega) hl)
      (sSeparate_cut h1 (by omega) a0)
      (glit_cut h2 (by omega) a1)

end

/-! ## Column 0 is a line start

A position at column 0 that a derivation reaches is the start of its text or stands behind a
line break: the rules only test the column, they never set it. -/

/-- In the text `T`, a position at column 0 starts a line. -/
def Good (T : List Char) (x : SurfPos) : Prop := x.col = 0 → LineAt x.chars.length T

/-- From `s` to `m`, column 0 stays a line start. -/
def LS (s m : SurfPos) : Prop := ∀ T, s.chars <:+ T → Good T s → Good T m

lemma LS.refl (s : SurfPos) : LS s s := fun _ _ g => g

lemma ls_of_pos {s m : SurfPos} (h : m.col ≠ 0) : LS s m := fun _ _ _ h0 => absurd h0 h

/-- A derivation from a position behind the start, off column 0. -/
lemma ls_from {s a m : SurfPos} (h : LS a m) (ha : a.col ≠ 0) (hs : a.chars <:+ s.chars) :
    LS s m := fun T hT _ => h T (hs.trans hT) (fun h0 => absurd h0 ha)

lemma good_after {T rest : List Char} {b : Char} {col : Nat} (hs : (b :: rest) <:+ T)
    (hb : b = '\n' ∨ b = '\r') : Good T ⟨rest, col⟩ := by
  intro _ _ _
  obtain ⟨pre, rfl⟩ := hs
  refine ⟨b, ?_, hb⟩
  simp only [List.length_append, List.length_cons]
  rw [show pre.length + (rest.length + 1) - rest.length - 1 = pre.length from by omega]
  simp

lemma gchar_ls {p : Char → Prop} {s m : SurfPos} (h : GChar p s m) : LS s m := by
  cases h; exact ls_of_pos (Nat.succ_ne_zero _)

lemma glit_ls {ch : Char} {s m : SurfPos} (h : GLit ch s m) : LS s m := by
  cases h; exact ls_of_pos (Nat.succ_ne_zero _)

lemma gstar_ls {P : SurfPos → SurfPos → Prop} (hP : ∀ {a b}, P a b → LS a b)
    (hS : ∀ a b, P a b → b.chars <:+ a.chars) {s m : SurfPos} (h : GStar P s m) : LS s m := by
  induction h with
  | nil s => exact LS.refl _
  | cons s₁ s₂ s₃ hp _ ih => exact fun T hT g => ih T ((hS _ _ hp).trans hT) (hP hp T hT g)

lemma gplus_ls {P : SurfPos → SurfPos → Prop} (hP : ∀ {a b}, P a b → LS a b)
    (hS : ∀ a b, P a b → b.chars <:+ a.chars) {s m : SurfPos} (h : GPlus P s m) : LS s m := by
  match h with
  | .mk _ _ _ hp hs =>
    exact fun T hT g => gstar_ls hP hS hs T ((hS _ _ hp).trans hT) (hP hp T hT g)

lemma gopt_ls {P : SurfPos → SurfPos → Prop} (hP : ∀ {a b}, P a b → LS a b) {s m : SurfPos}
    (h : GOpt P s m) : LS s m := by
  match h with
  | .none _ => exact LS.refl _
  | .some _ _ hp => exact hP hp

lemma gseq_ls {P Q : SurfPos → SurfPos → Prop} (hP : ∀ {a b}, P a b → LS a b)
    (hQ : ∀ {a b}, Q a b → LS a b) (hS : ∀ a b, P a b → b.chars <:+ a.chars) {s m : SurfPos}
    (h : GSeq P Q s m) : LS s m := by
  match h with
  | .mk _ _ _ hp hq => exact fun T hT g => hQ hq T ((hS _ _ hp).trans hT) (hP hp T hT g)

lemma galt_ls {P Q : SurfPos → SurfPos → Prop} (hP : ∀ {a b}, P a b → LS a b)
    (hQ : ∀ {a b}, Q a b → LS a b) {s m : SurfPos} (h : GAlt P Q s m) : LS s m := by
  match h with
  | .left _ _ hp => exact hP hp
  | .right _ _ hq => exact hQ hq

lemma sbBreak_ls {s m : SurfPos} (h : SBBreak s m) : LS s m := by
  intro T hT _
  match h with
  | .crLf rest col => exact good_after ((List.suffix_cons _ _).trans hT) (Or.inl rfl)
  | .cr rest col => exact good_after hT (Or.inr rfl)
  | .lf rest col => exact good_after hT (Or.inl rfl)

lemma sbComment_ls {s m : SurfPos} (h : SBComment s m) : LS s m := by
  match h with
  | .break _ _ hb => exact sbBreak_ls hb
  | .eof col => exact LS.refl _

lemma sswhite_ls {s m : SurfPos} (h : SSWhite s m) : LS s m := by
  cases h <;> exact ls_of_pos (Nat.succ_ne_zero _)

lemma sIndent_ls {n : Nat} {s m : SurfPos} (h : SIndent n s m) : LS s m := by
  induction h with
  | zero s => exact LS.refl _
  | succ n rest col s' _ ih => exact ls_from ih (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma sIndentLt_ls {n : Nat} {s m : SurfPos} (h : SIndentLt n s m) : LS s m := by
  obtain ⟨k, -, h⟩ := h; exact sIndent_ls h

lemma sIndentLe_ls {n : Nat} {s m : SurfPos} (h : SIndentLe n s m) : LS s m := by
  obtain ⟨k, -, h⟩ := h; exact sIndent_ls h

lemma indentLeEnd_ls {n : Nat} {s m : SurfPos}
    (h : (fun a b => SIndentLe n a b ∧ b.chars = []) s m) : LS s m := sIndentLe_ls h.1

lemma sSeparateInLine_ls {s m : SurfPos} (h : SSeparateInLine s m) : LS s m := by
  match h with
  | .whites _ _ hw => exact gplus_ls sswhite_ls (fun _ _ => sswhite_suffix) hw
  | .startOfLine chars => exact LS.refl _

lemma sFlowLinePrefix_ls {n : Nat} {s m : SurfPos}
    (h : SFlowLinePrefix n s m) : LS s m := by
  match h with
  | .mk _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := (gopt_ls sSeparateInLine_ls) h1 T u0 g0
    exact g1

lemma sLEmpty_ls {n : Nat} {c : YamlContext} {s m : SurfPos}
    (h : SLEmpty n c s m) : LS s m := by
  match h with
  | .block _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := (gopt_ls sIndentLe_ls) h0 T hT g
    have u0 := (gopt_suffix (fun _ _ h => sIndentLe_suffix h) h0).trans hT
    have g1 := sbBreak_ls h1 T u0 g0
    exact g1
  | .flow _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := (gopt_ls sFlowLinePrefix_ls) h0 T hT g
    have u0 := (gopt_suffix (fun _ _ h => sFlowLinePrefix_suffix h) h0).trans hT
    have g1 := sbBreak_ls h1 T u0 g0
    exact g1
  | .flowLt _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sIndentLt_ls h0 T hT g
    have u0 := (sIndentLt_suffix h0).trans hT
    have g1 := sbBreak_ls h1 T u0 g0
    exact g1

lemma scNbCommentText_ls {s m : SurfPos} (h : SCNbCommentText s m) : LS s m := by
  match h with
  | .mk rest col _ h0 =>
    exact ls_from (gstar_ls gchar_ls (fun _ _ h => gchar_suffix h) h0) (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma ssbComment_ls {s m : SurfPos}
    (h : SSBComment s m) : LS s m := by
  match h with
  | .withSep _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := sSeparateInLine_ls h0 T hT g
    have u0 := (sSeparateInLine_suffix h0).trans hT
    have g1 := (gopt_ls scNbCommentText_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => scNbCommentText_suffix h) h1).trans u0
    have g2 := sbComment_ls h2 T u1 g1
    exact g2
  | .noSep _ _ h0 =>
    intro T hT g
    have g0 := sbComment_ls h0 T hT g
    exact g0

lemma slComment_ls {s m : SurfPos}
    (h : SLComment s m) : LS s m := by
  match h with
  | .mk _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := sSeparateInLine_ls h0 T hT g
    have u0 := (sSeparateInLine_suffix h0).trans hT
    have g1 := (gopt_ls scNbCommentText_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => scNbCommentText_suffix h) h1).trans u0
    have g2 := sbComment_ls h2 T u1 g1
    exact g2

lemma sslComments_ls {s m : SurfPos} (h : SSLComments s m) : LS s m := by
  match h with
  | .withComment _ _ _ h0 h1 =>
    exact fun T hT g => gstar_ls slComment_ls (fun _ _ h => slComment_suffix h) h1 T
      ((ssbComment_suffix h0).trans hT) (ssbComment_ls h0 T hT g)
  | .startOfLine chars _ h0 => exact gstar_ls slComment_ls (fun _ _ h => slComment_suffix h) h0

lemma sSeparateLines_ls {n : Nat} {s m : SurfPos}
    (h : SSeparateLines n s m) : LS s m := by
  match h with
  | .commented _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sslComments_ls h0 T hT g
    have u0 := (sslComments_suffix h0).trans hT
    have g1 := sFlowLinePrefix_ls h1 T u0 g0
    exact g1
  | .inline _ _ _ h0 =>
    intro T hT g
    have g0 := sSeparateInLine_ls h0 T hT g
    exact g0

lemma sSeparate_ls {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SSeparate n c s m) :
    LS s m := by
  cases c <;> first | exact sSeparateLines_ls h | exact sSeparateInLine_ls h

lemma scNsTagProperty_ls {s m : SurfPos} (h : SCNsTagProperty s m) : LS s m := by
  match h with
  | .verbatim rest col s₁ s₂ _ h0 h1 h2 hu =>
    exact ls_of_pos (by cases h2; exact Nat.succ_ne_zero _)
  | .secondary srest col _ h0 h1 hu =>
    exact ls_from (gstar_ls gchar_ls (fun _ _ h => gchar_suffix h) h0) (Nat.succ_ne_zero _)
      ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
  | .named rest col s₁ s₂ _ h0 h1 h2 h3 hu =>
    exact ls_from (gstar_ls gchar_ls (fun _ _ h => gchar_suffix h) h2) (by cases h1; exact Nat.succ_ne_zero _)
      ((glit_suffix h1).trans ((gplus_suffix (fun _ _ h => gchar_suffix h) h0).trans (List.suffix_cons _ _)))
  | .nonSpecific rest col h0 => exact ls_of_pos (Nat.succ_ne_zero _)
  | .primary rest col _ h0 h1 hu =>
    exact ls_from (gplus_ls gchar_ls (fun _ _ h => gchar_suffix h) h0) (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma scNsAnchorProperty_ls {s m : SurfPos} (h : SCNsAnchorProperty s m) : LS s m := by
  match h with
  | .mk rest col _ h0 h1 =>
    exact ls_from (gplus_ls gchar_ls (fun _ _ h => gchar_suffix h) h0) (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma scNsAliasNode_ls {s m : SurfPos} (h : SCNsAliasNode s m) : LS s m := by
  match h with
  | .mk rest col _ h0 h1 =>
    exact ls_from (gplus_ls gchar_ls (fun _ _ h => gchar_suffix h) h0) (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma snbDoubleChar_ls {s m : SurfPos} (h : SNbDoubleChar s m) : LS s m := by
  cases h <;> exact ls_of_pos (Nat.succ_ne_zero _)

lemma ssDoubleEscaped_ls {n : Nat} {s m : SurfPos}
    (h : SSDoubleEscaped n s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := (gstar_ls sswhite_ls (fun _ _ h => sswhite_suffix h)) h0 T hT g
    have u0 := (gstar_suffix (fun _ _ h => sswhite_suffix h) h0).trans hT
    have g1 := glit_ls h1 T u0 g0
    have u1 := (glit_suffix h1).trans u0
    have g2 := sbBreak_ls h2 T u1 g1
    have u2 := (sbBreak_suffix h2).trans u1
    have g3 := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) h3 T u2 g2
    have u3 := (gstar_suffix (fun _ _ h => sLEmpty_suffix h) h3).trans u2
    have g4 := sFlowLinePrefix_ls h4 T u3 g3
    exact g4

lemma ssDoubleBreak_ls {n : Nat} {s m : SurfPos}
    (h : SSDoubleBreak n s m) : LS s m := by
  match h with
  | .escaped _ _ _ h0 =>
    intro T hT g
    have g0 := ssDoubleEscaped_ls h0 T hT g
    exact g0
  | .flowFold _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := sbBreak_ls h0 T hT g
    have u0 := (sbBreak_suffix h0).trans hT
    have g1 := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) h1 T u0 g0
    have u1 := (gstar_suffix (fun _ _ h => sLEmpty_suffix h) h1).trans u0
    have g2 := sFlowLinePrefix_ls h2 T u1 g1
    exact g2

lemma snbDoubleMultiLine_ls {n : Nat} {s m : SurfPos}
    (h : SNbDoubleMultiLine n s m) : LS s m := by
  match h with
  | .single _ _ _ h0 =>
    intro T hT g
    have g0 := (gstar_ls snbDoubleChar_ls (fun _ _ h => snbDoubleChar_suffix h)) h0 T hT g
    exact g0
  | .multi _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := (gstar_ls snbDoubleChar_ls (fun _ _ h => snbDoubleChar_suffix h)) h0 T hT g
    have u0 := (gstar_suffix (fun _ _ h => snbDoubleChar_suffix h) h0).trans hT
    have g1 := ssDoubleBreak_ls h1 T u0 g0
    have u1 := (ssDoubleBreak_suffix h1).trans u0
    have g2 := snbDoubleMultiLine_ls h2 T u1 g1
    exact g2

lemma snbDoubleText_ls {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SNbDoubleText n c s m) :
    LS s m := by
  cases c <;> first
    | exact snbDoubleMultiLine_ls h
    | exact gstar_ls snbDoubleChar_ls (fun _ _ h => snbDoubleChar_suffix h) h

lemma scDoubleQuoted_ls {n : Nat} {c : YamlContext} {s m : SurfPos}
    (h : SCDoubleQuoted n c s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := snbDoubleText_ls h1 T u0 g0
    have u1 := (snbDoubleText_suffix h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2

lemma snbSingleChar_ls {s m : SurfPos} (h : SNbSingleChar s m) : LS s m := by
  cases h <;> exact ls_of_pos (Nat.succ_ne_zero _)

lemma snbSingleMultiLine_ls {n : Nat} {s m : SurfPos}
    (h : SNbSingleMultiLine n s m) : LS s m := by
  match h with
  | .single _ _ _ h0 =>
    intro T hT g
    have g0 := (gstar_ls snbSingleChar_ls (fun _ _ h => snbSingleChar_suffix h)) h0 T hT g
    exact g0
  | .multi _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := (gstar_ls snbSingleChar_ls (fun _ _ h => snbSingleChar_suffix h)) h0 T hT g
    have u0 := (gstar_suffix (fun _ _ h => snbSingleChar_suffix h) h0).trans hT
    have g1 := sbBreak_ls h1 T u0 g0
    have u1 := (sbBreak_suffix h1).trans u0
    have g2 := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) h2 T u1 g1
    have u2 := (gstar_suffix (fun _ _ h => sLEmpty_suffix h) h2).trans u1
    have g3 := sFlowLinePrefix_ls h3 T u2 g2
    have u3 := (sFlowLinePrefix_suffix h3).trans u2
    have g4 := snbSingleMultiLine_ls h4 T u3 g3
    exact g4

lemma snbSingleText_ls {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SNbSingleText n c s m) :
    LS s m := by
  cases c <;> first
    | exact snbSingleMultiLine_ls h
    | exact gstar_ls snbSingleChar_ls (fun _ _ h => snbSingleChar_suffix h) h

lemma scSingleQuoted_ls {n : Nat} {c : YamlContext} {s m : SurfPos}
    (h : SCSingleQuoted n c s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := snbSingleText_ls h1 T u0 g0
    have u1 := (snbSingleText_suffix h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2

lemma snsPlainFirst_ls {c : YamlContext} {s m : SurfPos} (h : SNsPlainFirst c s m) : LS s m := by
  cases h <;> exact ls_of_pos (Nat.succ_ne_zero _)

lemma snsPlainChar_ls {c : YamlContext} {s m : SurfPos} (h : SNsPlainChar c s m) : LS s m := by
  cases h <;> exact ls_of_pos (Nat.succ_ne_zero _)

lemma snbNsPlainInLineEntry_ls {c : YamlContext} {s m : SurfPos}
    (h : SNbNsPlainInLineEntry c s m) : LS s m := by
  match h with
  | .mk _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := (gstar_ls sswhite_ls (fun _ _ h => sswhite_suffix h)) h0 T hT g
    have u0 := (gstar_suffix (fun _ _ h => sswhite_suffix h) h0).trans hT
    have g1 := snsPlainChar_ls h1 T u0 g0
    exact g1
  | .hash _ _ _ h0 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    exact g0

lemma snsPlainOneLine_ls {c : YamlContext} {s m : SurfPos}
    (h : SNsPlainOneLine c s m) : LS s m := by
  match h with
  | .mk _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := snsPlainFirst_ls h0 T hT g
    have u0 := (snsPlainFirst_suffix h0).trans hT
    have g1 := (gstar_ls snbNsPlainInLineEntry_ls (fun _ _ h => snbNsPlainInLineEntry_suffix h)) h1 T u0 g0
    exact g1

lemma ssNsPlainNextLine_ls {n : Nat} {c : YamlContext} {s m : SurfPos}
    (h : SSNsPlainNextLine n c s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 =>
    intro T hT g
    have g0 := (gstar_ls sswhite_ls (fun _ _ h => sswhite_suffix h)) h0 T hT g
    have u0 := (gstar_suffix (fun _ _ h => sswhite_suffix h) h0).trans hT
    have g1 := sbBreak_ls h1 T u0 g0
    have u1 := (sbBreak_suffix h1).trans u0
    have g2 := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) h2 T u1 g1
    have u2 := (gstar_suffix (fun _ _ h => sLEmpty_suffix h) h2).trans u1
    have g3 := sFlowLinePrefix_ls h3 T u2 g2
    have u3 := (sFlowLinePrefix_suffix h3).trans u2
    have g4 := snsPlainChar_ls h4 T u3 g3
    have u4 := (snsPlainChar_suffix h4).trans u3
    have g5 := (gstar_ls snbNsPlainInLineEntry_ls (fun _ _ h => snbNsPlainInLineEntry_suffix h)) h5 T u4 g4
    exact g5

lemma snsPlainMultiLine_ls {n : Nat} {c : YamlContext} {s m : SurfPos}
    (h : SNsPlainMultiLine n c s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := snsPlainOneLine_ls h0 T hT g
    have u0 := (snsPlainOneLine_suffix h0).trans hT
    have g1 := (gstar_ls ssNsPlainNextLine_ls (fun _ _ h => ssNsPlainNextLine_suffix h)) h1 T u0 g0
    exact g1

lemma snsPlain_ls {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SNsPlain n c s m) :
    LS s m := by
  cases c <;> first | exact snsPlainMultiLine_ls h | exact snsPlainOneLine_ls h

lemma scIndentationIndicator_ls {s m : SurfPos}
    (h : SCIndentationIndicator s m) : LS s m := by
  match h with
  | .empty _ =>
    intro T hT g
    exact g
  | .digit _ _ h0 =>
    intro T hT g
    have g0 := gchar_ls h0 T hT g
    exact g0

lemma scChompingIndicator_ls {s m : SurfPos}
    (h : SCChompingIndicator s m) : LS s m := by
  match h with
  | .empty _ =>
    intro T hT g
    exact g
  | .strip _ _ h0 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    exact g0
  | .keep _ _ h0 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    exact g0

lemma scbBlockHeader_ls {s m : SurfPos}
    (h : SCBBlockHeader s m) : LS s m := by
  match h with
  | .mk _ _ _ h0 h1 =>
    intro T hT g
    have g0 := (galt_ls (gseq_ls scIndentationIndicator_ls scChompingIndicator_ls (fun _ _ h => scIndentationIndicator_suffix h)) (gseq_ls scChompingIndicator_ls scIndentationIndicator_ls (fun _ _ h => scChompingIndicator_suffix h))) h0 T hT g
    have u0 := ((galt_suf (fun _ _ h => gseq_suffix (fun _ _ h => scIndentationIndicator_suffix h) (fun _ _ h => scChompingIndicator_suffix h) h) (fun _ _ h => gseq_suffix (fun _ _ h => scChompingIndicator_suffix h) (fun _ _ h => scIndentationIndicator_suffix h) h)) _ _ h0).trans hT
    have g1 := ssbComment_ls h1 T u0 g0
    exact g1

lemma slNbLiteralText_ls {n : Nat} {s m : SurfPos}
    (h : SLNbLiteralText n s m) : LS s m := by
  match h with
  | .mk _ _ _ _ h0 h1 _ =>
    intro T hT g
    have g0 := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) h0 T hT g
    have u0 := (gstar_suffix (fun _ _ h => sLEmpty_suffix h) h0).trans hT
    have g1 := (gseq_ls sIndent_ls (gplus_ls gchar_ls (fun _ _ h => gchar_suffix h)) (fun _ _ h => sIndent_suffix h)) h1 T u0 g0
    exact g1

lemma sbNbLiteralNext_ls {n : Nat} {s m : SurfPos}
    (h : SBNbLiteralNext n s m) : LS s m := by
  match h with
  | .mk _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sbBreak_ls h0 T hT g
    have u0 := (sbBreak_suffix h0).trans hT
    have g1 := slNbLiteralText_ls h1 T u0 g0
    exact g1

lemma slTrailComments_ls {n : Nat} {s m : SurfPos}
    (h : SLTrailComments n s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ h0 h1 h2 h3 =>
    intro T hT g
    have g0 := sIndentLt_ls h0 T hT g
    have u0 := (sIndentLt_suffix h0).trans hT
    have g1 := scNbCommentText_ls h1 T u0 g0
    have u1 := (scNbCommentText_suffix h1).trans u0
    have g2 := sbComment_ls h2 T u1 g1
    have u2 := (sbComment_suffix h2).trans u1
    have g3 := (gstar_ls slComment_ls (fun _ _ h => slComment_suffix h)) h3 T u2 g2
    exact g3

lemma slLiteralContent_ls {n : Nat} {s m : SurfPos}
    (h : SLLiteralContent n s m) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := (gopt_ls (gseq_ls slNbLiteralText_ls (gstar_ls sbNbLiteralNext_ls (fun _ _ h => sbNbLiteralNext_suffix h)) (fun _ _ h => slNbLiteralText_suffix h))) h0 T hT g
    have u0 := (gopt_suffix (fun _ _ h => gseq_suffix (fun _ _ h => slNbLiteralText_suffix h) (fun _ _ h => gstar_suffix (fun _ _ h => sbNbLiteralNext_suffix h) h) h) h0).trans hT
    have g1 := (gopt_ls sbBreak_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sbBreak_suffix h) h1).trans u0
    have g2 := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) h2 T u1 g1
    have u2 := (gstar_suffix (fun _ _ h => sLEmpty_suffix h) h2).trans u1
    have g3 := (gopt_ls slTrailComments_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => slTrailComments_suffix h) h3).trans u2
    have g4 := (gopt_ls indentLeEnd_ls) h4 T u3 g3
    exact g4

lemma sclLiteral_ls {n : Nat} {s m : SurfPos} (h : SCLLiteral n s m) : LS s m := by
  match h with
  | .mk _ k rest col s₁ _ h0 h1 =>
    exact ls_from (fun T hT g => slLiteralContent_ls h1 T ((scbBlockHeader_suffix h0).trans hT)
      (scbBlockHeader_ls h0 T hT g)) (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma sclFolded_ls {n : Nat} {s m : SurfPos} (h : SCLFolded n s m) : LS s m := by
  match h with
  | .mk _ k rest col s₁ _ h0 h1 =>
    exact ls_from (fun T hT g => slLiteralContent_ls h1 T ((scbBlockHeader_suffix h0).trans hT)
      (scbBlockHeader_ls h0 T hT g)) (Nat.succ_ne_zero _) (List.suffix_cons _ _)

lemma lift_ls {P : SurfPos → SurfPos → Prop} (hP : ∀ {a b}, P a b → LS a b) :
    ∀ a b ev, Lift P a b ev → LS a b := fun _ _ _ h => hP h.1

lemma topt_ls {P : TRel} (hP : ∀ a b ev, P a b ev → LS a b) :
    ∀ a b ev, TOpt P a b ev → LS a b := by
  intro a b ev h
  match h with
  | .none _ => exact LS.refl _
  | .some _ _ _ hp => exact hP _ _ _ hp

lemma tseq_ls {P Q : TRel} (hP : ∀ a b ev, P a b ev → LS a b) (hQ : ∀ a b ev, Q a b ev → LS a b)
    (hS : ∀ a b ev, P a b ev → b.chars <:+ a.chars) :
    ∀ a b ev, TSeq P Q a b ev → LS a b := by
  intro a b ev h
  match h with
  | .mk _ _ _ _ _ hp hq =>
    exact fun T hT g => hQ _ _ _ hq T ((hS _ _ _ hp).trans hT) (hP _ _ _ hp T hT g)

lemma tTag_ls {s m : SurfPos} {ev : List Event} (h : TCNsTagProperty s m ev) : LS s m :=
  scNsTagProperty_ls h.1

lemma tAnchor_ls {s m : SurfPos} {ev : List Event} (h : TCNsAnchorProperty s m ev) : LS s m :=
  scNsAnchorProperty_ls h.1

lemma tAlias_ls {s m : SurfPos} {ev : List Event} (h : TCNsAliasNode s m ev) : LS s m :=
  scNsAliasNode_ls h.1

lemma tprops_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TCNsProperties n c s m ev) : LS s m := by
  match h with
  | .tagFirst _ _ _ _ _ h0 h1 =>
    exact fun T hT g => topt_ls (tseq_ls (lift_ls sSeparate_ls) (fun _ _ _ h => tAnchor_ls h)
      (lift_suf (fun _ _ h => sSeparate_suffix h))) _ _ _ h1 T ((tTag_suffix h0).trans hT)
      (tTag_ls h0 T hT g)
  | .anchorFirst _ _ _ _ _ h0 h1 =>
    exact fun T hT g => topt_ls (tseq_ls (lift_ls sSeparate_ls) (fun _ _ _ h => tTag_ls h)
      (lift_suf (fun _ _ h => sSeparate_suffix h))) _ _ _ h1 T ((tAnchor_suffix h0).trans hT)
      (tAnchor_ls h0 T hT g)

mutual

lemma tBlockNode_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TBlockNode n c s m ev) : LS s m := by
  match h with
  | .blockLiteral _ _ _ _ _ _ _ h0 h1 _ h3 _ =>
    intro T hT g
    have g0 := sSeparate_ls h0 T hT g
    have u0 := (sSeparate_suffix h0).trans hT
    have g1 := (topt_ls (tseq_ls (fun _ _ _ h => tprops_ls h) (lift_ls sSeparate_ls) (fun _ _ _ h => tprops_suffix h))) _ _ _ h1 T u0 g0
    have u1 := ((topt_suf (tseq_suf (fun _ _ _ h => tprops_suffix h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ h1).trans u0
    have g3 := sclLiteral_ls h3 T u1 g1
    exact g3
  | .blockFolded _ _ _ _ _ _ _ h0 h1 _ h3 _ =>
    intro T hT g
    have g0 := sSeparate_ls h0 T hT g
    have u0 := (sSeparate_suffix h0).trans hT
    have g1 := (topt_ls (tseq_ls (fun _ _ _ h => tprops_ls h) (lift_ls sSeparate_ls) (fun _ _ _ h => tprops_suffix h))) _ _ _ h1 T u0 g0
    have u1 := ((topt_suf (tseq_suf (fun _ _ _ h => tprops_suffix h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ h1).trans u0
    have g3 := sclFolded_ls h3 T u1 g1
    exact g3
  | .blockSeq _ _ _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := (topt_ls (tseq_ls (lift_ls sSeparate_ls) (fun _ _ _ h => tprops_ls h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ h0 T hT g
    have u0 := ((topt_suf (tseq_suf (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tprops_suffix h))) _ _ _ h0).trans hT
    have g1 := sslComments_ls h1 T u0 g0
    have u1 := (sslComments_suffix h1).trans u0
    have g2 := tBlockSeqEntries_ls h2 T u1 g1
    exact g2
  | .blockMap _ _ _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := (topt_ls (tseq_ls (lift_ls sSeparate_ls) (fun _ _ _ h => tprops_ls h) (lift_suf (fun _ _ h => sSeparate_suffix h)))) _ _ _ h0 T hT g
    have u0 := ((topt_suf (tseq_suf (lift_suf (fun _ _ h => sSeparate_suffix h)) (fun _ _ _ h => tprops_suffix h))) _ _ _ h0).trans hT
    have g1 := sslComments_ls h1 T u0 g0
    have u1 := (sslComments_suffix h1).trans u0
    have g2 := tBlockMapEntries_ls h2 T u1 g1
    exact g2
  | .flowInBlock _ _ _ _ _ _ _ h0 _ h2 h3 =>
    intro T hT g
    have g0 := sSeparate_ls h0 T hT g
    have u0 := (sSeparate_suffix h0).trans hT
    have g2 := tFlowNode_ls h2 T u0 g0
    have u2 := (tFlowNode_suffix h2).trans u0
    have g3 := sslComments_ls h3 T u2 g2
    exact g3
  | .emptyNode _ _ _ _ h0 =>
    intro T hT g
    have g0 := sslComments_ls h0 T hT g
    exact g0

lemma tBlockIndented_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TBlockIndented n c s m ev) : LS s m := by
  match h with
  | .compactSeq _ _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := tCompactSeq_ls h1 T u0 g0
    exact g1
  | .compactMap _ _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := tCompactMap_ls h1 T u0 g0
    exact g1
  | .node _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tBlockNode_ls h0 T hT g
    exact g0
  | .empty _ _ _ _ h0 =>
    intro T hT g
    have g0 := sslComments_ls h0 T hT g
    exact g0

lemma tBlockSeqEntries_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockSeqEntries n s m ev) : LS s m := by
  match h with
  | .single _ _ _ _ _ _ _ h0 h1 _ h3 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := glit_ls h1 T u0 g0
    have u1 := (glit_suffix h1).trans u0
    have g3 := tBlockIndented_ls h3 T u1 g1
    exact g3
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := glit_ls h1 T u0 g0
    have u1 := (glit_suffix h1).trans u0
    have g3 := tBlockIndented_ls h3 T u1 g1
    have u3 := (tBlockIndented_suffix h3).trans u1
    have g4 := tBlockSeqEntries_ls h4 T u3 g3
    exact g4

lemma tBlockMapEntry_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockMapEntry n s m ev) : LS s m := by
  match h with
  | .explicit _ _ _ _ _ _ _ _ _ h0 _ h2 h3 h4 _ h6 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g2 := tBlockIndented_ls h2 T u0 g0
    have u2 := (tBlockIndented_suffix h2).trans u0
    have g3 := sIndent_ls h3 T u2 g2
    have u3 := (sIndent_suffix h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    have u4 := (glit_suffix h4).trans u3
    have g6 := tBlockIndented_ls h6 T u4 g4
    exact g6
  | .explicitEmpty _ _ _ _ _ h0 _ h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g2 := tBlockIndented_ls h2 T u0 g0
    exact g2
  | .implicitKeyNode _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := tImplicitKey_ls h0 T hT g
    have u0 := (tImplicitKey_suffix h0).trans hT
    have g1 := glit_ls h1 T u0 g0
    have u1 := (glit_suffix h1).trans u0
    have g2 := tBlockNode_ls h2 T u1 g1
    exact g2
  | .implicitKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := tImplicitKey_ls h0 T hT g
    have u0 := (tImplicitKey_suffix h0).trans hT
    have g1 := glit_ls h1 T u0 g0
    have u1 := (glit_suffix h1).trans u0
    have g2 := sslComments_ls h2 T u1 g1
    exact g2
  | .emptyKeyNode _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := tBlockNode_ls h1 T u0 g0
    exact g1
  | .emptyKeyEmpty _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sslComments_ls h1 T u0 g0
    exact g1

lemma tBlockMapEntries_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockMapEntries n s m ev) : LS s m := by
  match h with
  | .single _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := tBlockMapEntry_ls h1 T u0 g0
    exact g1
  | .cons _ _ _ _ _ _ _ h0 h1 _ h3 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := tBlockMapEntry_ls h1 T u0 g0
    have u1 := (tBlockMapEntry_suffix h1).trans u0
    have g3 := tBlockMapEntries_ls h3 T u1 g1
    exact g3

lemma tCompactSeq_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactSeq n s m ev) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ _ h0 _ h2 h3 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g2 := tBlockIndented_ls h2 T u0 g0
    have u2 := (tBlockIndented_suffix h2).trans u0
    have g3 := tCompactSeqTail_ls h3 T u2 g2
    exact g3

lemma tCompactSeqTail_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactSeqTail n s m ev) : LS s m := by
  match h with
  | .nil _ _ =>
    intro T hT g
    exact g
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g1 := glit_ls h1 T u0 g0
    have u1 := (glit_suffix h1).trans u0
    have g3 := tBlockIndented_ls h3 T u1 g1
    have u3 := (tBlockIndented_suffix h3).trans u1
    have g4 := tCompactSeqTail_ls h4 T u3 g3
    exact g4

lemma tCompactMap_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactMap n s m ev) : LS s m := by
  match h with
  | .mk _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := tBlockMapEntry_ls h0 T hT g
    have u0 := (tBlockMapEntry_suffix h0).trans hT
    have g1 := tCompactMapTail_ls h1 T u0 g0
    exact g1

lemma tCompactMapTail_ls {n : Nat} {s m : SurfPos} {ev : List Event}
    (h : TCompactMapTail n s m ev) : LS s m := by
  match h with
  | .nil _ _ =>
    intro T hT g
    exact g
  | .cons _ _ _ _ _ _ _ h0 _ h2 h3 =>
    intro T hT g
    have g0 := sIndent_ls h0 T hT g
    have u0 := (sIndent_suffix h0).trans hT
    have g2 := tBlockMapEntry_ls h2 T u0 g0
    have u2 := (tBlockMapEntry_suffix h2).trans u0
    have g3 := tCompactMapTail_ls h3 T u2 g2
    exact g3

lemma tImplicitKey_ls {s m : SurfPos} {ev : List Event}
    (h : TImplicitKey s m ev) : LS s m := by
  match h with
  | .jsonKey _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    have u0 := (tFlowNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparateInLine_ls) h1 T u0 g0
    exact g1
  | .yamlKey _ _ _ h0 h1 =>
    intro T hT g
    have g0 := snsPlain_ls h0 T hT g
    have u0 := (snsPlain_suffix h0).trans hT
    have g1 := (gopt_ls sSeparateInLine_ls) h1 T u0 g0
    exact g1

lemma tFlowNode_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) : LS s m := by
  match h with
  | .alias _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tAlias_ls h0 T hT g
    exact g0
  | .content _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowContent_ls h0 T hT g
    exact g0
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3 =>
    intro T hT g
    have g0 := tprops_ls h0 T hT g
    have u0 := (tprops_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g3 := tFlowContent_ls h3 T u1 g1
    exact g3
  | .propsEmpty _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tprops_ls h0 T hT g
    exact g0

lemma tFlowContent_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowContent n c s m ev) : LS s m := by
  match h with
  | .plain _ _ _ _ h0 =>
    intro T hT g
    have g0 := snsPlain_ls h0 T hT g
    exact g0
  | .flowSeq _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowSequence_ls h0 T hT g
    exact g0
  | .flowMap _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowMapping_ls h0 T hT g
    exact g0
  | .singleQ _ _ _ _ h0 =>
    intro T hT g
    have g0 := scSingleQuoted_ls h0 T hT g
    exact g0
  | .doubleQ _ _ _ _ h0 =>
    intro T hT g
    have g0 := scDoubleQuoted_ls h0 T hT g
    exact g0

lemma tCFlowJsonContent_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TCFlowJsonContent n c s m ev) : LS s m := by
  match h with
  | .flowSeq _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowSequence_ls h0 T hT g
    exact g0
  | .flowMap _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowMapping_ls h0 T hT g
    exact g0
  | .singleQ _ _ _ _ h0 =>
    intro T hT g
    have g0 := scSingleQuoted_ls h0 T hT g
    exact g0
  | .doubleQ _ _ _ _ h0 =>
    intro T hT g
    have g0 := scDoubleQuoted_ls h0 T hT g
    exact g0

lemma tCFlowJsonNode_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TCFlowJsonNode n c s m ev) : LS s m := by
  match h with
  | .content _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tCFlowJsonContent_ls h0 T hT g
    exact g0
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := tprops_ls h0 T hT g
    have u0 := (tprops_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tCFlowJsonContent_ls h2 T u1 g1
    exact g2

lemma tFlowSequence_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowSequence n c s m ev) : LS s m := by
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := tFlowSeqEntries_ls h2 T u1 g1
    have u2 := (tFlowSeqEntries_suffix h2).trans u1
    have g3 := glit_ls h3 T u2 g2
    exact g3

lemma tFlowSeqEntries_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowSeqEntries n c s m ev) : LS s m := by
  match h with
  | .single _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := tFlowSeqEntry_ls h0 T hT g
    have u0 := (tFlowSeqEntry_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    exact g1
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := tFlowSeqEntry_ls h0 T hT g
    have u0 := (tFlowSeqEntry_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := tFlowSeqEntries_ls h4 T u3 g3
    exact g4
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    intro T hT g
    have g0 := tFlowSeqEntry_ls h0 T hT g
    have u0 := (tFlowSeqEntry_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    exact g3

lemma tFlowSeqEntry_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowSeqEntry n c s m ev) : LS s m := by
  match h with
  | .node _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    exact g0
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 hkl h2 h3 h4 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    have u0 := (tFlowNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := sSeparate_ls h3 T u2 g2
    have u3 := (sSeparate_suffix h3).trans u2
    have g4 := tFlowNode_ls h4 T u3 g3
    exact g4
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 hkl h2 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    have u0 := (tFlowNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 hkl h2 h3 h4 =>
    intro T hT g
    have g0 := tCFlowJsonNode_ls h0 T hT g
    have u0 := (tCFlowJsonNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := tFlowNode_ls h4 T u3 g3
    exact g4
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tCFlowJsonNode_ls h2 T u1 g1
    have u2 := (tCFlowJsonNode_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    have u4 := (glit_suffix h4).trans u3
    have g5 := (gopt_ls sSeparate_ls) h5 T u4 g4
    have u5 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h5).trans u4
    have g6 := tFlowNode_ls h6 T u5 g5
    exact g6
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    have u2 := (tFlowNode_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    have u4 := (glit_suffix h4).trans u3
    have g5 := sSeparate_ls h5 T u4 g4
    have u5 := (sSeparate_suffix h5).trans u4
    have g6 := tFlowNode_ls h6 T u5 g5
    exact g6
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    have u2 := (tFlowNode_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    exact g4
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    exact g2
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    exact g1
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    exact g2
  | .emptyKeyEmpty _ _ _ _ h0 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    exact g0
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := sSeparate_ls h3 T u2 g2
    have u3 := (sSeparate_suffix h3).trans u2
    have g4 := tFlowNode_ls h4 T u3 g3
    exact g4
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2

lemma tFlowMapping_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowMapping n c s m ev) : LS s m := by
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := tFlowMapEntries_ls h2 T u1 g1
    have u2 := (tFlowMapEntries_suffix h2).trans u1
    have g3 := glit_ls h3 T u2 g2
    exact g3

lemma tFlowMapEntries_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowMapEntries n c s m ev) : LS s m := by
  match h with
  | .single _ _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := tFlowMapEntry_ls h0 T hT g
    have u0 := (tFlowMapEntry_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    exact g1
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := tFlowMapEntry_ls h0 T hT g
    have u0 := (tFlowMapEntry_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := tFlowMapEntries_ls h4 T u3 g3
    exact g4
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    intro T hT g
    have g0 := tFlowMapEntry_ls h0 T hT g
    have u0 := (tFlowMapEntry_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    exact g3

lemma tFlowMapEntry_ls {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowMapEntry n c s m ev) : LS s m := by
  match h with
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    have u2 := (tFlowNode_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    have u4 := (glit_suffix h4).trans u3
    have g5 := sSeparate_ls h5 T u4 g4
    have u5 := (sSeparate_suffix h5).trans u4
    have g6 := tFlowNode_ls h6 T u5 g5
    exact g6
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    have u2 := (tFlowNode_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    exact g4
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    exact g2
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    have u0 := (tFlowNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := sSeparate_ls h3 T u2 g2
    have u3 := (sSeparate_suffix h3).trans u2
    have g4 := tFlowNode_ls h4 T u3 g3
    exact g4
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    have u0 := (tFlowNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := tCFlowJsonNode_ls h0 T hT g
    have u0 := (tCFlowJsonNode_suffix h0).trans hT
    have g1 := (gopt_ls sSeparate_ls) h1 T u0 g0
    have u1 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := tFlowNode_ls h4 T u3 g3
    exact g4
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tCFlowJsonNode_ls h2 T u1 g1
    have u2 := (tCFlowJsonNode_suffix h2).trans u1
    have g3 := (gopt_ls sSeparate_ls) h3 T u2 g2
    have u3 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h3).trans u2
    have g4 := glit_ls h4 T u3 g3
    have u4 := (glit_suffix h4).trans u3
    have g5 := (gopt_ls sSeparate_ls) h5 T u4 g4
    have u5 := (gopt_suffix (fun _ _ h => sSeparate_suffix h) h5).trans u4
    have g6 := tFlowNode_ls h6 T u5 g5
    exact g6
  | .bareKey _ _ _ _ _ h0 =>
    intro T hT g
    have g0 := tFlowNode_ls h0 T hT g
    exact g0
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := tFlowNode_ls h2 T u1 g1
    exact g2
  | .emptyKeyEmpty _ _ _ _ h0 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    exact g0
  | .explicitEmptyNodes _ _ _ _ _ h0 h1 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    exact g1
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    have u2 := (glit_suffix h2).trans u1
    have g3 := sSeparate_ls h3 T u2 g2
    have u3 := (sSeparate_suffix h3).trans u2
    have g4 := tFlowNode_ls h4 T u3 g3
    exact g4
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    intro T hT g
    have g0 := glit_ls h0 T hT g
    have u0 := (glit_suffix h0).trans hT
    have g1 := sSeparate_ls h1 T u0 g0
    have u1 := (sSeparate_suffix h1).trans u0
    have g2 := glit_ls h2 T u1 g1
    exact g2

end

end

end L4YAML.Proofs.Serialization.TraceOf
