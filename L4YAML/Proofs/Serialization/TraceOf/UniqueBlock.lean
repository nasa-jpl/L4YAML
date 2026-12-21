/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

/-!
# Trace uniqueness over the BLOCK fragment, part 1: block scalars

Capstone chain: Blueprint 7.7 `parse_iff_grammar` ← `IffGap.verdict` ← one trace per
accepted input ← block span determinism ← this file.

A block scalar's span is not unique: its last break, its trailing blank lines and its
trailing comments are the scalar's or the enclosing production's, and its content indent
`n + m` is any `m` the lines admit.  What is unique is where the scalar ends *up to
separators*, under the block follow: the next thing after it is the end of input or sits
at a column below the node's indent `n` (`BStopAt n (skipSep m)`).

`BlockEnd n s e` is that end as a relation on positions: from `s`, skip separators; stop
there if that is the end of input or a column below `n`; otherwise drop the rest of the
line and go on.  `literalContent_end` shows every `[173]` content at an indent `k ≥ n`
whose end has the block follow ends at `BlockEnd n`, and `blockEnd_det` that the relation
is a function.  `[171]`'s line end (`GNot SNbChar`, item 789) is what makes a text line a
whole line here.

The follow has no document-marker clause yet: at `n = 0` it is the end of input only.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan

/-! ## The block follow and the canonical end -/

/-- The rest of the line, through its first break character; the column is kept at the end
of input. -/
def dropLine : List Char → Nat → SurfPos
  | [], col => ⟨[], col⟩
  | c :: cs, col => if c = '\n' ∨ c = '\r' then ⟨cs, 0⟩ else dropLine cs (col + 1)

/-- What may sit after a block node of indent `n`, once separators are skipped: the end of
input, or a column below `n`. -/
def BStopAt (n : Nat) (q : SurfPos) : Prop := q.chars = [] ∨ q.col < n

instance (n : Nat) (q : SurfPos) : Decidable (BStopAt n q) := by unfold BStopAt; infer_instance

/-- The canonical end of block content under indent `n`. -/
inductive BlockEnd (n : Nat) : SurfPos → SurfPos → Prop where
  | stop (s : SurfPos) : BStopAt n (skipSep s) → BlockEnd n s (skipSep s)
  | line (s e : SurfPos) : ¬ BStopAt n (skipSep s) →
      BlockEnd n (dropLine (skipSep s).chars (skipSep s).col) e → BlockEnd n s e

lemma blockEnd_det {n : Nat} {s e₁ e₂ : SurfPos} (h₁ : BlockEnd n s e₁) (h₂ : BlockEnd n s e₂) :
    e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | stop s hs =>
    cases h₂ with
    | stop => rfl
    | line _ _ hn => exact absurd hs hn
  | line s e hn _ ih =>
    cases h₂ with
    | stop _ hs => exact absurd hs hn
    | line _ _ _ h => exact ih h

/-- `BlockEnd` reads its start through `skipSep` only. -/
lemma blockEnd_congr {n : Nat} {x y e : SurfPos} (hxy : skipSep x = skipSep y)
    (h : BlockEnd n y e) : BlockEnd n x e := by
  cases h with
  | stop _ hs => rw [← hxy] at hs ⊢; exact .stop x hs
  | line _ _ hn h => rw [← hxy] at hn h; exact .line x e hn h

/-! ## A text line is a whole line -/

/-- The end of a line: the end of input or a break character. -/
def LineEnd (z : SurfPos) : Prop :=
  match z.chars with
  | [] => True
  | b :: _ => b = '\n' ∨ b = '\r'

lemma nbChar_not_break {c : Char} (h : isNbChar c) : ¬ (c = '\n' ∨ c = '\r') :=
  not_break_iff.mp h.1

lemma skip_lineEnd {z : SurfPos} (h : LineEnd z) (b : Bool) :
    skip b z.chars z.col = skipSep z := by
  obtain ⟨chars, col⟩ := z
  cases chars with
  | nil => cases b <;> rfl
  | cons c cs =>
    simp only [LineEnd] at h
    rcases h with rfl | rfl <;> cases b <;> simp [skipSep, skip]

lemma dropLine_lineEnd {n : Nat} {z e : SurfPos} (h : LineEnd z) (he : BlockEnd n z e) :
    BlockEnd n (dropLine z.chars z.col) e := by
  obtain ⟨chars, col⟩ := z
  cases chars with
  | nil => exact he
  | cons c cs =>
    simp only [LineEnd] at h
    simp only [dropLine, h, ite_true]
    refine blockEnd_congr ?_ he
    rcases h with rfl | rfl <;> simp [skipSep, skip]

/-- Over a run of non-break characters the separator skip either runs through, or stops
inside at a column not before the run's start, with the run's end as its line's end. -/
lemma skip_run {a z : SurfPos} (h : GStar SNbChar a z) (b : Bool) :
    (∃ b', skip b a.chars a.col = skip b' z.chars z.col) ∨
    (∃ q, skip b a.chars a.col = q ∧ q.chars ≠ [] ∧ a.col ≤ q.col ∧
      dropLine q.chars q.col = dropLine z.chars z.col) := by
  induction h generalizing b with
  | nil => exact Or.inl ⟨b, rfl⟩
  | cons s₁ s₂ s₃ hc _ ih =>
    cases hc with
    | mk c rest col hp =>
      have hnb := nbChar_not_break hp
      cases b with
      | true =>
        rcases ih true with ⟨b', e⟩ | ⟨q, e, h1, h2, h3⟩
        · exact Or.inl ⟨b', by simpa [skip, hnb] using e⟩
        · exact Or.inr ⟨q, by simpa [skip, hnb] using e, h1, by simp at h2 ⊢; omega, h3⟩
      | false =>
        by_cases hw : c = ' ' ∨ c = '\t'
        · rcases ih false with ⟨b', e⟩ | ⟨q, e, h1, h2, h3⟩
          · exact Or.inl ⟨b', by simpa [skip, hw] using e⟩
          · exact Or.inr ⟨q, by simpa [skip, hw] using e, h1, by simp at h2 ⊢; omega, h3⟩
        · by_cases hh : c = '#'
          · rcases ih true with ⟨b', e⟩ | ⟨q, e, h1, h2, h3⟩
            · exact Or.inl ⟨b', by simpa [skip, hw, hnb, hh] using e⟩
            · exact Or.inr ⟨q, by simpa [skip, hw, hnb, hh] using e, h1,
                by simp at h2 ⊢; omega, h3⟩
          · refine Or.inr ⟨⟨c :: rest, col⟩, by simp [skip, hw, hnb, hh], by simp, Nat.le_refl _, ?_⟩
            have : ∀ {a z : SurfPos}, GStar SNbChar a z →
                dropLine a.chars a.col = dropLine z.chars z.col := by
              intro a z h
              induction h with
              | nil => rfl
              | cons _ _ _ hc _ ih =>
                cases hc with
                | mk c rest col hp => simpa [dropLine, nbChar_not_break hp] using ih
            simpa [dropLine, hnb] using this ‹GStar SNbChar ⟨rest, col + 1⟩ s₃›

lemma sindent_col {k : Nat} {a m : SurfPos} (h : SIndent k a m) : m.col = a.col + k := by
  induction h with
  | zero => rfl
  | succ n rest col s' _ ih => simp only at ih ⊢; omega

lemma gstar_nb_col {a z : SurfPos} (h : GStar SNbChar a z) : a.col ≤ z.col := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ hc _ ih => cases hc; simp only at ih ⊢; omega

/-- A run of `nb-char`s from a column at or above `n`, ending at a line end, is passed
whole by `BlockEnd n`. -/
lemma blockEnd_run {n : Nat} {a z e : SurfPos} (h : GStar SNbChar a z) (hcol : n ≤ a.col)
    (hz : LineEnd z) (he : BlockEnd n z e) : BlockEnd n a e := by
  rcases skip_run h false with ⟨b', e'⟩ | ⟨q, e', h1, h2, h3⟩
  · exact blockEnd_congr (e'.trans (skip_lineEnd hz b')) he
  · have hq : skipSep a = q := e'
    refine .line a e ?_ ?_
    · rw [hq]; rintro (h | h)
      · exact h1 h
      · omega
    · rw [hq, h3]; exact dropLine_lineEnd hz he

/-- The end of a `[171]` text line at indent `k`: past column `k`, at no `nb-char`. -/
lemma text_end {k : Nat} {x z : SurfPos} (h : SLNbLiteralText k x z) :
    k < z.col ∧ GNot SNbChar z := by
  cases h with
  | mk =>
    cases ‹GSeq (SIndent k) (GPlus SNbChar) _ z› with
    | mk =>
      cases ‹GPlus SNbChar _ z› with
      | mk =>
        have h1 := sindent_col ‹SIndent k _ _›
        have h2 := gstar_nb_col ‹GStar SNbChar _ z›
        cases ‹SNbChar _ _›
        simp only at h1 h2
        exact ⟨by omega, ‹GNot SNbChar z›⟩

/-- Under the block follow a text line ends its line. -/
lemma text_lineEnd {n k : Nat} {x z : SurfPos} (hk : n ≤ k) (h : SLNbLiteralText k x z)
    (hst : BStopAt n (skipSep z)) : LineEnd z := by
  obtain ⟨hcol, hstop⟩ := text_end h
  obtain ⟨chars, col⟩ := z
  cases chars with
  | nil => trivial
  | cons c cs =>
    simp only [LineEnd]
    by_cases hb : c = '\n' ∨ c = '\r'
    · exact hb
    exfalso
    have hnn : ¬ isNbChar c := fun hp => hstop _ (GChar.mk c cs col hp)
    have hsep : SepStop ⟨c :: cs, col⟩ := by
      refine ⟨?_, hb, ?_⟩
      · rintro (rfl | rfl) <;> exact hnn (by unfold isNbChar; decide)
      · rintro rfl; exact hnn (by unfold isNbChar; decide)
    rw [skipSep_stop hsep] at hst
    rcases hst with h | h
    · simp at h
    · simp only at h hcol; omega

lemma text_back {n k : Nat} {x z e : SurfPos} (hk : n ≤ k) (h : SLNbLiteralText k x z)
    (hz : LineEnd z) (he : BlockEnd n z e) : BlockEnd n x e := by
  cases h with
  | mk =>
    cases ‹GSeq (SIndent k) (GPlus SNbChar) _ z› with
    | mk =>
      cases ‹GPlus SNbChar _ z› with
      | mk =>
        have hcol := sindent_col ‹SIndent k _ _›
        refine blockEnd_congr ((skipSep_ws.gstar_slEmpty ‹GStar (SLEmpty k .blockIn) x _›).trans
          (sindent_skip ‹SIndent k _ _›)) ?_
        exact blockEnd_run (.cons _ _ _ ‹SNbChar _ _› ‹GStar SNbChar _ z›) (by omega) hz he

lemma sbbreak_lineEnd {z y : SurfPos} (h : SBBreak z y) : LineEnd z := by
  cases h <;> simp [LineEnd]

lemma nexts_back {n k : Nat} {z s₁ e : SurfPos} (hk : n ≤ k)
    (h : GStar (SBNbLiteralNext k) z s₁) (hz : LineEnd s₁) (he : BlockEnd n s₁ e) :
    LineEnd z ∧ BlockEnd n z e := by
  induction h with
  | nil => exact ⟨hz, he⟩
  | cons _ _ _ hn _ ih =>
    obtain ⟨hz', he'⟩ := ih hz he
    cases hn with
    | mk =>
      exact ⟨sbbreak_lineEnd ‹SBBreak _ _›, blockEnd_congr (sbbreak_skip ‹SBBreak _ _›)
        (text_back hk ‹SLNbLiteralText k _ _› hz' he')⟩

/-- The text part of `[173]` ends at the end of a text line. -/
lemma texts_last {k : Nat} {s s₁ : SurfPos}
    (h : GSeq (SLNbLiteralText k) (GStar (SBNbLiteralNext k)) s s₁) :
    ∃ x, SLNbLiteralText k x s₁ := by
  obtain ⟨z, ht, hn⟩ : ∃ z, SLNbLiteralText k s z ∧ GStar (SBNbLiteralNext k) z s₁ := by
    cases h with
    | mk => exact ⟨_, ‹_›, ‹_›⟩
  clear h
  induction hn generalizing s with
  | nil => exact ⟨_, ht⟩
  | cons _ _ _ hn _ ih =>
    cases hn with
    | mk => exact ih ‹SLNbLiteralText k _ _›

/-! ## `[173]` and the block scalars -/

lemma trailComments_skip {k : Nat} {a m : SurfPos} (h : SLTrailComments k a m) :
    skipSep a = skipSep m := by
  cases h with
  | mk =>
    obtain ⟨_, _, hi⟩ := ‹SIndentLt k a _›
    exact (sindent_skip hi).trans ((optText_comment_skip (.some _ _ ‹SCNbCommentText _ _›)
      ‹SBComment _ _›).trans (gstar_slComment_skip ‹GStar SLComment _ m›))

/-- Every `[173]` content at an indent `k ≥ n` whose end has the block follow of `n` ends,
up to separators, at the canonical end. -/
lemma literalContent_end {n k : Nat} {s m : SurfPos} (hk : n ≤ k) (h : SLLiteralContent k s m)
    (hst : BStopAt n (skipSep m)) : BlockEnd n s (skipSep m) := by
  cases h with
  | mk s₁ s₂ s₃ s₄ =>
    have htext := ‹GOpt (GSeq (SLNbLiteralText k) (GStar (SBNbLiteralNext k))) s s₁›
    have hbrk := ‹GOpt SBBreak s₁ s₂›
    have hemp := ‹GStar (SLEmpty k .blockIn) s₂ s₃›
    have htrail := ‹GOpt (SLTrailComments k) s₃ s₄›
    have hind := ‹GOpt (fun a b => SIndentLe k a b ∧ b.chars = []) s₄ m›
    have e1 : skipSep s₁ = skipSep s₂ := by
      cases hbrk with
      | none => rfl
      | some => exact sbbreak_skip ‹SBBreak _ _›
    have e2 : skipSep s₂ = skipSep s₃ := skipSep_ws.gstar_slEmpty hemp
    have e3 : skipSep s₃ = skipSep s₄ := by
      cases htrail with
      | none => rfl
      | some => exact trailComments_skip ‹SLTrailComments k _ _›
    have e4 : skipSep s₄ = skipSep m := by
      cases hind with
      | none => rfl
      | some => obtain ⟨⟨_, _, hi⟩, -⟩ := ‹SIndentLe k s₄ m ∧ m.chars = []›; exact sindent_skip hi
    have etail : skipSep s₁ = skipSep m := e1.trans (e2.trans (e3.trans e4))
    have hend : BlockEnd n s₁ (skipSep m) := by
      have := BlockEnd.stop (n := n) s₁ (by rw [etail]; exact hst)
      rwa [etail] at this
    cases htext with
    | none => exact hend
    | some =>
      have hseq := ‹GSeq (SLNbLiteralText k) (GStar (SBNbLiteralNext k)) s s₁›
      obtain ⟨x, hx⟩ := texts_last hseq
      have hz : LineEnd s₁ := text_lineEnd hk hx (by rw [etail]; exact hst)
      cases hseq with
      | mk =>
        obtain ⟨hz', he'⟩ := nexts_back hk ‹GStar (SBNbLiteralNext k) _ s₁› hz hend
        exact text_back hk ‹SLNbLiteralText k s _› hz' he'

/-- Two `[173]` contents from separator-equal starts, at any two indents at or above `n`,
end together up to separators under the block follow of `n`. -/
lemma literalContent_det {n k₁ k₂ : Nat} {s₁ s₂ m₁ m₂ : SurfPos} (hs : skipSep s₁ = skipSep s₂)
    (hk₁ : n ≤ k₁) (hk₂ : n ≤ k₂) (h₁ : SLLiteralContent k₁ s₁ m₁) (h₂ : SLLiteralContent k₂ s₂ m₂)
    (f₁ : BStopAt n (skipSep m₁)) (f₂ : BStopAt n (skipSep m₂)) : skipSep m₁ = skipSep m₂ :=
  blockEnd_det (literalContent_end hk₁ h₁ f₁) (blockEnd_congr hs (literalContent_end hk₂ h₂ f₂))

/-! ## The header, and `[170]` / `[174]` -/

/-- A block-header indicator character. -/
def IndChar (c : Char) : Prop := c = '-' ∨ c = '+' ∨ ('1' ≤ c ∧ c ≤ '9')

lemma indentInd_run {a i : SurfPos} (h : SCIndentationIndicator a i) :
    GStar (GChar IndChar) a i := by
  cases h with
  | empty => exact .nil _
  | digit => exact .cons _ _ _ (gchar_mono (fun _ h => Or.inr (Or.inr h)) ‹_›) (.nil _)

lemma chompInd_run {a i : SurfPos} (h : SCChompingIndicator a i) : GStar (GChar IndChar) a i := by
  cases h with
  | empty => exact .nil _
  | strip => cases ‹GLit '-' a i›; exact .cons _ _ _ (.mk _ _ _ (Or.inl rfl)) (.nil _)
  | keep => cases ‹GLit '+' a i›; exact .cons _ _ _ (.mk _ _ _ (Or.inr (Or.inl rfl))) (.nil _)

lemma sepHead_not_ind {i : SurfPos} (h : SepHead i) : GNot (GChar IndChar) i := by
  refine gnot_of_head fun c rest col e hc => ?_
  subst e
  simp only [SepHead] at h
  rcases h with rfl | rfl | rfl | rfl | ⟨rfl, -⟩ <;> revert hc <;> unfold IndChar <;> decide

/-- A block header ends, up to separators, at one place. -/
lemma header_det {a s₁ s₂ : SurfPos} (h₁ : SCBBlockHeader a s₁) (h₂ : SCBBlockHeader a s₂) :
    skipSep s₁ = skipSep s₂ := by
  have key : ∀ {s}, SCBBlockHeader a s →
      ∃ i, GStar (GChar IndChar) a i ∧ GNot (GChar IndChar) i ∧ skipSep i = skipSep s := by
    intro s h
    cases h with
    | mk =>
      refine ⟨_, ?_, sepHead_not_ind (ssbComment_head ‹SSBComment _ s›),
        ssbComment_skip ‹SSBComment _ s›⟩
      cases ‹GAlt _ _ a _› with
      | left =>
        cases ‹GSeq SCIndentationIndicator SCChompingIndicator a _› with
        | mk => exact gstar_append (indentInd_run ‹_›) (chompInd_run ‹_›)
      | right =>
        cases ‹GSeq SCChompingIndicator SCIndentationIndicator a _› with
        | mk => exact gstar_append (chompInd_run ‹_›) (indentInd_run ‹_›)
  obtain ⟨i₁, r₁, n₁, e₁⟩ := key h₁
  obtain ⟨i₂, r₂, n₂, e₂⟩ := key h₂
  cases run_det (fun _ h => h) r₁ n₁ r₂ n₂
  exact e₁.symm.trans e₂

/-- `[170]`: two literal scalars from one position end together up to separators, under
the block follow of the node's indent. -/
lemma literal_det {n : Nat} {a m₁ m₂ : SurfPos} (h₁ : SCLLiteral n a m₁) (h₂ : SCLLiteral n a m₂)
    (f₁ : BStopAt n (skipSep m₁)) (f₂ : BStopAt n (skipSep m₂)) : skipSep m₁ = skipSep m₂ := by
  cases h₁ with
  | mk =>
    rename_i hh₁ hc₁
    cases h₂ with
    | mk =>
      rename_i hh₂ hc₂
      exact literalContent_det (header_det hh₁ hh₂) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        hc₁ hc₂ f₁ f₂

/-- `[174]`: the same for folded scalars. -/
lemma folded_det {n : Nat} {a m₁ m₂ : SurfPos} (h₁ : SCLFolded n a m₁) (h₂ : SCLFolded n a m₂)
    (f₁ : BStopAt n (skipSep m₁)) (f₂ : BStopAt n (skipSep m₂)) : skipSep m₁ = skipSep m₂ := by
  cases h₁ with
  | mk =>
    rename_i hh₁ hc₁
    cases h₂ with
    | mk =>
      rename_i hh₂ hc₂
      exact literalContent_det (header_det hh₁ hh₂) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        hc₁ hc₂ f₁ f₂

/-- The block node's scalar arm: a literal or folded scalar from one position ends at one
place up to separators (the indicator tells the two apart). -/
lemma blockScalar_det {n : Nat} {a m₁ m₂ : SurfPos}
    (h₁ : SCLLiteral n a m₁ ∨ SCLFolded n a m₁) (h₂ : SCLLiteral n a m₂ ∨ SCLFolded n a m₂)
    (f₁ : BStopAt n (skipSep m₁)) (f₂ : BStopAt n (skipSep m₂)) : skipSep m₁ = skipSep m₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact literal_det h₁ h₂ f₁ f₂
  · cases h₁; cases h₂
  · cases h₁; cases h₂
  · exact folded_det h₁ h₂ f₁ f₂

/-! ## Plain scalars under the block follow -/

/-- The block follow of a plain scalar: its trailing comments, then the block stop. -/
def PlainFollow (n : Nat) (m : SurfPos) : Prop := ∃ t, SSLComments m t ∧ BStopAt n (skipSep t)

lemma whites_col {a b : SurfPos} (h : GStar SSWhite a b) : a.col ≤ b.col := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons => rename_i hc _ ih; cases hc <;> simp at ih ⊢ <;> omega

lemma sepInLine_col {a b : SurfPos} (h : GOpt SSeparateInLine a b) : a.col ≤ b.col := by
  cases h with
  | none => exact Nat.le_refl _
  | some =>
    cases ‹SSeparateInLine a b› with
    | whites =>
      cases ‹GPlus SSWhite a b› with
      | mk => have := whites_col ‹GStar SSWhite _ b›; cases ‹SSWhite a _› <;> simp at this ⊢ <;> omega
    | startOfLine => exact Nat.le_refl _

lemma flowLinePrefix_col {n : Nat} {d e : SurfPos} (h : SFlowLinePrefix n d e) : n ≤ e.col := by
  cases h with
  | mk => have := sindent_col ‹SIndent n d _›; have := sepInLine_col ‹GOpt SSeparateInLine _ e›; omega

lemma plainChar_col {c : YamlContext} {u z : SurfPos} (h : SNsPlainChar c u z) : z.col = u.col + 1 := by
  obtain ⟨p, rest, col, rfl, rfl, -⟩ := plainChar_pos h; rfl

lemma pstep_ge {n : Nat} {c : YamlContext} {x z : SurfPos} (h : PStep n c x z) (hx : n ≤ x.col) :
    n ≤ z.col := by
  cases h with
  | entry he =>
    cases he with
    | mk => have := whites_col ‹GStar SSWhite x _›; have := plainChar_col ‹SNsPlainChar c _ z›; omega
    | hash => cases ‹GLit '#' x z›; simp at hx ⊢; omega
  | line _ _ _ hp hch => have := flowLinePrefix_col hp; have := plainChar_col hch; omega

lemma steps_ge {n : Nat} {c : YamlContext} {a m : SurfPos} (h : GStar (PStep n c) a m)
    (ha : n ≤ a.col) : n ≤ m.col := by
  induction h with
  | nil => exact ha
  | cons => rename_i hc _ ih; exact ih (pstep_ge hc ha)

/-- No plain-scalar step is possible at a position with the block follow. -/
lemma pstep_bstop {n : Nat} {c : YamlContext} {m z : SurfPos} (hcol : 1 ≤ m.col) (hn : n ≤ m.col)
    (hs : PStep n c m z) (hf : PlainFollow n m) : False := by
  obtain ⟨t, hcom, hb⟩ := hf
  rw [← sslComments_skip hcom] at hb
  have key : ∀ {e z}, skipSep m = skipSep e → n ≤ e.col → SNsPlainChar c e z → False := by
    intro e z he hge hch
    obtain ⟨p, rest, col, rfl, -, h1, h2, h3⟩ := plainChar_pos hch
    have hstop : SepStop ⟨p :: rest, col⟩ := ⟨h1, h2, h3⟩
    rw [he, skipSep_stop hstop] at hb
    rcases hb with hb | hb
    · simp at hb
    · simp at hb hge; omega
  cases hs with
  | entry he =>
    cases he with
    | mk =>
      have := whites_col ‹GStar SSWhite m _›
      exact key (skipSep_ws.gstar_sswhite ‹GStar SSWhite m _›) (by omega) ‹SNsPlainChar c _ _›
    | hash =>
      cases ‹GLit '#' m z›
      rcases sslComments_shape' hcom with ⟨-, h0⟩ | hh
      · simp at h0 hcol; omega
      · simp [SepHead] at hh; simp at hcol; omega
  | line hw hbr hl' hp hch =>
    exact key ((skipSep_ws.gstar_sswhite hw).trans ((skipSep_ws.sbbreak hbr).trans
      ((skipSep_ws.gstar_slEmpty hl').trans (skipSep_ws.flowLinePrefix hp)))) (flowLinePrefix_col hp) hch

/-- Span determinism of a plain scalar under the block follow, from a start at column `≥ n`. -/
lemma plain_det_block {n : Nat} {c : YamlContext} {a m₁ m₂ : SurfPos} (ha : n ≤ a.col)
    (h₁ : SNsPlain n c a m₁) (h₂ : SNsPlain n c a m₂) (f₁ : PlainFollow n m₁)
    (f₂ : PlainFollow n m₂) : m₁ = m₂ := by
  have c₁ := plain_col h₁
  have c₂ := plain_col h₂
  obtain ⟨a₁, hf₁, hs₁⟩ := plain_steps h₁
  obtain ⟨a₂, hf₂, hs₂⟩ := plain_steps h₂
  cases first_det hf₁ hf₂
  have ha₁ : n ≤ a₁.col := by cases hf₁ <;> simp at ha ⊢ <;> omega
  exact star_det (S := PStep n c) (fun _ _ _ h h' => pstep_det h h') hs₁
    (fun _ hs => pstep_bstop c₁ (steps_ge hs₁ ha₁) hs f₁) hs₂
    (fun _ hs => pstep_bstop c₂ (steps_ge hs₂ ha₁) hs f₂)

/-! ## A flow node in block context

`[196]`'s flow node ends where the block follow says, not at a flow indicator: `UniqueFlow`'s
`Follow` (`,` `]` `}` `:`) is not available, so the node, its content and its properties are
taken again under `PlainFollow`. -/

lemma sep_ge {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SSeparate n c a m) (ha : n ≤ a.col) :
    n ≤ m.col := by
  have inl : ∀ {a m : SurfPos}, SSeparateInLine a m → n ≤ a.col → n ≤ m.col := fun h ha =>
    Nat.le_trans ha (sepInLine_col (GOpt.some _ _ h))
  cases c <;> simp only [SSeparate] at h
  all_goals first
    | exact inl h ha
    | (cases h with
       | commented => exact flowLinePrefix_col ‹SFlowLinePrefix n _ _›
       | inline => exact inl ‹SSeparateInLine _ _› ha)

lemma follow_sepHead {n : Nat} {m : SurfPos} (f : PlainFollow n m) (hcol : 1 ≤ m.col) : SepHead m := by
  obtain ⟨t, hc, -⟩ := f
  rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
  · omega
  · exact hh

lemma follow_skip {n : Nat} {m : SurfPos} (f : PlainFollow n m) : BStopAt n (skipSep m) := by
  obtain ⟨t, hc, hb⟩ := f
  rwa [sslComments_skip hc]

lemma follow_notQuote {n : Nat} {m : SurfPos} (f : PlainFollow n m) (hcol : 1 ≤ m.col) : NotQuote m := by
  intro rest col e
  have := follow_sepHead f hcol
  rw [e] at this
  simp [SepHead] at this

lemma sq_col {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SCSingleQuoted n c a m) : 1 ≤ m.col := by
  cases h with
  | mk => cases ‹GLit '\'' _ m›; simp

lemma bstop_absurd {n : Nat} {v : SurfPos} (hb : BStopAt n v) (hne : v.chars ≠ []) (hc : n ≤ v.col) :
    False := by
  rcases hb with h | h
  · exact hne h
  · omega

lemma anchor_ne {a m : SurfPos} (h : SCNsAnchorProperty a m) : a.chars ≠ [] := by
  obtain ⟨r, c, rfl⟩ := anchor_head h; simp

lemma tag_ne {a m : SurfPos} (h : SCNsTagProperty a m) : a.chars ≠ [] := by
  obtain ⟨r, c, rfl⟩ := tag_head h; simp

lemma contentHead_ne {c : YamlContext} {a : SurfPos} (h : ContentHead c a) : a.chars ≠ [] := by
  intro e; simp [ContentHead, e] at h

/-- What pins a `c-ns-properties` span in block context: no longer tag, and behind the separators
either no property or the block follow. -/
def PropStop (n : Nat) (m : SurfPos) : Prop :=
  TagStop m ∧ (NotProp (skipSep m) ∨ BStopAt n (skipSep m))

lemma props_ge {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hs : n ≤ s.col)
    (h : TCNsProperties n c s m ev) : n ≤ m.col := by
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    cases ho with
    | none => have := tag_col ht.1; omega
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsAnchorProperty _ _ _› with
      | mk _ _ _ _ _ hsep ha =>
        have := anchor_col ha.1
        have := sep_ge hsep.1 (by have := tag_col ht.1; omega)
        omega
  | anchorFirst _ _ _ _ _ ha ho =>
    cases ho with
    | none => have := anchor_col ha.1; omega
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsTagProperty _ _ _› with
      | mk _ _ _ _ _ hsep ht =>
        have := tag_col ht.1
        have := sep_ge hsep.1 (by have := anchor_col ha.1; omega)
        omega

/-- Span and trace determinism of `c-ns-properties` from a column `≥ n` under `PropStop`. -/
lemma props_det_block {n : Nat} {c : YamlContext} {s m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (hs : n ≤ s.col) (h₁ : TCNsProperties n c s m₁ ev₁) (h₂ : TCNsProperties n c s m₂ ev₂)
    (p₁ : PropStop n m₁) (p₂ : PropStop n m₂) : m₁ = m₂ ∧ ev₁ = ev₂ := by
  have key : ∀ {u : SurfPos}, n ≤ u.col → SSeparate n c u (skipSep u) → (skipSep u).chars ≠ [] →
      (NotProp (skipSep u) → False) → (NotProp (skipSep u) ∨ BStopAt n (skipSep u)) → False := by
    intro u hu hsep hne hnp hp
    rcases hp with hp | hp
    · exact hnp hp
    · exact bstop_absurd hp hne (sep_ge hsep hu)
  have tend : ∀ {u m : SurfPos} {e : List Event}, SCNsTagProperty s u →
      TOpt (TSeq (Lift (SSeparate n c)) TCNsAnchorProperty) u m e → TagStop m →
      TagStop u ∧ ((u = m ∧ e = []) ∨
        ∃ v, SSeparate n c u v ∧ SCNsAnchorProperty v m ∧ e = anchorEvents (span v m) ∧
          v = skipSep u ∧ SepHead u) := by
    intro u m e ht ho pm
    cases ho with
    | none => exact ⟨pm, Or.inl ⟨rfl, rfl⟩⟩
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsAnchorProperty u m e› with
      | mk _ v _ _ _ hs' ha =>
        have hh := sep_sepHead hs'.1 (by have := tag_col ht; omega)
        refine ⟨sepHead_tagStop hh, Or.inr ⟨v, hs'.1, ha.1, ?_, sep_det hs'.1 (anchor_sepStop ha.1), hh⟩⟩
        rw [ha.2, hs'.2]; rfl
  cases h₁ with
  | tagFirst _ u₁ _ _ e₁ ht₁ ho₁ =>
    cases h₂ with
    | tagFirst _ u₂ _ _ e₂ ht₂ ho₂ =>
      obtain ⟨ts₁, r₁⟩ := tend ht₁.1 ho₁ p₁.1
      obtain ⟨ts₂, r₂⟩ := tend ht₂.1 ho₂ p₂.1
      cases tag_det ht₁.1 ht₂.1 ts₁ ts₂
      have hu : n ≤ u₁.col := by have := tag_col ht₁.1; omega
      rcases r₁ with ⟨rfl, rfl⟩ | ⟨v₁, hs₁, ha₁, rfl, rfl, -⟩
      · rcases r₂ with ⟨rfl, rfl⟩ | ⟨v₂, hs₂, ha₂, rfl, rfl, -⟩
        · exact ⟨rfl, by rw [ht₁.2, ht₂.2]⟩
        · exact (key hu hs₂ (anchor_ne ha₂) (anchor_notProp ha₂) p₁.2).elim
      · rcases r₂ with ⟨rfl, rfl⟩ | ⟨v₂, hs₂, ha₂, rfl, rfl, -⟩
        · exact (key hu hs₁ (anchor_ne ha₁) (anchor_notProp ha₁) p₂.2).elim
        · cases anchor_det ha₁ ha₂
          exact ⟨rfl, by rw [ht₁.2, ht₂.2]⟩
    | anchorFirst _ _ _ _ _ ha₂ _ =>
      exfalso
      obtain ⟨r₁, c₁, e₁⟩ := tag_head ht₁.1
      obtain ⟨r₂, c₂, e₂⟩ := anchor_head ha₂.1
      rw [e₁] at e₂; cases e₂
  | anchorFirst _ u₁ _ _ e₁ ha₁ ho₁ =>
    cases h₂ with
    | tagFirst _ _ _ _ _ ht₂ _ =>
      exfalso
      obtain ⟨r₁, c₁, e₁⟩ := anchor_head ha₁.1
      obtain ⟨r₂, c₂, e₂⟩ := tag_head ht₂.1
      rw [e₁] at e₂; cases e₂
    | anchorFirst _ u₂ _ _ e₂ ha₂ ho₂ =>
      cases anchor_det ha₁.1 ha₂.1
      have hu : n ≤ u₁.col := by have := anchor_col ha₁.1; omega
      rcases anchorOpt_end ha₁.1 ho₁ with ⟨rfl, rfl⟩ | ⟨v₁, hs₁, ht₁, rfl, rfl, -⟩
      · rcases anchorOpt_end ha₂.1 ho₂ with ⟨rfl, rfl⟩ | ⟨v₂, hs₂, ht₂, rfl, rfl, -⟩
        · exact ⟨rfl, by rw [ha₁.2, ha₂.2]⟩
        · exact (key hu hs₂ (tag_ne ht₂) (tag_notProp ht₂) p₁.2).elim
      · rcases anchorOpt_end ha₂.1 ho₂ with ⟨rfl, rfl⟩ | ⟨v₂, hs₂, ht₂, rfl, rfl, -⟩
        · exact (key hu hs₁ (tag_ne ht₁) (tag_notProp ht₁) p₂.2).elim
        · cases tag_det ht₁ ht₂ p₁.1 p₂.1
          exact ⟨rfl, by rw [ha₁.2, ha₂.2]⟩

/-! ## A flow node in front of a key's `:` -/

/-- A `:` followed by a blank, a break or the end: the value indicator of a `?` key. -/
def colonAt (q : SurfPos) : Bool :=
  match q.chars with
  | ':' :: r => r.head?.all fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r'
  | _ => false

/-- The follow of an implicit key: optional white space, then a `:` in front of a blank. -/
def KeyFollow (m : SurfPos) : Prop := ∃ t, GOpt SSeparateInLine m t ∧ colonAt t = true

/-- What may follow a flow node read by a block rule: the block follow, or a key's `:`. -/
def FlowEnd (n : Nat) (m : SurfPos) : Prop := PlainFollow n m ∨ KeyFollow m

lemma colonAt_shape {t : SurfPos} (h : colonAt t = true) :
    ∃ r col, t = ⟨':' :: r, col⟩ ∧ ∀ nx r', r = nx :: r' → nx = ' ' ∨ nx = '\n' ∨ nx = '\t' ∨ nx = '\r' := by
  obtain ⟨chars, col⟩ := t
  unfold colonAt at h
  split at h
  · rename_i r heq
    simp only at heq
    subst heq
    refine ⟨r, col, rfl, ?_⟩
    rintro nx r' rfl
    simp at h
    rcases h with ((h | h) | h) | h <;> simp [h]
  · simp at h

lemma keyFollow_skip {m : SurfPos} (k : KeyFollow m) : colonAt (skipSep m) = true := by
  obtain ⟨t, ho, hc⟩ := k
  obtain ⟨r, col, rfl, -⟩ := colonAt_shape hc
  have e : skipSep m = ⟨':' :: r, col⟩ := by
    cases ho with
    | none => exact skipSep_stop (by simp [SepStop])
    | some _ h => rw [sepInLine_skip h]; exact skipSep_stop (by simp [SepStop])
  rw [e]; exact hc

lemma keyFollow_head {m : SurfPos} (k : KeyFollow m) (hcol : 1 ≤ m.col) :
    ∃ c r col, m = ⟨c :: r, col⟩ ∧ (c = ':' ∨ c = ' ' ∨ c = '\t') := by
  obtain ⟨t, ho, hc⟩ := k
  obtain ⟨r, col, rfl, -⟩ := colonAt_shape hc
  cases ho with
  | none => exact ⟨_, _, _, rfl, Or.inl rfl⟩
  | some _ h =>
    cases h with
    | whites _ _ hw =>
      cases hw with
      | mk =>
        rename_i h1 _
        cases h1
        · exact ⟨_, _, _, rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨_, _, _, rfl, Or.inr (Or.inr rfl)⟩
    | startOfLine => simp at hcol

lemma keyFollow_tagStop {m : SurfPos} (k : KeyFollow m) (hcol : 1 ≤ m.col) : TagStop m := by
  obtain ⟨c, r, col, rfl, h⟩ := keyFollow_head k hcol
  rcases h with rfl | rfl | rfl <;> simp [TagStop]

lemma keyFollow_notQuote {m : SurfPos} (k : KeyFollow m) (hcol : 1 ≤ m.col) : NotQuote m := by
  obtain ⟨c, r, col, rfl, h⟩ := keyFollow_head k hcol
  intro rest col' e
  cases e
  simp at h

lemma blank_not_safe {c : YamlContext} {nx : Char} (h : nx = ' ' ∨ nx = '\n' ∨ nx = '\t' ∨ nx = '\r')
    (hs : isNsPlainSafe c nx) : False := by
  obtain ⟨h1, h2⟩ := nsChar_facts (plainSafe_nsChar hs)
  rcases h with rfl | rfl | rfl | rfl <;> simp at h1 h2

/-- No plain-scalar step is possible in front of a key's `:`. -/
lemma pstep_keyFollow {n : Nat} {c : YamlContext} {m z : SurfPos} (hcol : 1 ≤ m.col)
    (hs : PStep n c m z) (k : KeyFollow m) : False := by
  have hk := keyFollow_skip k
  have key : ∀ {e z}, skipSep m = skipSep e → SNsPlainChar c e z → False := by
    intro e z he hch
    obtain ⟨p, rest, col, rfl, -, h1, h2, h3⟩ := plainChar_pos hch
    rw [he, skipSep_stop (s := ⟨p :: rest, col⟩) ⟨h1, h2, h3⟩] at hk
    obtain ⟨r, col', e', hb⟩ := colonAt_shape hk
    cases e'
    cases hch with
    | safe => exact absurd rfl ‹(':' : Char) ≠ ':'›
    | colonSafe => exact blank_not_safe (hb _ _ rfl) ‹isNsPlainSafe c _›
  cases hs with
  | entry he =>
    cases he with
    | mk => exact key (skipSep_ws.gstar_sswhite ‹GStar SSWhite m _›) ‹SNsPlainChar c _ _›
    | hash =>
      obtain ⟨c', r, col, rfl, h⟩ := keyFollow_head k hcol
      cases ‹GLit '#' _ z›
      simp at h
  | line hw hbr hl' hp hch =>
    exact key ((skipSep_ws.gstar_sswhite hw).trans ((skipSep_ws.sbbreak hbr).trans
      ((skipSep_ws.gstar_slEmpty hl').trans (skipSep_ws.flowLinePrefix hp)))) hch

lemma pstep_flowEnd {n : Nat} {c : YamlContext} {m z : SurfPos} (hcol : 1 ≤ m.col) (hn : n ≤ m.col)
    (hs : PStep n c m z) (f : FlowEnd n m) : False :=
  f.elim (pstep_bstop hcol hn hs) (pstep_keyFollow hcol hs)

lemma plain_det_end {n : Nat} {c : YamlContext} {a m₁ m₂ : SurfPos} (ha : n ≤ a.col)
    (h₁ : SNsPlain n c a m₁) (h₂ : SNsPlain n c a m₂) (f₁ : FlowEnd n m₁)
    (f₂ : FlowEnd n m₂) : m₁ = m₂ := by
  have c₁ := plain_col h₁
  have c₂ := plain_col h₂
  obtain ⟨a₁, hf₁, hs₁⟩ := plain_steps h₁
  obtain ⟨a₂, hf₂, hs₂⟩ := plain_steps h₂
  cases first_det hf₁ hf₂
  have ha₁ : n ≤ a₁.col := by cases hf₁ <;> simp at ha ⊢ <;> omega
  exact star_det (S := PStep n c) (fun _ _ _ h h' => pstep_det h h') hs₁
    (fun _ hs => pstep_flowEnd c₁ (steps_ge hs₁ ha₁) hs f₁) hs₂
    (fun _ hs => pstep_flowEnd c₂ (steps_ge hs₂ ha₁) hs f₂)

lemma flowEnd_notQuote {n : Nat} {m : SurfPos} (f : FlowEnd n m) (hcol : 1 ≤ m.col) : NotQuote m :=
  f.elim (fun f => follow_notQuote f hcol) (fun k => keyFollow_notQuote k hcol)

lemma propStop_content {n : Nat} {c : YamlContext} {s s₁ s₂ m : SurfPos} {ev ev' : List Event}
    (hp : TCNsProperties n c s s₁ ev) (hsep : SSeparate n c s₁ s₂) (hc : TFlowContent n c s₂ m ev') :
    PropStop n s₁ := by
  refine ⟨(props_pstop_content hp hsep (content_head hc)).1, Or.inl ?_⟩
  rw [← sep_det hsep (contentHead_sepStop (content_head hc))]
  exact contentHead_notProp (content_head hc)

lemma propStop_follow {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (hp : TCNsProperties n c s m ev) (f : PlainFollow n m) : PropStop n m :=
  ⟨sepHead_tagStop (follow_sepHead f (props_col hp)), Or.inr (follow_skip f)⟩

/-- A property run followed by a content does not also end under the block follow. -/
lemma props_content_follow {n : Nat} {c : YamlContext} {s s₁ s₂ m M : SurfPos}
    {ev ev' ev₂ : List Event} (hs : n ≤ s.col) (hp : TCNsProperties n c s s₁ ev)
    (hsep : SSeparate n c s₁ s₂) (hc : TFlowContent n c s₂ m ev')
    (hp₂ : TCNsProperties n c s M ev₂) (f : PlainFollow n M) : False := by
  obtain ⟨rfl, -⟩ := props_det_block hs hp hp₂ (propStop_content hp hsep hc) (propStop_follow hp₂ f)
  have hb := follow_skip f
  rw [← sep_det hsep (contentHead_sepStop (content_head hc))] at hb
  exact bstop_absurd hb (contentHead_ne (content_head hc)) (sep_ge hsep (props_ge hs hp))

lemma propStop_end {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (hp : TCNsProperties n c s m ev) (f : FlowEnd n m) : PropStop n m := by
  rcases f with f | k
  · exact propStop_follow hp f
  · refine ⟨keyFollow_tagStop k (props_col hp), Or.inl ?_⟩
    obtain ⟨r, col, e, -⟩ := colonAt_shape (keyFollow_skip k)
    rw [e]; simp [NotProp]

/-- A property run followed by a content does not also end in front of a key's `:`. -/
lemma props_content_end {n : Nat} {c : YamlContext} {s s₁ s₂ m M : SurfPos}
    {ev ev' ev₂ : List Event} (hs : n ≤ s.col) (hp : TCNsProperties n c s s₁ ev)
    (hsep : SSeparate n c s₁ s₂) (hc : TFlowContent n c s₂ m ev')
    (hp₂ : TCNsProperties n c s M ev₂) (f : FlowEnd n M) : False := by
  rcases f with f | k
  · exact props_content_follow hs hp hsep hc hp₂ f
  · obtain ⟨rfl, -⟩ := props_det_block hs hp hp₂ (propStop_content hp hsep hc)
      (propStop_end hp₂ (Or.inr k))
    have hk := keyFollow_skip k
    rw [← sep_det hsep (contentHead_sepStop (content_head hc))] at hk
    obtain ⟨r, col, e, hb⟩ := colonAt_shape hk
    have hh := content_head hc
    rw [e] at hh
    simp only [ContentHead] at hh
    rcases hh with ⟨-, h⟩ | ⟨-, nx, r', rfl, hsafe⟩ | h | h | h | h
    · exact h (by simp [isIndicatorProp])
    · exact blank_not_safe (hb _ _ rfl) hsafe
    all_goals simp at h

/-- Span and trace determinism of a flow content whose ends are block follows or keys' `:`. -/
lemma content_det_end {n : Nat} {c : YamlContext} {s m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (hs : n ≤ s.col) (h₁ : TFlowContent n c s m₁ ev₁) (h₂ : TFlowContent n c s m₂ ev₂)
    (f₁ : FlowEnd n m₁) (f₂ : FlowEnd n m₂) : m₁ = m₂ ∧ ev₁ = ev₂ := by
  have A := allDet n _ s (Nat.le_refl _) c
  cases h₁ with
  | plain _ _ _ _ hp₁ =>
    cases h₂ with
    | plain _ _ _ _ hp₂ => cases plain_det_end hs hp₁ hp₂ f₁ f₂; exact ⟨rfl, rfl⟩
    | flowSeq _ _ _ _ _ hx₂ =>
      exact (plain_not_lit hp₁ (seq_lit hx₂).choose_spec (by decide) (by decide)).elim
    | flowMap _ _ _ _ _ hx₂ =>
      exact (plain_not_lit hp₁ (map_lit hx₂).choose_spec (by decide) (by decide)).elim
    | singleQ _ _ _ _ hx₂ =>
      exact (plain_not_lit hp₁ (sq_lit hx₂).choose_spec (by decide) (by decide)).elim
    | doubleQ _ _ _ _ hx₂ =>
      exact (plain_not_lit hp₁ (dq_lit hx₂).choose_spec (by decide) (by decide)).elim
  | flowSeq _ _ _ _ _ hx₁ =>
    cases h₂ with
    | plain _ _ _ _ hp₂ =>
      exact (plain_not_lit hp₂ (seq_lit hx₁).choose_spec (by decide) (by decide)).elim
    | flowSeq _ _ _ _ _ hx₂ =>
      obtain ⟨rfl, rfl⟩ := A.1.2.2.2.2.1 hx₁ hx₂; exact ⟨rfl, rfl⟩
    | flowMap _ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (seq_lit hx₁).choose_spec (map_lit hx₂).choose_spec) (by decide)
    | singleQ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (seq_lit hx₁).choose_spec (sq_lit hx₂).choose_spec) (by decide)
    | doubleQ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (seq_lit hx₁).choose_spec (dq_lit hx₂).choose_spec) (by decide)
  | flowMap _ _ _ _ _ hx₁ =>
    cases h₂ with
    | plain _ _ _ _ hp₂ =>
      exact (plain_not_lit hp₂ (map_lit hx₁).choose_spec (by decide) (by decide)).elim
    | flowSeq _ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (map_lit hx₁).choose_spec (seq_lit hx₂).choose_spec) (by decide)
    | flowMap _ _ _ _ _ hx₂ =>
      obtain ⟨rfl, rfl⟩ := A.1.2.2.2.2.2 hx₁ hx₂; exact ⟨rfl, rfl⟩
    | singleQ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (map_lit hx₁).choose_spec (sq_lit hx₂).choose_spec) (by decide)
    | doubleQ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (map_lit hx₁).choose_spec (dq_lit hx₂).choose_spec) (by decide)
  | singleQ _ _ _ _ hx₁ =>
    cases h₂ with
    | plain _ _ _ _ hp₂ =>
      exact (plain_not_lit hp₂ (sq_lit hx₁).choose_spec (by decide) (by decide)).elim
    | flowSeq _ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (sq_lit hx₁).choose_spec (seq_lit hx₂).choose_spec) (by decide)
    | flowMap _ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (sq_lit hx₁).choose_spec (map_lit hx₂).choose_spec) (by decide)
    | singleQ _ _ _ _ hx₂ =>
      cases sq_det hx₁ hx₂ (flowEnd_notQuote f₁ (sq_col hx₁)) (flowEnd_notQuote f₂ (sq_col hx₂))
      exact ⟨rfl, rfl⟩
    | doubleQ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (sq_lit hx₁).choose_spec (dq_lit hx₂).choose_spec) (by decide)
  | doubleQ _ _ _ _ hx₁ =>
    cases h₂ with
    | plain _ _ _ _ hp₂ =>
      exact (plain_not_lit hp₂ (dq_lit hx₁).choose_spec (by decide) (by decide)).elim
    | flowSeq _ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (dq_lit hx₁).choose_spec (seq_lit hx₂).choose_spec) (by decide)
    | flowMap _ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (dq_lit hx₁).choose_spec (map_lit hx₂).choose_spec) (by decide)
    | singleQ _ _ _ _ hx₂ =>
      exact absurd (lit_eq (dq_lit hx₁).choose_spec (sq_lit hx₂).choose_spec) (by decide)
    | doubleQ _ _ _ _ hx₂ => cases dq_det hx₁ hx₂; exact ⟨rfl, rfl⟩

/-- Span and trace determinism of a flow node from a column `≥ n` whose ends are block follows
or keys' `:`. -/
lemma flowNode_det_end {n : Nat} {c : YamlContext} {s m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (hs : n ≤ s.col) (h₁ : TFlowNode n c s m₁ ev₁) (h₂ : TFlowNode n c s m₂ ev₂)
    (f₁ : FlowEnd n m₁) (f₂ : FlowEnd n m₂) : m₁ = m₂ ∧ ev₁ = ev₂ := by
  cases h₁ with
  | alias _ _ _ _ _ ha₁ =>
    cases h₂ with
    | alias _ _ _ _ _ ha₂ =>
      cases alias_det ha₁.1 ha₂.1
      rw [ha₁.2, ha₂.2]
      exact ⟨rfl, rfl⟩
    | content _ _ _ _ _ hc₂ => exact (alias_contentHead ha₁.1 (content_head hc₂)).elim
    | propsContent _ _ _ _ _ _ _ _ hp₂ _ _ => exact (alias_props ha₁.1 hp₂).elim
    | propsEmpty _ _ _ _ _ hp₂ => exact (alias_props ha₁.1 hp₂).elim
  | content _ _ _ _ _ hc₁ =>
    cases h₂ with
    | alias _ _ _ _ _ ha₂ => exact (alias_contentHead ha₂.1 (content_head hc₁)).elim
    | content _ _ _ _ _ hc₂ => exact content_det_end hs hc₁ hc₂ f₁ f₂
    | propsContent _ _ _ _ _ _ _ _ hp₂ _ _ => exact (contentHead_props hp₂ (content_head hc₁)).elim
    | propsEmpty _ _ _ _ _ hp₂ => exact (contentHead_props hp₂ (content_head hc₁)).elim
  | propsContent _ _ _ _ _ _ _ _ hp₁ hs₁ _ hc₁ =>
    cases h₂ with
    | alias _ _ _ _ _ ha₂ => exact (alias_props ha₂.1 hp₁).elim
    | content _ _ _ _ _ hc₂ => exact (contentHead_props hp₁ (content_head hc₂)).elim
    | propsContent _ _ _ _ _ _ _ _ hp₂ hs₂ _ hc₂ =>
      obtain ⟨rfl, rfl⟩ := props_det_block hs hp₁ hp₂ (propStop_content hp₁ hs₁ hc₁)
        (propStop_content hp₂ hs₂ hc₂)
      have e := sep_det hs₁ (contentHead_sepStop (content_head hc₁))
      rw [← sep_det hs₂ (contentHead_sepStop (content_head hc₂))] at e
      subst e
      obtain ⟨rfl, rfl⟩ := content_det_end (sep_ge hs₁ (props_ge hs hp₁)) hc₁ hc₂ f₁ f₂
      exact ⟨rfl, rfl⟩
    | propsEmpty _ _ _ _ _ hp₂ => exact (props_content_end hs hp₁ hs₁ hc₁ hp₂ f₂).elim
  | propsEmpty _ _ _ _ _ hp₁ =>
    cases h₂ with
    | alias _ _ _ _ _ ha₂ => exact (alias_props ha₂.1 hp₁).elim
    | content _ _ _ _ _ hc₂ => exact (contentHead_props hp₁ (content_head hc₂)).elim
    | propsContent _ _ _ _ _ _ _ _ hp₂ hs₂ _ hc₂ =>
      exact (props_content_end hs hp₂ hs₂ hc₂ hp₁ f₁).elim
    | propsEmpty _ _ _ _ _ hp₂ =>
      exact props_det_block hs hp₁ hp₂ (propStop_end hp₁ f₁) (propStop_end hp₂ f₂)

lemma content_col {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowContent n c s m ev) : 1 ≤ m.col := by
  cases h with
  | plain _ _ _ _ hp => exact plain_col hp
  | flowSeq _ _ _ _ _ hx => cases hx <;> cases ‹GLit ']' _ m› <;> simp
  | flowMap _ _ _ _ _ hx => cases hx <;> cases ‹GLit '}' _ m› <;> simp
  | singleQ _ _ _ _ hx => exact sq_col hx
  | doubleQ _ _ _ _ hx => cases hx with | mk => cases ‹GLit '"' _ m›; simp

lemma flowNode_col {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) : 1 ≤ m.col := by
  cases h with
  | alias _ _ _ _ _ ha =>
    obtain ⟨ha, -⟩ := ha
    cases ha with
    | mk => have := gchar_run_col (gplus_star ‹GPlus (GChar isNsAnchorChar) _ _›); simp at this; omega
  | content _ _ _ _ _ hc => exact content_col hc
  | propsContent _ _ _ _ _ _ _ _ _ _ _ hc => exact content_col hc
  | propsEmpty _ _ _ _ _ hp => exact props_col hp

/-- Span and trace determinism of a flow node from a column `≥ n` under the block follow. -/
lemma flowNode_det_block {n : Nat} {c : YamlContext} {s m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (hs : n ≤ s.col) (h₁ : TFlowNode n c s m₁ ev₁) (h₂ : TFlowNode n c s m₂ ev₂)
    (f₁ : PlainFollow n m₁) (f₂ : PlainFollow n m₂) : m₁ = m₂ ∧ ev₁ = ev₂ :=
  flowNode_det_end hs h₁ h₂ (Or.inl f₁) (Or.inl f₂)

/-! ## A key context reads no more than the flow context around it

An implicit key is a flow node read in `block-key`; `[196]` reads a flow node in `flow-out`.
Every key-context derivation is also a derivation of the wider context over the same span with
the same trace, so `UniqueFlow`'s determinism of one context compares the two readings. -/

/-- A key context and the flow context whose productions contain its own. -/
inductive KRel : YamlContext → YamlContext → Prop where
  | key : KRel .blockKey .flowOut
  | flow : KRel .flowKey .flowIn

lemma KRel.inFlow {c c' : YamlContext} (k : KRel c c') : KRel (inFlowCtx c) (inFlowCtx c') := by
  cases k <;> exact .flow

lemma sepK {n n' : Nat} {c c' : YamlContext} {a m : SurfPos} (k : KRel c c')
    (h : SSeparate n c a m) : SSeparate n' c' a m := by
  cases k <;> exact SSeparateLines.inline _ _ _ h

lemma goptK {n n' : Nat} {c c' : YamlContext} {a m : SurfPos} (k : KRel c c')
    (h : GOpt (SSeparate n c) a m) : GOpt (SSeparate n' c') a m := by
  cases h with
  | none => exact .none _
  | some => exact .some _ _ (sepK k ‹_›)

lemma propsK {n n' : Nat} {c c' : YamlContext} {s m : SurfPos} {ev : List Event} (k : KRel c c')
    (h : TCNsProperties n c s m ev) : TCNsProperties n' c' s m ev := by
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    refine .tagFirst _ _ _ _ _ ht ?_
    cases ho with
    | none => exact .none _
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsAnchorProperty _ _ _› with
      | mk _ _ _ _ _ hs ha => exact .some _ _ _ (.mk _ _ _ _ _ ⟨sepK k hs.1, hs.2⟩ ha)
  | anchorFirst _ _ _ _ _ ha ho =>
    refine .anchorFirst _ _ _ _ _ ha ?_
    cases ho with
    | none => exact .none _
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsTagProperty _ _ _› with
      | mk _ _ _ _ _ hs ht => exact .some _ _ _ (.mk _ _ _ _ _ ⟨sepK k hs.1, hs.2⟩ ht)

lemma plainFirstK {c c' : YamlContext} {a m : SurfPos} (k : KRel c c') (h : SNsPlainFirst c a m) :
    SNsPlainFirst c' a m := by
  cases k <;> exact match h with
    | .nonIndicator _ _ _ _ hs hi => .nonIndicator _ _ _ _ hs hi
    | .dashSafe _ _ _ _ hs => .dashSafe _ _ _ _ hs
    | .colonSafe _ _ _ _ hs => .colonSafe _ _ _ _ hs
    | .questionSafe _ _ _ _ hs => .questionSafe _ _ _ _ hs

lemma plainCharK {c c' : YamlContext} {a m : SurfPos} (k : KRel c c') (h : SNsPlainChar c a m) :
    SNsPlainChar c' a m := by
  cases k <;> exact match h with
    | .safe _ _ _ _ hs h1 h2 => .safe _ _ _ _ hs h1 h2
    | .colonSafe _ p _ _ _ hs => .colonSafe _ p _ _ _ hs

lemma entryK {c c' : YamlContext} {a m : SurfPos} (k : KRel c c')
    (h : SNbNsPlainInLineEntry c a m) : SNbNsPlainInLineEntry c' a m := by
  cases h with
  | mk => exact .mk _ _ _ _ ‹GStar SSWhite a _› (plainCharK k ‹_›)
  | hash => exact .hash _ _ _ ‹_›

lemma plainK {n n' : Nat} {c c' : YamlContext} {a m : SurfPos} (k : KRel c c')
    (h : SNsPlain n c a m) : SNsPlain n' c' a m := by
  have key : SNsPlainOneLine c a m → SNsPlainMultiLine n' c' a m := fun h => by
    cases h with
    | mk =>
      exact .mk _ _ _ _ _ (.mk _ _ _ _ (plainFirstK k ‹_›) (gstar_mono (fun _ _ => entryK k) ‹_›))
        (.nil _)
  cases k <;> exact key h

lemma sqK {n n' : Nat} {c c' : YamlContext} {a m : SurfPos} (k : KRel c c')
    (h : SCSingleQuoted n c a m) : SCSingleQuoted n' c' a m := by
  cases k <;> exact match h with
    | .mk _ _ _ _ _ _ h1 ht h2 => .mk _ _ _ _ _ _ h1 (SNbSingleMultiLine.single _ _ _ ht) h2

lemma dqK {n n' : Nat} {c c' : YamlContext} {a m : SurfPos} (k : KRel c c')
    (h : SCDoubleQuoted n c a m) : SCDoubleQuoted n' c' a m := by
  cases k <;> exact match h with
    | .mk _ _ _ _ _ _ h1 ht h2 => .mk _ _ _ _ _ _ h1 (SNbDoubleMultiLine.single _ _ _ ht) h2

lemma whites_len {a b : SurfPos} (h : GStar SSWhite a b) :
    b.chars.length ≤ a.chars.length ∧ b.col = a.col + (a.chars.length - b.chars.length) := by
  induction h with
  | nil => simp
  | cons _ _ _ hw _ ih => cases hw <;> (simp at ih ⊢; omega)

/-- An in-line separator behind a property is no tab-led line. -/
lemma topTab_key {n n' : Nat} {c c' : YamlContext} {s s₁ s₂ : SurfPos} {ev : List Event}
    (k : KRel c c') (hp : TCNsProperties n c s s₁ ev) (hs : SSeparate n c s₁ s₂) :
    TopTabOk n' s₁ s₂ := by
  intro _ hl
  exfalso
  have hcol := props_col hp
  have hi : SSeparateInLine s₁ s₂ := by cases k <;> exact hs
  cases hi with
  | whites =>
    obtain ⟨h1, h2⟩ := whites_len (gplus_star ‹GPlus SSWhite s₁ s₂›)
    simp only [lineTabLed, span, Bool.and_eq_true, decide_eq_true_eq, List.length_take] at hl
    omega
  | startOfLine => simp at hcol

mutual
lemma embNode {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowNode n c s m ev → TFlowNode n' c' s m ev
  | .alias _ _ _ _ _ h0 =>
    .alias _ _ _ _ _ h0
  | .content _ _ _ _ _ h0 =>
    .content _ _ _ _ _ (embContent k h0)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3 =>
    .propsContent _ _ _ _ _ _ _ _ (propsK k h0) (sepK k h1) (fun _ => topTab_key k h0 h1) (embContent k h3)
  | .propsEmpty _ _ _ _ _ h0 =>
    .propsEmpty _ _ _ _ _ (propsK k h0)
lemma embContent {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowContent n c s m ev → TFlowContent n' c' s m ev
  | .plain _ _ _ _ h0 =>
    .plain _ _ _ _ (plainK k h0)
  | .flowSeq _ _ _ _ _ h0 =>
    .flowSeq _ _ _ _ _ (embSequence k h0)
  | .flowMap _ _ _ _ _ h0 =>
    .flowMap _ _ _ _ _ (embMapping k h0)
  | .singleQ _ _ _ _ h0 =>
    .singleQ _ _ _ _ (sqK k h0)
  | .doubleQ _ _ _ _ h0 =>
    .doubleQ _ _ _ _ (dqK k h0)
lemma embJsonContent {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TCFlowJsonContent n c s m ev → TCFlowJsonContent n' c' s m ev
  | .flowSeq _ _ _ _ _ h0 =>
    .flowSeq _ _ _ _ _ (embSequence k h0)
  | .flowMap _ _ _ _ _ h0 =>
    .flowMap _ _ _ _ _ (embMapping k h0)
  | .singleQ _ _ _ _ h0 =>
    .singleQ _ _ _ _ (sqK k h0)
  | .doubleQ _ _ _ _ h0 =>
    .doubleQ _ _ _ _ (dqK k h0)
lemma embJsonNode {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TCFlowJsonNode n c s m ev → TCFlowJsonNode n' c' s m ev
  | .content _ _ _ _ _ h0 =>
    .content _ _ _ _ _ (embJsonContent k h0)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 =>
    .propsContent _ _ _ _ _ _ _ _ (propsK k h0) (sepK k h1) (embJsonContent k h2)
lemma embSequence {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowSequence n c s m ev → TFlowSequence n' c' s m ev
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    .empty _ _ _ _ _ _ h0 (goptK k h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    .nonempty _ _ _ _ _ _ _ _ h0 (goptK k h1) (embSeqEntries k.inFlow h2) h3
lemma embSeqEntries {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowSeqEntries n c s m ev → TFlowSeqEntries n' c' s m ev
  | .single _ _ _ _ _ _ h0 h1 =>
    .single _ _ _ _ _ _ (embSeqEntry k h0) (goptK k h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .consMore _ _ _ _ _ _ _ _ _ _ (embSeqEntry k h0) (goptK k h1) h2 (goptK k h3) (embSeqEntries k h4)
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    .consEnd _ _ _ _ _ _ _ _ (embSeqEntry k h0) (goptK k h1) h2 (goptK k h3)
lemma embSeqEntry {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowSeqEntry n c s m ev → TFlowSeqEntry n' c' s m ev
  | .node _ _ _ _ _ h0 =>
    .node _ _ _ _ _ (embNode k h0)
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .pairValue _ _ _ _ _ _ _ _ _ _ (embNode k h0) (goptK k h1) h2 (sepK k h3) (embNode k h4)
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    .pairEmpty _ _ _ _ _ _ _ (embNode k h0) (goptK k h1) h2
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ (embJsonNode k h0) (goptK k h1) h2 (goptK k h3) (embNode k h4)
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 (sepK k h1) (embJsonNode k h2) (goptK k h3) h4 (goptK k h5) (embNode k h6)
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2) (goptK k h3) h4 (sepK k h5) (embNode k h6)
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2) (goptK k h3) h4
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    .explicitPairKeyOnly _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2)
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1 =>
    .explicitPairEmptyNodes _ _ _ _ _ h0 (sepK k h1)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    .emptyKeyValue _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2)
  | .emptyKeyEmpty _ _ _ _ h0 =>
    .emptyKeyEmpty _ _ _ _ h0
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 (sepK k h1) h2 (sepK k h3) (embNode k h4)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 (sepK k h1) h2
lemma embMapping {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowMapping n c s m ev → TFlowMapping n' c' s m ev
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    .empty _ _ _ _ _ _ h0 (goptK k h1) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    .nonempty _ _ _ _ _ _ _ _ h0 (goptK k h1) (embMapEntries k.inFlow h2) h3
lemma embMapEntries {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowMapEntries n c s m ev → TFlowMapEntries n' c' s m ev
  | .single _ _ _ _ _ _ h0 h1 =>
    .single _ _ _ _ _ _ (embMapEntry k h0) (goptK k h1)
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .consMore _ _ _ _ _ _ _ _ _ _ (embMapEntry k h0) (goptK k h1) h2 (goptK k h3) (embMapEntries k h4)
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    .consEnd _ _ _ _ _ _ _ _ (embMapEntry k h0) (goptK k h1) h2 (goptK k h3)
lemma embMapEntry {n n' : Nat} {c c' : YamlContext} (k : KRel c c') {s m : SurfPos} {ev : List Event} :
    TFlowMapEntry n c s m ev → TFlowMapEntry n' c' s m ev
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2) (goptK k h3) h4 (sepK k h5) (embNode k h6)
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .explicitEmpty _ _ _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2) (goptK k h3) h4
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    .explicitKeyOnly _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2)
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .implicitValue _ _ _ _ _ _ _ _ _ _ (embNode k h0) (goptK k h1) h2 (sepK k h3) (embNode k h4)
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    .implicitEmpty _ _ _ _ _ _ _ (embNode k h0) (goptK k h1) h2
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ (embJsonNode k h0) (goptK k h1) h2 (goptK k h3) (embNode k h4)
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 (sepK k h1) (embJsonNode k h2) (goptK k h3) h4 (goptK k h5) (embNode k h6)
  | .bareKey _ _ _ _ _ h0 =>
    .bareKey _ _ _ _ _ (embNode k h0)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    .emptyKeyValue _ _ _ _ _ _ _ h0 (sepK k h1) (embNode k h2)
  | .emptyKeyEmpty _ _ _ _ h0 =>
    .emptyKeyEmpty _ _ _ _ h0
  | .explicitEmptyNodes _ _ _ _ _ h0 h1 =>
    .explicitEmptyNodes _ _ _ _ _ h0 (sepK k h1)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 (sepK k h1) h2 (sepK k h3) (embNode k h4)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 (sepK k h1) h2
end

/-- Every flow rule of a key context is the same rule of the context around it, at any indentation. -/
lemma key_embedding {n n' : Nat} {c c' : YamlContext} (k : KRel c c') :
    (∀ s m ev, TFlowContent n c s m ev → TFlowContent n' c' s m ev) ∧
    (∀ s m ev, TCFlowJsonContent n c s m ev → TCFlowJsonContent n' c' s m ev) ∧
    (∀ s m ev, TCFlowJsonNode n c s m ev → TCFlowJsonNode n' c' s m ev) ∧
    (∀ s m ev, TFlowSequence n c s m ev → TFlowSequence n' c' s m ev) ∧
    (∀ s m ev, TFlowSeqEntries n c s m ev → TFlowSeqEntries n' c' s m ev) ∧
    (∀ s m ev, TFlowSeqEntry n c s m ev → TFlowSeqEntry n' c' s m ev) ∧
    (∀ s m ev, TFlowMapping n c s m ev → TFlowMapping n' c' s m ev) ∧
    (∀ s m ev, TFlowMapEntries n c s m ev → TFlowMapEntries n' c' s m ev) ∧
    (∀ s m ev, TFlowMapEntry n c s m ev → TFlowMapEntry n' c' s m ev) :=
  ⟨fun _ _ _ => embContent k, fun _ _ _ => embJsonContent k, fun _ _ _ => embJsonNode k, fun _ _ _ => embSequence k, fun _ _ _ => embSeqEntries k, fun _ _ _ => embSeqEntry k, fun _ _ _ => embMapping k, fun _ _ _ => embMapEntries k, fun _ _ _ => embMapEntry k⟩

/-- An implicit key is a flow node of `flow-out` at any indentation, with the same trace. -/
lemma key_flowNode {n : Nat} {s u : SurfPos} {ev : List Event} (h : TImplicitKey s u ev) :
    ∃ m, TFlowNode n .flowOut s m ev ∧ GOpt SSeparateInLine m u := by
  cases h with
  | jsonKey _ _ _ _ hn ho => exact ⟨_, embNode .key hn, ho⟩
  | yamlKey _ _ _ hp ho => exact ⟨_, .content _ _ _ _ _ (.plain _ _ _ _ (plainK .key hp)), ho⟩

/-- An implicit key in front of its `:` has one end and one trace. -/
lemma implicitKey_det {s u₁ u₂ : SurfPos} {ev₁ ev₂ : List Event} (h₁ : TImplicitKey s u₁ ev₁)
    (h₂ : TImplicitKey s u₂ ev₂) (c₁ : colonAt u₁ = true) (c₂ : colonAt u₂ = true) :
    u₁ = u₂ ∧ ev₁ = ev₂ := by
  obtain ⟨m₁, hn₁, ho₁⟩ := key_flowNode (n := 0) h₁
  obtain ⟨m₂, hn₂, ho₂⟩ := key_flowNode (n := 0) h₂
  obtain ⟨rfl, rfl⟩ := flowNode_det_end (Nat.zero_le _) hn₁ hn₂ (Or.inr ⟨_, ho₁, c₁⟩)
    (Or.inr ⟨_, ho₂, c₂⟩)
  have e : ∀ {u}, GOpt SSeparateInLine m₁ u → colonAt u = true → u = skipSep m₁ := by
    intro u ho hc
    obtain ⟨r, col, rfl, -⟩ := colonAt_shape hc
    cases ho with
    | none => exact (skipSep_stop (by simp [SepStop])).symm
    | some _ h => rw [sepInLine_skip h]; exact (skipSep_stop (by simp [SepStop])).symm
  exact ⟨(e ho₁ c₁).trans (e ho₂ c₂).symm, rfl⟩

lemma whites_end_det {m x t : SurfPos} (hx : GStar SSWhite m x) (ht : GStar SSWhite m t)
    (nx : ∀ z, ¬ SSWhite x z) (nt : ∀ z, ¬ SSWhite t z) : x = t :=
  star_det (S := SSWhite) (fun _ _ _ h h' => by cases h <;> cases h' <;> rfl) hx nx ht nt

/-- The trailing comments of a node on a line start, behind white space, at a `#`, a break or
the end of input. -/
lemma sslComments_line {m t : SurfPos} (h : SSLComments m t) (hcol : 1 ≤ m.col) :
    ∃ x, GStar SSWhite m x ∧ (∀ r col, x ≠ ⟨':' :: r, col⟩) ∧ ∀ z, ¬ SSWhite x z := by
  have brk : ∀ {x y}, SBComment x y → (∀ r col, x ≠ ⟨':' :: r, col⟩) ∧ ∀ z, ¬ SSWhite x z := by
    intro x y hb
    cases hb with
    | «break» _ _ hb => cases hb <;> exact ⟨fun _ _ e => (by cases e), fun _ h => (by cases h)⟩
    | eof => exact ⟨fun _ _ e => (by cases e), fun _ h => (by cases h)⟩
  cases h with
  | withComment _ _ _ h1 _ =>
    cases h1 with
    | withSep =>
      rename_i a b hsep hopt hb
      refine ⟨a, ?_, ?_⟩
      · cases hsep with
        | whites _ _ hw => cases hw with | mk => exact .cons _ _ _ ‹_› ‹_›
        | startOfLine => simp at hcol
      · cases hopt with
        | none => exact brk hb
        | some _ hcm => cases hcm; exact ⟨fun _ _ e => (by cases e), fun _ h => (by cases h)⟩
    | noSep _ hb => exact ⟨m, .nil _, brk hb⟩
  | startOfLine => simp at hcol

/-- An implicit key in front of its `:` is not also a `flow-out` node ending its line: the
mapping reading and the flow reading of a block node start apart. -/
lemma key_not_flowInBlock {n : Nat} {s u m t : SurfPos} {ev ev' : List Event}
    (hk : TImplicitKey s u ev) (hc : colonAt u = true) (hs : n ≤ s.col)
    (hn : TFlowNode n .flowOut s m ev') (hcom : SSLComments m t) (hb : BStopAt n (skipSep t)) :
    False := by
  have hcol := flowNode_col hn
  obtain ⟨m', hn', ho⟩ := key_flowNode (n := n) hk
  obtain ⟨rfl, -⟩ := flowNode_det_end hs hn' hn (Or.inr ⟨_, ho, hc⟩) (Or.inl ⟨t, hcom, hb⟩)
  obtain ⟨x, hx, hne, hnw⟩ := sslComments_line hcom hcol
  obtain ⟨r, col, rfl, -⟩ := colonAt_shape hc
  have hu : GStar SSWhite m' ⟨':' :: r, col⟩ := by
    cases ho with
    | none => exact .nil _
    | some _ h =>
      cases h with
      | whites _ _ hw => cases hw with | mk => exact .cons _ _ _ ‹_› ‹_›
      | startOfLine => exact .nil _
  exact hne r col (whites_end_det hx hu hnw (fun _ h => by cases h))

/-! ## The block rules' statements

Stated, not proved: the follow of each block rule and the determinism it should give, as searched
by `traceenum --det`.  Ends are compared up to separators (`skipSep`), as in `blockScalar_det`. -/

/-- A `-` followed by a blank, a break or the end: the start of a block sequence entry. -/
def dashAt (q : SurfPos) : Bool :=
  match q.chars with
  | '-' :: r => r.head?.all fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r'
  | _ => false

/-- Behind a block node `(n, c)`: the end, or a lower column that is not the next entry of a
`block-out` node's own sequence, one column below `n`. -/
def NodeStop (n : Nat) (c : YamlContext) (q : SurfPos) : Prop :=
  q.chars = [] ∨ (q.col < n ∧ ¬(c = .blockOut ∧ q.col + 1 = n ∧ dashAt q = true))

instance (n : Nat) (c : YamlContext) (q : SurfPos) : Decidable (NodeStop n c q) := by
  unfold NodeStop; infer_instance

/-- Behind the entries of a block sequence at `n`: also a non-entry at column `n`. -/
def SeqStop (n : Nat) (q : SurfPos) : Prop := BStopAt n q ∨ (q.col = n ∧ dashAt q = false)

instance (n : Nat) (q : SurfPos) : Decidable (SeqStop n q) := by unfold SeqStop; infer_instance

/-- Behind one block mapping entry at `n`: not a `:` at column `n`, the value of a `?` key. -/
def EntryStop (n : Nat) (q : SurfPos) : Prop :=
  NodeStop (n + 1) .blockOut q ∧ ¬(q.col = n ∧ colonAt q = true)

instance (n : Nat) (q : SurfPos) : Decidable (EntryStop n q) := by unfold EntryStop; infer_instance

/-- Two derivations of `R` from `s` whose ends have the follow `F` end together, up to
separators, with the same events. -/
def BlockDet (R : SurfPos → SurfPos → List Event → Prop) (F : SurfPos → Prop) (s : SurfPos) : Prop :=
  ∀ {m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}, R s m₁ ev₁ → R s m₂ ev₂ →
    F (skipSep m₁) → F (skipSep m₂) → skipSep m₁ = skipSep m₂ ∧ ev₁ = ev₂

/-- One entry of a block sequence at `n`, from its `-`. -/
def TSeqEntry (n : Nat) (s m : SurfPos) (ev : List Event) : Prop :=
  ∃ s₁, GLit '-' s s₁ ∧ GNot SNsChar s₁ ∧ TBlockIndented n .blockIn s₁ m ev

def BNodeDet (n : Nat) (c : YamlContext) (s : SurfPos) : Prop :=
  n ≤ s.col → BlockDet (TBlockNode n c) (NodeStop n c) s

def BIndentedDet (n : Nat) (c : YamlContext) (s : SurfPos) : Prop :=
  n < s.col → BlockDet (TBlockIndented n c) (NodeStop (n + 1) c) s

def BSeqEntriesDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = 0 → BlockDet (TBlockSeqEntries n) (SeqStop n) s

def BMapEntriesDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = 0 → BlockDet (TBlockMapEntries n) (BStopAt n) s

def BSeqEntryDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = n → BlockDet (TSeqEntry n) (NodeStop (n + 1) .blockIn) s

def BMapEntryDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = n → BlockDet (TBlockMapEntry n) (EntryStop n) s

/-- The second reading of an entry is the first, a `?` key alone in front of a `:` at column `n`,
with that `:`'s value added. -/
def EntryPair (n : Nat) (m₁ : SurfPos) (ev₁ : List Event) (m₂ : SurfPos) (ev₂ : List Event) : Prop :=
  (skipSep m₁).col = n ∧ ∃ s₄ ev', GLit ':' (skipSep m₁) s₄ ∧ BlockExplicitValueAt s₄ ∧
    TBlockIndented n .blockOut s₄ m₂ ev' ∧ ev₂ = ev₁ ++ ev'

/-- One mapping entry under the node follow: two readings end together or are an `EntryPair`. -/
def BMapEntryPairDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = n → ∀ {m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event},
    TBlockMapEntry n s m₁ ev₁ → TBlockMapEntry n s m₂ ev₂ →
    NodeStop (n + 1) .blockOut (skipSep m₁) → NodeStop (n + 1) .blockOut (skipSep m₂) →
    (skipSep m₁ = skipSep m₂ ∧ ev₁ = ev₂) ∨ EntryPair n m₁ ev₁ m₂ ev₂ ∨ EntryPair n m₂ ev₂ m₁ ev₁

lemma entryPair_colonAt {n : Nat} {m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (h : EntryPair n m₁ ev₁ m₂ ev₂) : (skipSep m₁).col = n ∧ colonAt (skipSep m₁) = true := by
  obtain ⟨hc, s₄, ev', hl, ⟨-, hb⟩, -, -⟩ := h
  refine ⟨hc, ?_⟩
  generalize skipSep m₁ = q at hl
  cases hl with
  | mk rest col =>
    simp only [colonAt]
    cases rest with
    | nil => rfl
    | cons c r =>
      simp only [List.head?_cons, Option.all_some] at hb ⊢
      simp only [isBlankBool, isWhiteSpaceBool, isSpaceBool, isTabBool, isLineBreakBool,
        isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true, beq_iff_eq] at hb ⊢
      rcases hb with (h | h) | (h | h) <;> simp [h]

/-- The paired statement gives item 802's: an entry's follow `EntryStop` excludes the pair. -/
lemma bMapEntryDet_of_pair {n : Nat} {s : SurfPos} (h : BMapEntryPairDet n s) : BMapEntryDet n s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  rcases h hs h₁ h₂ f₁.1 f₂.1 with h | h | h
  · exact h
  · exact (f₁.2 (entryPair_colonAt h)).elim
  · exact (f₂.2 (entryPair_colonAt h)).elim

def BCompactSeqDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = n → BlockDet (TCompactSeq n) (BStopAt n) s

def BCompactMapDet (n : Nat) (s : SurfPos) : Prop :=
  s.col = n → BlockDet (TCompactMap n) (BStopAt n) s

def BlockCtx (c : YamlContext) : Prop := c = .blockIn ∨ c = .blockOut

/-- The ten statements at one start, for every indentation: the joint induction's invariant. -/
def BlockAllDet (s : SurfPos) : Prop :=
  ∀ n, (∀ c, BlockCtx c → BNodeDet n c s ∧ BIndentedDet n c s) ∧ BSeqEntriesDet n s ∧
    BMapEntriesDet n s ∧ BSeqEntryDet n s ∧ BMapEntryPairDet n s ∧ BCompactSeqDet n s ∧
    BCompactMapDet n s

/-! ## Where a block rule ends -/

/-- Where a block rule ends: at a line's start, or at no `nb-char` (a break, the end). -/
def EndShape (m : SurfPos) : Prop := m.col = 0 ∨ GNot SNbChar m

lemma endShape_nil (col : Nat) : EndShape ⟨[], col⟩ := Or.inr fun _ h => by cases h

lemma sbbreak_end {a m : SurfPos} (h : SBBreak a m) : EndShape m := by cases h <;> exact Or.inl rfl

lemma sbcomment_end {a m : SurfPos} (h : SBComment a m) : EndShape m := by
  cases h with
  | «break» _ _ hb => exact sbbreak_end hb
  | eof => exact endShape_nil _

lemma slComments_end {a m : SurfPos} (h : GStar SLComment a m) (ha : EndShape a) : EndShape m := by
  induction h with
  | nil => exact ha
  | cons _ _ _ h1 _ ih => cases h1 with | mk => exact ih (sbcomment_end ‹SBComment _ _›)

lemma sslComments_end {a m : SurfPos} (h : SSLComments a m) : EndShape m := by
  cases h with
  | withComment _ _ _ h1 h2 =>
    refine slComments_end h2 ?_
    cases h1 with
    | withSep => exact sbcomment_end ‹SBComment _ _›
    | noSep => exact sbcomment_end ‹SBComment _ _›
  | startOfLine _ _ h2 => exact slComments_end h2 (Or.inl rfl)

lemma slEmpties_end {k : Nat} {c : YamlContext} {a m : SurfPos} (h : GStar (SLEmpty k c) a m)
    (ha : EndShape a) : EndShape m := by
  induction h with
  | nil => exact ha
  | cons _ _ _ h1 _ ih =>
    refine ih ?_
    cases h1 <;> exact sbbreak_end ‹SBAsLineFeed _ _›

lemma literalContent_endShape {k : Nat} {s m : SurfPos} (h : SLLiteralContent k s m)
    (hs : EndShape s) : EndShape m := by
  cases h with
  | mk =>
    rename_i s₁ s₂ s₃ s₄ h1 h2 h3 h4 h5
    have e1 : EndShape s₁ := by
      cases h1 with
      | none => exact hs
      | some _ h => obtain ⟨x, hx⟩ := texts_last h; exact Or.inr (text_end hx).2
    have e2 : EndShape s₂ := by
      cases h2 with
      | none => exact e1
      | some _ h => exact sbbreak_end h
    have e3 := slEmpties_end h3 e2
    have e4 : EndShape s₄ := by
      cases h4 with
      | none => exact e3
      | some _ h =>
        cases h with
        | mk => exact slComments_end ‹GStar SLComment _ _› (sbcomment_end ‹SBComment _ _›)
    cases h5 with
    | none => exact e4
    | some _ h => exact Or.inr fun _ h' => by cases h'; simp_all

lemma header_endShape {a m : SurfPos} (h : SCBBlockHeader a m) : EndShape m := by
  cases h with
  | mk =>
    cases ‹SSBComment _ m› with
    | withSep => exact sbcomment_end ‹SBComment _ _›
    | noSep => exact sbcomment_end ‹SBComment _ _›

lemma literal_endShape {n : Nat} {a m : SurfPos} (h : SCLLiteral n a m) : EndShape m := by
  cases h with | mk => exact literalContent_endShape ‹_› (header_endShape ‹_›)

lemma folded_endShape {n : Nat} {a m : SurfPos} (h : SCLFolded n a m) : EndShape m := by
  cases h with | mk => exact literalContent_endShape ‹_› (header_endShape ‹_›)

mutual
lemma endNode {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} :
    TBlockNode n c s m ev → EndShape m
  | .blockLiteral _ _ _ _ _ _ _ _ _ _ h _ => literal_endShape h
  | .blockFolded _ _ _ _ _ _ _ _ _ _ h _ => folded_endShape h
  | .blockSeq _ _ _ _ _ _ _ _ _ _ _ h => endSeqEntries h
  | .blockMap _ _ _ _ _ _ _ _ _ _ _ h => endMapEntries h
  | .flowInBlock _ _ _ _ _ _ _ _ _ _ h => sslComments_end h
  | .emptyNode _ _ _ _ h => sslComments_end h
lemma endIndented {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} :
    TBlockIndented n c s m ev → EndShape m
  | .compactSeq _ _ _ _ _ _ _ _ h => endCompactSeq h
  | .compactMap _ _ _ _ _ _ _ _ h => endCompactMap h
  | .node _ _ _ _ _ h => endNode h
  | .empty _ _ _ _ h => sslComments_end h
lemma endSeqEntries {n : Nat} {s m : SurfPos} {ev : List Event} :
    TBlockSeqEntries n s m ev → EndShape m
  | .single _ _ _ _ _ _ _ _ _ _ h => endIndented h
  | .cons _ _ _ _ _ _ _ _ _ _ _ _ h => endSeqEntries h
lemma endMapEntry {n : Nat} {s m : SurfPos} {ev : List Event} :
    TBlockMapEntry n s m ev → EndShape m
  | .explicit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => endIndented h
  | .explicitEmpty _ _ _ _ _ _ _ h => endIndented h
  | .implicitKeyNode _ _ _ _ _ _ _ _ _ h => endNode h
  | .implicitKeyEmpty _ _ _ _ _ _ _ _ h => sslComments_end h
  | .emptyKeyNode _ _ _ _ _ _ h => endNode h
  | .emptyKeyEmpty _ _ _ _ _ h => sslComments_end h
lemma endMapEntries {n : Nat} {s m : SurfPos} {ev : List Event} :
    TBlockMapEntries n s m ev → EndShape m
  | .single _ _ _ _ _ _ h => endMapEntry h
  | .cons _ _ _ _ _ _ _ _ _ _ h => endMapEntries h
lemma endCompactSeq {n : Nat} {s m : SurfPos} {ev : List Event} :
    TCompactSeq n s m ev → EndShape m
  | .mk _ _ _ _ _ _ _ _ _ h1 h2 => endCompactSeqTail (endIndented h1) h2
lemma endCompactSeqTail {n : Nat} {s m : SurfPos} {ev : List Event} (hs : EndShape s) :
    TCompactSeqTail n s m ev → EndShape m
  | .nil _ _ => hs
  | .cons _ _ _ _ _ _ _ _ _ _ _ h1 h2 => endCompactSeqTail (endIndented h1) h2
lemma endCompactMap {n : Nat} {s m : SurfPos} {ev : List Event} :
    TCompactMap n s m ev → EndShape m
  | .mk _ _ _ _ _ _ h1 h2 => endCompactMapTail (endMapEntry h1) h2
lemma endCompactMapTail {n : Nat} {s m : SurfPos} {ev : List Event} (hs : EndShape s) :
    TCompactMapTail n s m ev → EndShape m
  | .nil _ _ => hs
  | .cons _ _ _ _ _ _ _ _ _ h1 h2 => endCompactMapTail (endMapEntry h1) h2
end

end

end L4YAML.Proofs.Serialization.TraceOf
