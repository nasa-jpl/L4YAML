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
  s.col = n + 1 → BlockDet (TBlockIndented n c) (NodeStop (n + 1) c) s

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

/-! ## Heads -/

/-- The character at `s` and the ones behind it satisfy `P`. -/
def Hd (P : Char → List Char → Prop) (s : SurfPos) : Prop :=
  ∃ ch rest col, s = ⟨ch :: rest, col⟩ ∧ P ch rest

lemma Hd.clash {P Q : Char → List Char → Prop} {s : SurfPos} (h₁ : Hd P s) (h₂ : Hd Q s)
    (h : ∀ ch rest, P ch rest → Q ch rest → False) : False := by
  obtain ⟨ch, rest, col, rfl, p⟩ := h₁
  obtain ⟨ch', rest', col', e, q⟩ := h₂
  cases e; exact h _ _ p q

lemma Hd.mono {P Q : Char → List Char → Prop} {s : SurfPos} (h : Hd P s)
    (f : ∀ ch rest, P ch rest → Q ch rest) : Hd Q s := by
  obtain ⟨ch, rest, col, rfl, p⟩ := h
  exact ⟨ch, rest, col, rfl, f _ _ p⟩

lemma Hd.ne_nil {P : Char → List Char → Prop} {s : SurfPos} (h : Hd P s) : s.chars ≠ [] := by
  obtain ⟨ch, rest, col, rfl, -⟩ := h; simp

/-- A blank or the end: what stands behind a block indicator. -/
def blankHead (r : List Char) : Bool :=
  r.head?.all fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- An `ns-char` other than `#`. -/
def NsP (ch : Char) (_ : List Char) : Prop := isNsChar ch ∧ ch ≠ '#'

/-- The first character of a flow node. -/
def FlowP (ch : Char) (rest : List Char) : Prop :=
  isNsChar ch ∧ ch ≠ '#' ∧ ch ≠ '|' ∧ ch ≠ '>' ∧
    ((ch = '-' ∨ ch = ':' ∨ ch = '?') → blankHead rest = false)

/-- The block indicator `d` in front of a blank or the end. -/
def IndP (d : Char) (ch : Char) (rest : List Char) : Prop := ch = d ∧ blankHead rest = true

def BarP (ch : Char) (_ : List Char) : Prop := ch = '|' ∨ ch = '>'

def PropP (ch : Char) (_ : List Char) : Prop := ch = '&' ∨ ch = '!'

/-- The first character of a block mapping entry. -/
def MapP (ch : Char) (rest : List Char) : Prop := FlowP ch rest ∨ IndP '?' ch rest ∨ IndP ':' ch rest

instance (c : Char) : Decidable (isNsChar c) := by unfold isNsChar; infer_instance

instance (c : Char) : Decidable (isNbChar c) := by unfold isNbChar; infer_instance

lemma nsP_sepStop {s : SurfPos} (h : Hd NsP s) : SepStop s := by
  obtain ⟨ch, rest, col, rfl, hn, hh⟩ := h
  exact ⟨(nsChar_facts hn).1, (nsChar_facts hn).2, hh⟩

lemma flowP_ns {ch : Char} {rest : List Char} (h : FlowP ch rest) : NsP ch rest := ⟨h.1, h.2.1⟩

lemma indP_ns {d : Char} (hd : isNsChar d ∧ d ≠ '#') {ch : Char} {rest : List Char}
    (h : IndP d ch rest) : NsP ch rest := by
  obtain ⟨rfl, -⟩ := h; exact hd

lemma propP_ns {ch : Char} {rest : List Char} (h : PropP ch rest) : NsP ch rest := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩

lemma mapP_ns {ch : Char} {rest : List Char} (h : MapP ch rest) : NsP ch rest := by
  rcases h with h | h | h
  · exact flowP_ns h
  · exact indP_ns ⟨by decide, by decide⟩ h
  · exact indP_ns ⟨by decide, by decide⟩ h

lemma propP_flow {ch : Char} {rest : List Char} (h : PropP ch rest) : FlowP ch rest := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by simp⟩

lemma dashAt_iff {s : SurfPos} : dashAt s = true ↔ Hd (IndP '-') s := by
  obtain ⟨chars, col⟩ := s
  cases chars with
  | nil => simp [dashAt, Hd]
  | cons ch rest =>
    by_cases h : ch = '-'
    · subst h
      simp only [dashAt, Hd, IndP, blankHead]
      exact ⟨fun hb => ⟨_, _, _, rfl, rfl, hb⟩, fun ⟨_, _, _, e, _, hb⟩ => by cases e; exact hb⟩
    · constructor
      · intro hd; unfold dashAt at hd; split at hd
        · rename_i heq; simp only [List.cons.injEq] at heq; exact (h heq.1).elim
        · cases hd
      · rintro ⟨ch', rest', col', e, rfl, -⟩; cases e; exact (h rfl).elim

lemma colonAt_iff {s : SurfPos} : colonAt s = true ↔ Hd (IndP ':') s := by
  obtain ⟨chars, col⟩ := s
  cases chars with
  | nil => simp [colonAt, Hd]
  | cons ch rest =>
    by_cases h : ch = ':'
    · subst h
      simp only [colonAt, Hd, IndP, blankHead]
      exact ⟨fun hb => ⟨_, _, _, rfl, rfl, hb⟩, fun ⟨_, _, _, e, _, hb⟩ => by cases e; exact hb⟩
    · constructor
      · intro hd; unfold colonAt at hd; split at hd
        · rename_i heq; simp only [List.cons.injEq] at heq; exact (h heq.1).elim
        · cases hd
      · rintro ⟨ch', rest', col', e, rfl, -⟩; cases e; exact (h rfl).elim

lemma blankHead_safe {c : YamlContext} {nx : Char} {r : List Char} (h : isNsPlainSafe c nx) :
    blankHead (nx :: r) = false := by
  cases hb : blankHead (nx :: r) with
  | false => rfl
  | true =>
    simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with ((hb | hb) | hb) | hb <;> exact (blank_not_safe (by simp [hb]) h).elim

lemma contentHead_flowHead {c : YamlContext} {s : SurfPos} (h : ContentHead c s) :
    Hd (fun ch rest => FlowP ch rest ∧ ¬ PropP ch rest) s := by
  obtain ⟨ch, rest, col, rfl, -, ha, hbang, -, -, -, hw, hb, hh⟩ := contentHead_facts h
  refine ⟨ch, rest, col, rfl, ?_, fun hp => by rcases hp with rfl | rfl <;> simp at ha hbang⟩
  simp only [ContentHead] at h
  rcases h with ⟨hs, hi⟩ | ⟨hc, nx, r, rfl, hs⟩ | rfl | rfl | rfl | rfl
  · refine ⟨plainSafe_nsChar hs, hh, ?_, ?_, ?_⟩
    · rintro rfl; exact hi (by simp [isIndicatorProp])
    · rintro rfl; exact hi (by simp [isIndicatorProp])
    · rintro (rfl | rfl | rfl) <;> exact (hi (by simp [isIndicatorProp])).elim
  · refine ⟨?_, hh, ?_, ?_, fun _ => blankHead_safe hs⟩
    · rcases hc with rfl | rfl | rfl <;> decide
    · rintro rfl; simp at hc
    · rintro rfl; simp at hc
  all_goals exact ⟨by decide, by decide, by decide, by decide, by simp⟩

lemma props_hd {n : Nat} {c : YamlContext} {a m : SurfPos} {ev : List Event}
    (h : TCNsProperties n c a m ev) : Hd PropP a := by
  rcases props_head h with ⟨r, cl, rfl⟩ | ⟨r, cl, rfl⟩
  · exact ⟨_, _, _, rfl, Or.inr rfl⟩
  · exact ⟨_, _, _, rfl, Or.inl rfl⟩

lemma flowNode_head {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) : Hd FlowP s := by
  cases h with
  | alias _ _ _ _ _ ha =>
    obtain ⟨r, cl, rfl⟩ := alias_head ha.1
    exact ⟨_, _, _, rfl, by decide, by decide, by decide, by decide, by simp⟩
  | content _ _ _ _ _ hc => exact (contentHead_flowHead (content_head hc)).mono fun _ _ h => h.1
  | propsContent _ _ _ _ _ _ _ _ hp _ _ => exact (props_hd hp).mono fun _ _ => propP_flow
  | propsEmpty _ _ _ _ _ hp => exact (props_hd hp).mono fun _ _ => propP_flow

lemma key_head {s u : SurfPos} {ev : List Event} (h : TImplicitKey s u ev) : Hd FlowP s := by
  obtain ⟨m, hn, -⟩ := key_flowNode (n := 0) h
  exact flowNode_head hn

/-! ## Indentation lands at one place -/

lemma indent_land {k : Nat} {a b : SurfPos} (ha : EndShape a) (h : SIndent k a b) (hb : Hd NsP b) :
    a.col = 0 ∧ b = skipSep a ∧ b.col = k := by
  have h0 : a.col = 0 := by
    rcases ha with h0 | hn
    · exact h0
    · exfalso
      cases h with
      | zero =>
        obtain ⟨ch, rest, col, rfl, hns, -⟩ := hb
        exact hn _ (GChar.mk ch rest col ⟨hns.1, hns.2.2.1, hns.2.2.2⟩)
      | succ n rest col s' _ => exact hn _ (GChar.mk ' ' rest col (by decide))
  refine ⟨h0, ?_, ?_⟩
  · rw [sindent_skip h, skipSep_stop (nsP_sepStop hb)]
  · have := sindent_col h; omega

lemma sindent_inj {k : Nat} {a a' b : SurfPos} (h : SIndent k a b) (h' : SIndent k a' b) :
    a = a' := by
  induction h generalizing a' with
  | zero => cases h'; rfl
  | succ n rest col s' _ ih =>
    cases h' with
    | succ _ rest' col' _ h'' =>
      have := ih h''
      simp only [SurfPos.mk.injEq] at this
      obtain ⟨rfl, hc⟩ := this
      have : col = col' := by omega
      subst this; rfl

lemma sindent_whites {k : Nat} {a b : SurfPos} (h : SIndent k a b) : GStar SSWhite a b := by
  induction h with
  | zero => exact .nil _
  | succ n rest col s' _ ih => exact .cons _ _ _ (.space rest col) ih

lemma sindent_len {k : Nat} {a b : SurfPos} (h : SIndent k a b) :
    a = b ∨ b.chars.length < a.chars.length := by
  cases h with
  | zero => exact Or.inl rfl
  | succ n rest col s' h' =>
    have := (sIndent_suffix h').length_le
    exact Or.inr (by simp at this ⊢; omega)

/-- Where a line's trailing comments start: the end, a break or a `#`. -/
def LineTail (x : SurfPos) : Prop :=
  x.chars = [] ∨ Hd (fun ch _ => ch = '\n' ∨ ch = '\r' ∨ ch = '#') x

lemma sslComments_tail {m t : SurfPos} (h : SSLComments m t) (hcol : 1 ≤ m.col) :
    ∃ x, GStar SSWhite m x ∧ LineTail x := by
  have brk : ∀ {x y}, SBComment x y → LineTail x := by
    intro x y hb
    cases hb with
    | «break» _ _ hb => cases hb <;> exact Or.inr ⟨_, _, _, rfl, by simp⟩
    | eof => exact Or.inl rfl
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
        | some _ hcm => cases hcm; exact Or.inr ⟨_, _, _, rfl, by simp⟩
    | noSep _ hb => exact ⟨m, .nil _, brk hb⟩
  | startOfLine => simp at hcol

/-- Trailing comments from mid-line and white space up to an `ns-char` do not start together. -/
lemma comments_whites_clash {m t y : SurfPos} (hc : SSLComments m t) (hcol : 1 ≤ m.col)
    (hw : GStar SSWhite m y) (hy : Hd NsP y) : False := by
  obtain ⟨x, hx, hl⟩ := sslComments_tail hc hcol
  have nx : ∀ z, ¬ SSWhite x z := by
    intro z hz
    rcases hl with hl | ⟨ch, rest, col, rfl, hl⟩
    · cases hz <;> simp at hl
    · cases hz <;> simp at hl
  have ny : ∀ z, ¬ SSWhite y z := by
    intro z hz
    obtain ⟨ch, rest, col, rfl, hns, -⟩ := hy
    have := (nsChar_facts hns).1
    cases hz <;> simp at this
  have e := whites_end_det hx hw nx ny
  subst e
  rcases hl with hl | hl
  · exact hy.ne_nil hl
  · refine hl.clash hy fun ch _ p q => ?_
    have := (nsChar_facts q.1).2
    rcases p with rfl | rfl | rfl
    · simp at this
    · simp at this
    · exact q.2 rfl

/-! ## How a block rule starts mid-line -/

lemma sepHead_blank {s : SurfPos} (h : SepHead s) (hcol : 1 ≤ s.col) : blankHead s.chars = true := by
  obtain ⟨chars, col⟩ := s
  cases chars with
  | nil => rfl
  | cons d r =>
    simp only [SepHead] at h
    simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq]
    rcases h with h | h | h | h | ⟨-, h⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp at hcol; omega

lemma optSepProps_sepHead {n : Nat} {c : YamlContext} {s s₁ s₂ : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s s₁ ev) (hc : SSLComments s₁ s₂)
    (hcol : 1 ≤ s.col) : SepHead s := by
  cases h with
  | none =>
    rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
    · omega
    · exact hh
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hsep _ => exact sep_sepHead hsep.1 hcol

lemma node_sepHead {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TBlockNode n c s m ev) (hcol : 1 ≤ s.col) : SepHead s := by
  cases h with
  | blockLiteral _ _ _ _ _ _ _ hsep => exact sep_sepHead hsep hcol
  | blockFolded _ _ _ _ _ _ _ hsep => exact sep_sepHead hsep hcol
  | blockSeq _ _ _ _ _ _ _ _ _ ho hc => exact optSepProps_sepHead ho hc hcol
  | blockMap _ _ _ _ _ _ _ _ _ ho hc => exact optSepProps_sepHead ho hc hcol
  | flowInBlock _ _ _ _ _ _ _ hsep => exact sep_sepHead hsep hcol
  | emptyNode _ _ _ _ hc =>
    rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
    · omega
    · exact hh

lemma mapEntry_head {n : Nat} {s m : SurfPos} {ev : List Event} (h : TBlockMapEntry n s m ev) :
    Hd MapP s := by
  have q : ∀ {s₁ : SurfPos}, GLit '?' s s₁ → BlockQuestionAt s₁ → Hd MapP s := by
    intro s₁ hl hq
    cases hl with
    | mk rest col =>
      refine ⟨_, _, _, rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      have := hq.2
      cases rest with
      | nil => rfl
      | cons d r =>
        simp only [List.head?_cons, Option.all_some, isBlankBool, isWhiteSpaceBool, isSpaceBool,
          isTabBool, isLineBreakBool, isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true,
          beq_iff_eq] at this
        simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq]
        rcases this with (h | h) | (h | h) <;> simp [h]
  have cn : ∀ {s₁ : SurfPos}, GLit ':' s s₁ → SepHead s₁ → Hd MapP s := by
    intro s₁ hl hq
    cases hl with
    | mk rest col => exact ⟨_, _, _, rfl, Or.inr (Or.inr ⟨rfl, sepHead_blank hq (by simp)⟩)⟩
  have cm : ∀ {s₁ s₂ : SurfPos}, GLit ':' s s₁ → SSLComments s₁ s₂ → Hd MapP s := by
    intro s₁ s₂ hl hc
    refine cn hl ?_
    rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
    · cases hl; simp at h0
    · exact hh
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hl hq => exact q hl hq
  | explicitEmpty _ _ _ _ _ hl hq => exact q hl hq
  | implicitKeyNode _ _ _ _ _ _ _ hk => exact (key_head hk).mono fun _ _ => Or.inl
  | implicitKeyEmpty _ _ _ _ _ _ hk => exact (key_head hk).mono fun _ _ => Or.inl
  | emptyKeyNode _ _ _ _ _ hl hn => exact cn hl (node_sepHead hn (by cases hl; simp))
  | emptyKeyEmpty _ _ _ _ hl hc => exact cm hl hc

lemma indented_start {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TBlockIndented n c s m ev) (hcol : 1 ≤ s.col) : SepHead s ∨ Hd NsP s := by
  have ind : ∀ {j : Nat} {s₁ : SurfPos}, SIndent j s s₁ → Hd NsP s₁ → SepHead s ∨ Hd NsP s := by
    intro j s₁ hi hh
    cases hi with
    | zero => exact Or.inr hh
    | succ => exact Or.inl (by simp [SepHead])
  cases h with
  | compactSeq _ _ _ _ _ _ _ hi hs =>
    cases hs with
    | mk _ _ _ _ _ _ _ hl => cases hl; exact ind hi ⟨_, _, _, rfl, by decide, by decide⟩
  | compactMap _ _ _ _ _ _ _ hi hs =>
    cases hs with
    | mk _ _ _ _ _ _ he => exact ind hi ((mapEntry_head he).mono fun _ _ => mapP_ns)
  | node _ _ _ _ _ hn => exact Or.inl (node_sepHead hn hcol)
  | empty _ _ _ _ hc =>
    rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
    · omega
    · exact Or.inl hh

/-- A `-` in front of no `ns-char` and an indented node is a `-` in front of a blank. -/
lemma dash_dashAt {n : Nat} {c : YamlContext} {s s₁ m : SurfPos} {ev : List Event}
    (hl : GLit '-' s s₁) (hn : GNot SNsChar s₁) (h : TBlockIndented n c s₁ m ev) :
    Hd (IndP '-') s := by
  cases hl with
  | mk rest col =>
    refine ⟨_, _, _, rfl, rfl, ?_⟩
    rcases indented_start h (by simp) with hh | hh
    · exact sepHead_blank hh (by simp)
    · obtain ⟨ch, r, cl, e, hns, -⟩ := hh
      cases e
      exact (hn _ (GChar.mk ch r _ hns)).elim

/-! ## Spans of the block rules are suffixes -/

lemma optSepProps_suffix {n : Nat} {c : YamlContext} {s s₁ : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s s₁ ev) :
    s₁.chars <:+ s.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hsep hp => exact (tprops_suffix hp).trans (sSeparate_suffix hsep.1)

lemma optPropsSep_suffix' {n : Nat} {c : YamlContext} {s s₁ : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s s₁ ev) :
    s₁.chars <:+ s.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hp hsep => exact (sSeparate_suffix hsep.1).trans (tprops_suffix hp)

lemma tImplicitKey_suffix {s u : SurfPos} {ev : List Event} (h : TImplicitKey s u ev) :
    u.chars <:+ s.chars := by
  cases h with
  | jsonKey _ _ _ _ hn ho =>
    exact (gopt_suffix (fun _ _ => sSeparateInLine_suffix) ho).trans (tFlowNode_suffix hn)
  | yamlKey _ _ _ hp ho =>
    exact (gopt_suffix (fun _ _ => sSeparateInLine_suffix) ho).trans (snsPlain_suffix hp)

mutual
lemma tBlockNode_suffix {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} :
    TBlockNode n c s m ev → m.chars <:+ s.chars
  | .blockLiteral _ _ _ _ _ _ _ hsep ho _ hl _ =>
    (sclLiteral_suffix hl).trans ((optPropsSep_suffix' ho).trans (sSeparate_suffix hsep))
  | .blockFolded _ _ _ _ _ _ _ hsep ho _ hl _ =>
    (sclFolded_suffix hl).trans ((optPropsSep_suffix' ho).trans (sSeparate_suffix hsep))
  | .blockSeq _ _ _ _ _ _ _ _ _ ho hc he =>
    (tBlockSeqEntries_suffix he).trans ((sslComments_suffix hc).trans (optSepProps_suffix ho))
  | .blockMap _ _ _ _ _ _ _ _ _ ho hc he =>
    (tBlockMapEntries_suffix he).trans ((sslComments_suffix hc).trans (optSepProps_suffix ho))
  | .flowInBlock _ _ _ _ _ _ _ hsep _ hn hc =>
    (sslComments_suffix hc).trans ((tFlowNode_suffix hn).trans (sSeparate_suffix hsep))
  | .emptyNode _ _ _ _ hc => sslComments_suffix hc
lemma tBlockIndented_suffix {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} :
    TBlockIndented n c s m ev → m.chars <:+ s.chars
  | .compactSeq _ _ _ _ _ _ _ hi h => (tCompactSeq_suffix h).trans (sIndent_suffix hi)
  | .compactMap _ _ _ _ _ _ _ hi h => (tCompactMap_suffix h).trans (sIndent_suffix hi)
  | .node _ _ _ _ _ h => tBlockNode_suffix h
  | .empty _ _ _ _ hc => sslComments_suffix hc
lemma tBlockSeqEntries_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TBlockSeqEntries n s m ev → m.chars <:+ s.chars
  | .single _ _ _ _ _ _ _ hi hl _ h =>
    (tBlockIndented_suffix h).trans ((glit_suffix hl).trans (sIndent_suffix hi))
  | .cons _ _ _ _ _ _ _ _ hi hl _ h ht =>
    (tBlockSeqEntries_suffix ht).trans
      ((tBlockIndented_suffix h).trans ((glit_suffix hl).trans (sIndent_suffix hi)))
lemma tBlockMapEntry_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TBlockMapEntry n s m ev → m.chars <:+ s.chars
  | .explicit _ _ _ _ _ _ _ _ _ hl _ hk hi hc _ hv =>
    (tBlockIndented_suffix hv).trans ((glit_suffix hc).trans ((sIndent_suffix hi).trans
      ((tBlockIndented_suffix hk).trans (glit_suffix hl))))
  | .explicitEmpty _ _ _ _ _ hl _ hk => (tBlockIndented_suffix hk).trans (glit_suffix hl)
  | .implicitKeyNode _ _ _ _ _ _ _ hk hl hn =>
    (tBlockNode_suffix hn).trans ((glit_suffix hl).trans (tImplicitKey_suffix hk))
  | .implicitKeyEmpty _ _ _ _ _ _ hk hl hc =>
    (sslComments_suffix hc).trans ((glit_suffix hl).trans (tImplicitKey_suffix hk))
  | .emptyKeyNode _ _ _ _ _ hl hn => (tBlockNode_suffix hn).trans (glit_suffix hl)
  | .emptyKeyEmpty _ _ _ _ hl hc => (sslComments_suffix hc).trans (glit_suffix hl)
lemma tBlockMapEntries_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TBlockMapEntries n s m ev → m.chars <:+ s.chars
  | .single _ _ _ _ _ hi he => (tBlockMapEntry_suffix he).trans (sIndent_suffix hi)
  | .cons _ _ _ _ _ _ _ hi he _ ht =>
    (tBlockMapEntries_suffix ht).trans ((tBlockMapEntry_suffix he).trans (sIndent_suffix hi))
lemma tCompactSeq_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TCompactSeq n s m ev → m.chars <:+ s.chars
  | .mk _ _ _ _ _ _ _ hl _ h ht =>
    (tCompactSeqTail_suffix ht).trans ((tBlockIndented_suffix h).trans (glit_suffix hl))
lemma tCompactSeqTail_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TCompactSeqTail n s m ev → m.chars <:+ s.chars
  | .nil _ _ => List.suffix_refl _
  | .cons _ _ _ _ _ _ _ _ hi hl _ h ht =>
    (tCompactSeqTail_suffix ht).trans
      ((tBlockIndented_suffix h).trans ((glit_suffix hl).trans (sIndent_suffix hi)))
lemma tCompactMap_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TCompactMap n s m ev → m.chars <:+ s.chars
  | .mk _ _ _ _ _ _ he ht => (tCompactMapTail_suffix ht).trans (tBlockMapEntry_suffix he)
lemma tCompactMapTail_suffix {n : Nat} {s m : SurfPos} {ev : List Event} :
    TCompactMapTail n s m ev → m.chars <:+ s.chars
  | .nil _ _ => List.suffix_refl _
  | .cons _ _ _ _ _ _ _ hi _ he ht =>
    (tCompactMapTail_suffix ht).trans ((tBlockMapEntry_suffix he).trans (sIndent_suffix hi))
end

lemma key_len {s u : SurfPos} {ev : List Event} (h : TImplicitKey s u ev) :
    u.chars.length ≤ s.chars.length := (tImplicitKey_suffix h).length_le

/-- A mapping entry consumes a character. -/
lemma mapEntry_len {n : Nat} {s m : SurfPos} {ev : List Event} (h : TBlockMapEntry n s m ev) :
    m.chars.length < s.chars.length := by
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hl _ hk hi hc _ hv =>
    have := glit_len hl; have := glit_len hc; have := (tBlockIndented_suffix hk).length_le
    have := (tBlockIndented_suffix hv).length_le; have := (sIndent_suffix hi).length_le; omega
  | explicitEmpty _ _ _ _ _ hl _ hk =>
    have := glit_len hl; have := (tBlockIndented_suffix hk).length_le; omega
  | implicitKeyNode _ _ _ _ _ _ _ hk hl hn =>
    have := glit_len hl; have := key_len hk; have := (tBlockNode_suffix hn).length_le; omega
  | implicitKeyEmpty _ _ _ _ _ _ hk hl hc =>
    have := glit_len hl; have := key_len hk; have := (sslComments_suffix hc).length_le; omega
  | emptyKeyNode _ _ _ _ _ hl hn =>
    have := glit_len hl; have := (tBlockNode_suffix hn).length_le; omega
  | emptyKeyEmpty _ _ _ _ hl hc =>
    have := glit_len hl; have := (sslComments_suffix hc).length_le; omega

/-! ## Property runs, one property at a time -/

/-- One node property: a tag or an anchor. -/
def Prop1 (a b : SurfPos) : Prop := SCNsTagProperty a b ∨ SCNsAnchorProperty a b

lemma prop1_hd {a b : SurfPos} (h : Prop1 a b) : Hd PropP a := by
  rcases h with h | h
  · obtain ⟨r, cl, rfl⟩ := tag_head h; exact ⟨_, _, _, rfl, Or.inr rfl⟩
  · obtain ⟨r, cl, rfl⟩ := anchor_head h; exact ⟨_, _, _, rfl, Or.inl rfl⟩

lemma prop1_col {a b : SurfPos} (h : Prop1 a b) : 1 ≤ b.col := by
  rcases h with h | h
  · have := tag_col h; omega
  · have := anchor_col h; omega

lemma prop1_det {a b₁ b₂ : SurfPos} (h₁ : Prop1 a b₁) (h₂ : Prop1 a b₂) (t₁ : TagStop b₁)
    (t₂ : TagStop b₂) : b₁ = b₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact tag_det h₁ h₂ t₁ t₂
  · obtain ⟨r₁, c₁, e₁⟩ := tag_head h₁
    obtain ⟨r₂, c₂, e₂⟩ := anchor_head h₂
    rw [e₁] at e₂; cases e₂
  · obtain ⟨r₁, c₁, e₁⟩ := anchor_head h₁
    obtain ⟨r₂, c₂, e₂⟩ := tag_head h₂
    rw [e₁] at e₂; cases e₂
  · exact anchor_det h₁ h₂

/-- A property run is one property, or one property, a separator and a property of the other
kind; its events are those of the two spans. -/
lemma props_split {n : Nat} {c : YamlContext} {a P : SurfPos} {ev : List Event}
    (h : TCNsProperties n c a P ev) (hP : TagStop P) :
    ∃ P₁, TagStop P₁ ∧
      ((SCNsTagProperty a P₁ ∧ ((P₁ = P ∧ ev = tagEvents (span a P₁)) ∨
          (SSeparate n c P₁ (skipSep P₁) ∧ SCNsAnchorProperty (skipSep P₁) P ∧
            ev = tagEvents (span a P₁) ++ anchorEvents (span (skipSep P₁) P)))) ∨
       (SCNsAnchorProperty a P₁ ∧ ((P₁ = P ∧ ev = anchorEvents (span a P₁)) ∨
          (SSeparate n c P₁ (skipSep P₁) ∧ SCNsTagProperty (skipSep P₁) P ∧
            ev = anchorEvents (span a P₁) ++ tagEvents (span (skipSep P₁) P))))) := by
  cases h with
  | tagFirst _ u _ e₁ e₂ ht ho =>
    cases ho with
    | none => exact ⟨_, hP, Or.inl ⟨ht.1, Or.inl ⟨rfl, by rw [ht.2]; simp⟩⟩⟩
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsAnchorProperty u P e₂› with
      | mk _ v _ _ _ hs' ha =>
        have hh := sep_sepHead hs'.1 (by have := tag_col ht.1; omega)
        have hv := sep_det hs'.1 (anchor_sepStop ha.1)
        subst hv
        exact ⟨u, sepHead_tagStop hh, Or.inl ⟨ht.1, Or.inr ⟨hs'.1, ha.1, by
          rw [ht.2, ha.2, hs'.2]; simp⟩⟩⟩
  | anchorFirst _ u _ e₁ e₂ ha ho =>
    cases ho with
    | none => exact ⟨_, hP, Or.inr ⟨ha.1, Or.inl ⟨rfl, by rw [ha.2]; simp⟩⟩⟩
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsTagProperty u P e₂› with
      | mk _ v _ _ _ hs' ht =>
        have hh := sep_sepHead hs'.1 (by have := anchor_col ha.1; omega)
        have hv := sep_det hs'.1 (tag_sepStop ht.1)
        subst hv
        exact ⟨u, sepHead_tagStop hh, Or.inr ⟨ha.1, Or.inr ⟨hs'.1, ht.1, by
          rw [ha.2, ht.2, hs'.2]; simp⟩⟩⟩

/-- The run ending at `m₂` is the run ending at `m₁`, a separator and one more property. -/
def Ext (n : Nat) (c : YamlContext) (m₁ m₂ : SurfPos) : Prop :=
  SSeparate n c m₁ (skipSep m₁) ∧ Prop1 (skipSep m₁) m₂

/-- Two property runs from one place, in any two contexts: the same, or one extends the other. -/
lemma props_two {n₁ n₂ : Nat} {c₁ c₂ : YamlContext} {s m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (h₁ : TCNsProperties n₁ c₁ s m₁ ev₁) (h₂ : TCNsProperties n₂ c₂ s m₂ ev₂)
    (p₁ : TagStop m₁) (p₂ : TagStop m₂) :
    (m₁ = m₂ ∧ ev₁ = ev₂) ∨ Ext n₂ c₂ m₁ m₂ ∨ Ext n₁ c₁ m₂ m₁ := by
  obtain ⟨u₁, t₁, r₁⟩ := props_split h₁ p₁
  obtain ⟨u₂, t₂, r₂⟩ := props_split h₂ p₂
  rcases r₁ with ⟨a₁, r₁⟩ | ⟨a₁, r₁⟩ <;> rcases r₂ with ⟨a₂, r₂⟩ | ⟨a₂, r₂⟩
  · cases tag_det a₁ a₂ t₁ t₂
    rcases r₁ with ⟨rfl, rfl⟩ | ⟨s₁, b₁, rfl⟩ <;> rcases r₂ with ⟨rfl, rfl⟩ | ⟨s₂, b₂, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨s₂, Or.inr b₂⟩)
    · exact Or.inr (Or.inr ⟨s₁, Or.inr b₁⟩)
    · cases anchor_det b₁ b₂; exact Or.inl ⟨rfl, rfl⟩
  · exfalso
    obtain ⟨r₁, c₁, e₁⟩ := tag_head a₁
    obtain ⟨r₂, c₂, e₂⟩ := anchor_head a₂
    rw [e₁] at e₂; cases e₂
  · exfalso
    obtain ⟨r₁, c₁, e₁⟩ := anchor_head a₁
    obtain ⟨r₂, c₂, e₂⟩ := tag_head a₂
    rw [e₁] at e₂; cases e₂
  · cases anchor_det a₁ a₂
    rcases r₁ with ⟨rfl, rfl⟩ | ⟨s₁, b₁, rfl⟩ <;> rcases r₂ with ⟨rfl, rfl⟩ | ⟨s₂, b₂, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨s₂, Or.inl b₂⟩)
    · exact Or.inr (Or.inr ⟨s₁, Or.inl b₁⟩)
    · cases tag_det b₁ b₂ p₁ p₂; exact Or.inl ⟨rfl, rfl⟩

/-- One property is a property run, in any context. -/
lemma prop1_props {n : Nat} {c : YamlContext} {a b : SurfPos} (h : Prop1 a b) :
    ∃ ev, TCNsProperties n c a b ev := by
  rcases h with h | h
  · exact ⟨_, .tagFirst _ _ _ _ _ ⟨h, rfl⟩ (.none _)⟩
  · exact ⟨_, .anchorFirst _ _ _ _ _ ⟨h, rfl⟩ (.none _)⟩

/-- A flow node that starts with a property: properties and a content, or properties alone. -/
lemma flow_props_split {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) (hp : Hd PropP s) :
    (∃ P s₂ ev₁ ev₂, TCNsProperties n c s P ev₁ ∧ SSeparate n c P s₂ ∧
      (c = .flowOut → TopTabOk n P s₂) ∧ TFlowContent n c s₂ m ev₂ ∧ ev = ev₁ ++ ev₂) ∨
    TCNsProperties n c s m ev := by
  cases h with
  | alias _ _ _ _ _ ha =>
    obtain ⟨r, cl, rfl⟩ := alias_head ha.1
    exact (hp.clash ⟨_, _, _, rfl, rfl⟩ (P := PropP) (Q := fun ch _ => ch = '*')
      (fun _ _ p q => by subst q; rcases p with p | p <;> cases p)).elim
  | content _ _ _ _ _ hc =>
    exact (hp.clash (contentHead_flowHead (content_head hc)) fun _ _ p q => q.2 p).elim
  | propsContent _ _ _ P s₂ _ ev₁ ev₂ h0 h1 h2 h3 => exact Or.inl ⟨P, s₂, ev₁, ev₂, h0, h1, h2, h3, rfl⟩
  | propsEmpty _ _ _ _ _ h0 => exact Or.inr h0

/-! ## A key that starts with a property -/

/-- An `ns-char` that is not a property's and not a block scalar's indicator. -/
def KN (ch : Char) (r : List Char) : Prop := NsP ch r ∧ ¬ BarP ch r

lemma sepInLine_whites {a b : SurfPos} (h : SSeparateInLine a b) : GStar SSWhite a b := by
  cases h with
  | whites _ _ hw => cases hw with | mk => exact .cons _ _ _ ‹_› ‹_›
  | startOfLine => exact .nil _

lemma whites_land {a y : SurfPos} (h : GStar SSWhite a y) (hy : Hd NsP y) : y = skipSep a := by
  rw [gstar_sswhite_skip h, skipSep_stop (nsP_sepStop hy)]

lemma propP_kn {ch : Char} {r : List Char} (h : PropP ch r) : KN ch r :=
  ⟨propP_ns h, by rcases h with rfl | rfl <;> simp [BarP]⟩

/-- A key that starts with a property stays on its line: each of its (at most two) properties is
followed, behind white space, by an `ns-char` that is no `|` or `>`. -/
def KeyLine (Q : SurfPos) : Prop :=
  ∃ P₁ y₁, Prop1 Q P₁ ∧ TagStop P₁ ∧ GStar SSWhite P₁ y₁ ∧ Hd KN y₁ ∧
    (Hd PropP y₁ → ∃ P₂ y₂, Prop1 y₁ P₂ ∧ TagStop P₂ ∧ GStar SSWhite P₂ y₂ ∧ Hd KN y₂)

lemma keyLine_of {Q P y : SurfPos} {ev : List Event} (h : TCNsProperties 0 .blockKey Q P ev)
    (hP : TagStop P) (hw : GStar SSWhite P y) (hy : Hd (fun ch r => KN ch r ∧ ¬ PropP ch r) y) :
    KeyLine Q := by
  have hk : Hd KN y := hy.mono fun _ _ h => h.1
  have np : Hd PropP y → False := fun hp => hy.clash hp fun _ _ a b => a.2 b
  obtain ⟨P₁, t₁, r⟩ := props_split h hP
  have fin : ∀ {X : SurfPos}, Prop1 Q P₁ → (P₁ = P ∨ (SSeparate 0 .blockKey P₁ (skipSep P₁) ∧
      Prop1 (skipSep P₁) P)) → KeyLine Q := by
    intro X h1 r
    rcases r with rfl | ⟨hs, h2⟩
    · exact ⟨_, y, h1, hP, hw, hk, fun hp => (np hp).elim⟩
    · have hs' : SSeparateInLine P₁ (skipSep P₁) := hs
      exact ⟨P₁, _, h1, t₁, sepInLine_whites hs', (prop1_hd h2).mono fun _ _ => propP_kn,
        fun _ => ⟨P, y, h2, hP, hw, hk⟩⟩
  rcases r with ⟨a, r⟩ | ⟨a, r⟩
  · exact fin (X := Q) (Or.inl a) (r.imp (·.1) fun r => ⟨r.1, Or.inr r.2.1⟩)
  · exact fin (X := Q) (Or.inr a) (r.imp (·.1) fun r => ⟨r.1, Or.inl r.2.1⟩)

lemma key_props {Q u : SurfPos} {ev : List Event} (hk : TImplicitKey Q u ev)
    (hc : colonAt u = true) (hp : Hd PropP Q) : KeyLine Q := by
  cases hk with
  | yamlKey _ _ _ hpl _ =>
    exact (hp.clash (contentHead_flowHead (plain_contentHead hpl)) fun _ _ p q => q.2 p).elim
  | jsonKey _ s₁ _ _ hn ho =>
    rcases flow_props_split hn hp with ⟨P, s₂, ev₁, ev₂, h0, h1, -, h3, -⟩ | h0
    · have h1' : SSeparateInLine P s₂ := h1
      refine keyLine_of h0 (sepHead_tagStop (sep_sepHead h1 (props_col h0))) (sepInLine_whites h1')
        ((contentHead_flowHead (content_head h3)).mono fun _ _ h => ⟨⟨flowP_ns h.1, ?_⟩, h.2⟩)
      rintro (rfl | rfl)
      · exact h.1.2.2.1 rfl
      · exact h.1.2.2.2.1 rfl
    · have hw : GStar SSWhite s₁ u := by
        cases ho with
        | none => exact .nil _
        | some _ h => exact sepInLine_whites h
      refine keyLine_of h0 (keyFollow_tagStop ⟨u, ho, hc⟩ (props_col h0)) hw
        ((colonAt_iff.mp hc).mono fun _ _ h => ?_)
      obtain ⟨rfl, -⟩ := h
      exact ⟨⟨⟨by decide, by decide⟩, by simp [BarP]⟩, by simp [PropP]⟩

/-! ## The node step: the body behind the properties -/

lemma nodeStop_bstop {n : Nat} {c : YamlContext} {q : SurfPos} (h : NodeStop n c q) : BStopAt n q :=
  h.imp id (·.1)

lemma bstop_mono {n k : Nat} {q : SurfPos} (h : BStopAt n q) (hk : n ≤ k) : BStopAt k q :=
  h.imp id fun h => by omega

lemma nodeStop_seqStop {n : Nat} {c : YamlContext} {m' : Nat} {q : SurfPos} (h : NodeStop n c q) :
    SeqStop (seqSpaces n c + m') q := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (Or.inl h)
  · by_cases hc : c = .blockOut
    · subst hc
      simp only [seqSpaces]
      by_cases hlt : q.col < n - 1 + m'
      · exact Or.inl (Or.inr hlt)
      · refine Or.inr ⟨by omega, ?_⟩
        cases hd : dashAt q with
        | false => rfl
        | true => exact (h2 ⟨rfl, by omega, hd⟩).elim
    · have : seqSpaces n c = n := by cases c <;> simp_all [seqSpaces]
      rw [this]; exact Or.inl (Or.inr (by omega))

lemma dash_not_stop {n : Nat} {c : YamlContext} {m' : Nat} {Q : SurfPos} (hd : Hd (IndP '-') Q)
    (hc : Q.col = seqSpaces n c + m') : ¬ NodeStop n c Q := by
  rintro (h | ⟨h1, h2⟩)
  · exact hd.ne_nil h
  · by_cases hb : c = .blockOut
    · subst hb; simp only [seqSpaces] at hc
      exact h2 ⟨rfl, by omega, dashAt_iff.mpr hd⟩
    · have : seqSpaces n c = n := by cases c <;> simp_all [seqSpaces]
      omega

lemma sindent_det {k : Nat} {a b b' : SurfPos} (h : SIndent k a b) (h' : SIndent k a b') :
    b = b' := by
  induction h with
  | zero => cases h'; rfl
  | succ n rest col s' _ ih => cases h' with | succ _ _ _ _ h'' => exact ih h''

lemma seqEntries_first {k : Nat} {s m : SurfPos} {ev : List Event} (h : TBlockSeqEntries k s m ev) :
    ∃ x, SIndent k s x ∧ Hd (IndP '-') x := by
  cases h with
  | single _ _ s₁ _ _ _ _ hi hl hn hb => exact ⟨s₁, hi, dash_dashAt hl hn hb⟩
  | cons _ _ s₁ _ _ _ _ _ hi hl hn hb _ => exact ⟨s₁, hi, dash_dashAt hl hn hb⟩

lemma mapEntries_first {k : Nat} {s m : SurfPos} {ev : List Event} (h : TBlockMapEntries k s m ev) :
    ∃ x m' ev', SIndent k s x ∧ TBlockMapEntry k x m' ev' := by
  cases h with
  | single _ _ s₁ _ _ hi he => exact ⟨s₁, _, _, hi, he⟩
  | cons _ _ s₁ _ _ _ _ hi he _ _ => exact ⟨s₁, _, _, hi, he⟩

/-- A mapping entry starts with a `?` or `:` indicator, or with an implicit key in front of its
`:`. -/
lemma entry_cases {k : Nat} {x m : SurfPos} {ev : List Event} (h : TBlockMapEntry k x m ev) :
    Hd (fun ch r => IndP '?' ch r ∨ IndP ':' ch r) x ∨
      ∃ u ev₁, TImplicitKey x u ev₁ ∧ colonAt u = true := by
  have q : ∀ {s₁ : SurfPos}, GLit '?' x s₁ → BlockQuestionAt s₁ →
      Hd (fun ch r => IndP '?' ch r ∨ IndP ':' ch r) x := by
    intro s₁ hl hq
    cases hl with
    | mk rest col =>
      refine ⟨_, _, _, rfl, Or.inl ⟨rfl, ?_⟩⟩
      have := hq.2
      cases rest with
      | nil => rfl
      | cons d r =>
        simp only [List.head?_cons, Option.all_some, isBlankBool, isWhiteSpaceBool, isSpaceBool,
          isTabBool, isLineBreakBool, isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true,
          beq_iff_eq] at this
        simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq]
        rcases this with (h | h) | (h | h) <;> simp [h]
  have cn : ∀ {a s₁ : SurfPos}, GLit ':' a s₁ → SepHead s₁ → Hd (IndP ':') a := by
    intro a s₁ hl hq
    cases hl with
    | mk rest col => exact ⟨_, _, _, rfl, rfl, sepHead_blank hq (by simp)⟩
  have cm : ∀ {a s₁ s₂ : SurfPos}, GLit ':' a s₁ → SSLComments s₁ s₂ → Hd (IndP ':') a := by
    intro a s₁ s₂ hl hc
    refine cn hl ?_
    rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
    · cases hl; simp at h0
    · exact hh
  cases h with
  | explicit _ _ _ _ _ _ _ _ _ hl hq => exact Or.inl (q hl hq)
  | explicitEmpty _ _ _ _ _ hl hq => exact Or.inl (q hl hq)
  | implicitKeyNode _ _ _ _ _ _ _ hk hl hn =>
    exact Or.inr ⟨_, _, hk, colonAt_iff.mpr (cn hl (node_sepHead hn (by cases hl; simp)))⟩
  | implicitKeyEmpty _ _ _ _ _ _ hk hl hc => exact Or.inr ⟨_, _, hk, colonAt_iff.mpr (cm hl hc)⟩
  | emptyKeyNode _ _ _ _ _ hl hn =>
    exact Or.inl ((cn hl (node_sepHead hn (by cases hl; simp))).mono fun _ _ => Or.inr)
  | emptyKeyEmpty _ _ _ _ hl hc => exact Or.inl ((cm hl hc).mono fun _ _ => Or.inr)

lemma hd_notProp {P : Char → List Char → Prop} {s : SurfPos} (h : Hd P s)
    (f : ∀ ch r, P ch r → ch ≠ '&' ∧ ch ≠ '!') : NotProp s := by
  obtain ⟨ch, r, cl, rfl, p⟩ := h
  exact f _ _ p

lemma scl_head {n : Nat} {Q m : SurfPos} (h : SCLLiteral n Q m ∨ SCLFolded n Q m) : Hd BarP Q := by
  rcases h with h | h <;> cases h
  · exact ⟨_, _, _, rfl, Or.inl rfl⟩
  · exact ⟨_, _, _, rfl, Or.inr rfl⟩

lemma bar_dash {ch : Char} {r : List Char} (h : BarP ch r) (h' : IndP '-' ch r) : False := by
  obtain ⟨rfl, -⟩ := h'; rcases h with h | h <;> cases h

lemma bar_map {ch : Char} {r : List Char} (h : BarP ch r) (h' : MapP ch r) : False := by
  rcases h' with h' | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rcases h with rfl | rfl
    · exact h'.2.2.1 rfl
    · exact h'.2.2.2.1 rfl
  · rcases h with h | h <;> cases h
  · rcases h with h | h <;> cases h

lemma flow_ind {d ch : Char} {r : List Char} (h : FlowP ch r) (h' : IndP d ch r)
    (hd : d = '-' ∨ d = ':' ∨ d = '?') : False := by
  obtain ⟨rfl, hb⟩ := h'
  rw [h.2.2.2.2 hd] at hb; cases hb

lemma dash_map {ch : Char} {r : List Char} (h : IndP '-' ch r) (h' : MapP ch r) : False := by
  rcases h' with h' | h' | h'
  · exact flow_ind h' h (Or.inl rfl)
  · obtain ⟨rfl, -⟩ := h; cases h'.1
  · obtain ⟨rfl, -⟩ := h; cases h'.1

lemma prop_ind {d ch : Char} {r : List Char} (h : PropP ch r) (h' : IndP d ch r)
    (hd : d = '-' ∨ d = ':' ∨ d = '?') : False :=
  flow_ind (propP_flow h) h' hd

lemma prop_bar {ch : Char} {r : List Char} (h : PropP ch r) (h' : BarP ch r) : False := by
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;> cases h'

/-- What a block node is behind its properties: a block scalar, or the entries of a sequence or
of a mapping, from a line's start `s₂` no longer than `len`. -/
def Body (n : Nat) (c : YamlContext) (len : Nat) (Q m : SurfPos) (ev : List Event) : Prop :=
  (n ≤ Q.col ∧ (SCLLiteral n Q m ∨ SCLFolded n Q m) ∧ ev = []) ∨
  (∃ m' s₂, s₂.col = 0 ∧ s₂.chars.length ≤ len ∧ SIndent (seqSpaces n c + m') s₂ Q ∧
    TBlockSeqEntries (seqSpaces n c + m') s₂ m ev) ∨
  (∃ m' s₂, s₂.col = 0 ∧ s₂.chars.length ≤ len ∧ SIndent (n + m') s₂ Q ∧
    TBlockMapEntries (n + m') s₂ m ev)

lemma seq_head_at {k : Nat} {s₂ Q m : SurfPos} {ev : List Event} (hi : SIndent k s₂ Q)
    (h : TBlockSeqEntries k s₂ m ev) : Hd (IndP '-') Q := by
  obtain ⟨x, hx, hd⟩ := seqEntries_first h
  cases sindent_det hi hx; exact hd

lemma map_entry_at {k : Nat} {s₂ Q m : SurfPos} {ev : List Event} (hi : SIndent k s₂ Q)
    (h : TBlockMapEntries k s₂ m ev) : ∃ m' ev', TBlockMapEntry k Q m' ev' := by
  obtain ⟨x, m', ev', hx, he⟩ := mapEntries_first h
  cases sindent_det hi hx; exact ⟨m', ev', he⟩

lemma body_not_stop {n : Nat} {c : YamlContext} {len : Nat} {Q m : SurfPos} {ev : List Event}
    (h : Body n c len Q m ev) : ¬ NodeStop n c Q := by
  rcases h with ⟨hq, b, -⟩ | ⟨k, s₂, c₂, -, i, e⟩ | ⟨k, s₂, c₂, -, i, e⟩
  · exact fun f => bstop_absurd (nodeStop_bstop f) (scl_head b).ne_nil hq
  · exact dash_not_stop (m' := k) (seq_head_at i e) (by have := sindent_col i; omega)
  · obtain ⟨_, _, he⟩ := map_entry_at i e
    exact fun f => bstop_absurd (nodeStop_bstop f) (mapEntry_head he).ne_nil
      (by have := sindent_col i; omega)

lemma body_det {n : Nat} {c : YamlContext} {len : Nat} {Q m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (HS : ∀ k s₂, s₂.chars.length ≤ len → BSeqEntriesDet k s₂)
    (HM : ∀ k s₂, s₂.chars.length ≤ len → BMapEntriesDet k s₂)
    (h₁ : Body n c len Q m₁ ev₁) (h₂ : Body n c len Q m₂ ev₂)
    (f₁ : NodeStop n c (skipSep m₁)) (f₂ : NodeStop n c (skipSep m₂)) :
    skipSep m₁ = skipSep m₂ ∧ ev₁ = ev₂ := by
  rcases h₁ with ⟨-, b₁, rfl⟩ | ⟨k₁, s₁, c₁, l₁, i₁, e₁⟩ | ⟨k₁, s₁, c₁, l₁, i₁, e₁⟩ <;>
    rcases h₂ with ⟨-, b₂, rfl⟩ | ⟨k₂, s₂, c₂, l₂, i₂, e₂⟩ | ⟨k₂, s₂, c₂, l₂, i₂, e₂⟩
  · exact ⟨blockScalar_det b₁ b₂ (nodeStop_bstop f₁) (nodeStop_bstop f₂), rfl⟩
  · exact ((scl_head b₁).clash (seq_head_at i₂ e₂) fun _ _ => bar_dash).elim
  · obtain ⟨_, _, he⟩ := map_entry_at i₂ e₂
    exact ((scl_head b₁).clash (mapEntry_head he) fun _ _ => bar_map).elim
  · exact ((scl_head b₂).clash (seq_head_at i₁ e₁) fun _ _ => bar_dash).elim
  · have := sindent_col i₁; have := sindent_col i₂
    have hk : k₁ = k₂ := by omega
    subst hk
    cases sindent_inj i₁ i₂
    exact HS _ _ l₁ c₁ e₁ e₂ (nodeStop_seqStop f₁) (nodeStop_seqStop f₂)
  · obtain ⟨_, _, he⟩ := map_entry_at i₂ e₂
    exact ((seq_head_at i₁ e₁).clash (mapEntry_head he) fun _ _ => dash_map).elim
  · obtain ⟨_, _, he⟩ := map_entry_at i₁ e₁
    exact ((scl_head b₂).clash (mapEntry_head he) fun _ _ => bar_map).elim
  · obtain ⟨_, _, he⟩ := map_entry_at i₁ e₁
    exact ((seq_head_at i₂ e₂).clash (mapEntry_head he) fun _ _ => dash_map).elim
  · have := sindent_col i₁; have := sindent_col i₂
    have hk : k₁ = k₂ := by omega
    subst hk
    cases sindent_inj i₁ i₂
    exact HM _ _ l₁ c₁ e₁ e₂ (bstop_mono (nodeStop_bstop f₁) (by omega))
      (bstop_mono (nodeStop_bstop f₂) (by omega))

/-- A mapping entry is not also a flow node that ends its line under the block follow. -/
lemma entry_vs_flow {n k : Nat} {x m m₀ t : SurfPos} {ev ev' : List Event}
    (he : TBlockMapEntry k x m ev) (hn : TFlowNode n .flowOut x m₀ ev') (hcom : SSLComments m₀ t)
    (hb : BStopAt n (skipSep t)) (hx : n ≤ x.col) : False := by
  rcases entry_cases he with h | ⟨u, ev₁, hk, hc⟩
  · exact (flowNode_head hn).clash h fun _ _ p q => by
      rcases q with q | q
      · exact flow_ind p q (Or.inr (Or.inr rfl))
      · exact flow_ind p q (Or.inr (Or.inl rfl))
  · exact key_not_flowInBlock hk hc hx hn hcom hb

lemma body_vs_flow {n : Nat} {c : YamlContext} {len : Nat} {Q m m₀ t : SurfPos}
    {ev ev' : List Event} (h : Body n c len Q m ev) (hn : TFlowNode n .flowOut Q m₀ ev')
    (hcom : SSLComments m₀ t) (hb : BStopAt n (skipSep t)) (hq : n ≤ Q.col) : False := by
  rcases h with ⟨-, b, -⟩ | ⟨k, s₂, c₂, -, i, e⟩ | ⟨k, s₂, c₂, -, i, e⟩
  · exact (flowNode_head hn).clash (scl_head b) fun _ _ p q => by
      rcases q with rfl | rfl
      · exact p.2.2.1 rfl
      · exact p.2.2.2.1 rfl
  · exact (flowNode_head hn).clash (seq_head_at i e) fun _ _ p q => flow_ind p q (Or.inl rfl)
  · obtain ⟨_, _, he⟩ := map_entry_at i e
    exact entry_vs_flow he hn hcom hb hq

/-- A body that starts with a property is a mapping whose first key has it. -/
lemma body_propKey {n : Nat} {c : YamlContext} {len : Nat} {Q m : SurfPos} {ev : List Event}
    (h : Body n c len Q m ev) (hp : Hd PropP Q) : KeyLine Q := by
  rcases h with ⟨-, b, -⟩ | ⟨k, s₂, c₂, -, i, e⟩ | ⟨k, s₂, c₂, -, i, e⟩
  · exact (hp.clash (scl_head b) fun _ _ => prop_bar).elim
  · exact (hp.clash (seq_head_at i e) fun _ _ p q => prop_ind p q (Or.inl rfl)).elim
  · obtain ⟨_, _, he⟩ := map_entry_at i e
    rcases entry_cases he with h | ⟨u, ev₁, hk, hc⟩
    · exact (hp.clash h fun _ _ p q => by
        rcases q with q | q
        · exact prop_ind p q (Or.inr (Or.inr rfl))
        · exact prop_ind p q (Or.inr (Or.inl rfl))).elim
    · exact key_props hk hc hp

/-- The same, keeping the key: for the flow reading that shares its properties. -/
lemma body_key {n : Nat} {c : YamlContext} {len : Nat} {Q m : SurfPos} {ev : List Event}
    (h : Body n c len Q m ev) (hp : Hd PropP Q) :
    ∃ u ev₁, TImplicitKey Q u ev₁ ∧ colonAt u = true := by
  rcases h with ⟨-, b, -⟩ | ⟨k, s₂, c₂, -, i, e⟩ | ⟨k, s₂, c₂, -, i, e⟩
  · exact (hp.clash (scl_head b) fun _ _ => prop_bar).elim
  · exact (hp.clash (seq_head_at i e) fun _ _ p q => prop_ind p q (Or.inl rfl)).elim
  · obtain ⟨_, _, he⟩ := map_entry_at i e
    rcases entry_cases he with h | h
    · exact (hp.clash h fun _ _ p q => by
        rcases q with q | q
        · exact prop_ind p q (Or.inr (Or.inr rfl))
        · exact prop_ind p q (Or.inr (Or.inl rfl))).elim
    · exact h

/-! ## The node step: the shapes of a block node -/

/-- What follows a block node's properties: a comment to the line's end, or a `|` / `>`. -/
def After (P : SurfPos) : Prop := (∃ t, SSLComments P t) ∨ Hd BarP (skipSep P)

lemma after_clash {P y : SurfPos} (h : After P) (hw : GStar SSWhite P y) (hy : Hd KN y)
    (hcol : 1 ≤ P.col) : False := by
  rcases h with ⟨t, hc⟩ | hb
  · exact comments_whites_clash hc hcol hw (hy.mono fun _ _ h => h.1)
  · rw [← whites_land hw (hy.mono fun _ _ h => h.1)] at hb
    exact hy.clash hb fun _ _ p q => p.2 q

/-- A block node from `s`, read at `skipSep s`: empty, a flow node, a body, or properties and a
body. -/
def NodeShape (n : Nat) (c : YamlContext) (s m : SurfPos) (ev : List Event) : Prop :=
  (SSLComments s m ∧ ev = []) ∨
  (n ≤ (skipSep s).col ∧ ∃ m₀, TFlowNode n .flowOut (skipSep s) m₀ ev ∧ SSLComments m₀ m) ∨
  Body n c s.chars.length (skipSep s) m ev ∨
  (n ≤ (skipSep s).col ∧ ∃ P ev₁ ev₂, TCNsProperties n c (skipSep s) P ev₁ ∧ TagStop P ∧
    ev = ev₁ ++ ev₂ ∧ Body n c s.chars.length (skipSep P) m ev₂ ∧ After P)

lemma barP_ns {ch : Char} {r : List Char} (h : BarP ch r) : NsP ch r := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩

lemma optSepProps_cases {n : Nat} {c : YamlContext} {s s₁ : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s s₁ ev) :
    (s₁ = s ∧ ev = []) ∨ (SSeparate n c s (skipSep s) ∧ TCNsProperties n c (skipSep s) s₁ ev) := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some _ _ _ h =>
    cases h with
    | mk _ a _ e₁ e₂ hsep hp =>
      have e := sep_det hsep.1 (nsP_sepStop ((props_hd hp).mono fun _ _ => propP_ns))
      subst e
      rw [hsep.2]
      exact Or.inr ⟨hsep.1, hp⟩

lemma optPropsSep_cases {n : Nat} {c : YamlContext} {s₁ s₂ : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s₁ s₂ ev) :
    (s₂ = s₁ ∧ ev = []) ∨ ∃ P, TCNsProperties n c s₁ P ev ∧ SSeparate n c P s₂ := by
  cases h with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some _ _ _ h =>
    cases h with
    | mk _ P _ e₁ e₂ hp hsep =>
      rw [hsep.2, List.append_nil]
      exact Or.inr ⟨P, hp, hsep.1⟩

lemma scalar_shape {n : Nat} {c : YamlContext} {s s₁ s₂ m : SurfPos} {ev : List Event}
    (hs : n ≤ s.col) (hsep : SSeparate n c s s₁)
    (ho : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s₁ s₂ ev)
    (hsc : SCLLiteral n s₂ m ∨ SCLFolded n s₂ m) : NodeShape n c s m ev := by
  have hbar := scl_head hsc
  have st₂ : SepStop s₂ := nsP_sepStop (hbar.mono fun _ _ => barP_ns)
  rcases optPropsSep_cases ho with ⟨rfl, rfl⟩ | ⟨P, hp, hsep2⟩
  · have e := sep_det hsep st₂
    subst e
    exact Or.inr (Or.inr (Or.inl (Or.inl ⟨sep_ge hsep hs, hsc, rfl⟩)))
  · have e₁ := sep_det hsep (nsP_sepStop ((props_hd hp).mono fun _ _ => propP_ns))
    subst e₁
    have e₂ := sep_det hsep2 st₂
    subst e₂
    have hL := sep_ge hsep hs
    exact Or.inr (Or.inr (Or.inr ⟨hL, P, ev, [], hp,
      sepHead_tagStop (sep_sepHead hsep2 (props_col hp)), by simp,
      Or.inl ⟨sep_ge hsep2 (props_ge hL hp), hsc, rfl⟩, Or.inr hbar⟩))

lemma entries_shape {n : Nat} {c : YamlContext} {k : Nat} {s s₁ s₂ x m : SurfPos}
    {ev1 ev2 : List Event} (hs : n ≤ s.col)
    (ho : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s s₁ ev1)
    (hc : SSLComments s₁ s₂) (hi : SIndent k s₂ x) (hx : Hd NsP x)
    (mk : ∀ len Q, s₂.chars.length ≤ len → s₂.col = 0 → SIndent k s₂ Q → Body n c len Q m ev2) :
    NodeShape n c s m (ev1 ++ ev2) := by
  obtain ⟨h0, e, -⟩ := indent_land (sslComments_end hc) hi hx
  have hi' : SIndent k s₂ (skipSep s₁) := by rw [sslComments_skip hc, ← e]; exact hi
  rcases optSepProps_cases ho with ⟨rfl, rfl⟩ | ⟨hsep, hp⟩
  · exact Or.inr (Or.inr (Or.inl (mk _ _ (sslComments_suffix hc).length_le h0 hi')))
  · have ts : TagStop s₁ := sepHead_tagStop (by
      rcases sslComments_shape' hc with ⟨-, h⟩ | h
      · have := props_col hp; omega
      · exact h)
    exact Or.inr (Or.inr (Or.inr ⟨sep_ge hsep hs, s₁, ev1, ev2, hp, ts, rfl,
      mk _ _ ((sslComments_suffix hc).trans ((tprops_suffix hp).trans
        (sSeparate_suffix hsep))).length_le h0 hi', Or.inl ⟨s₂, hc⟩⟩))

lemma node_shape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hs : n ≤ s.col)
    (h : TBlockNode n c s m ev) : NodeShape n c s m ev := by
  cases h with
  | blockLiteral _ _ _ _ _ _ _ hsep ho _ hl _ => exact scalar_shape hs hsep ho (Or.inl hl)
  | blockFolded _ _ _ _ _ _ _ hsep ho _ hl _ => exact scalar_shape hs hsep ho (Or.inr hl)
  | blockSeq _ _ m' _ _ s₂ _ _ _ ho hc he =>
    obtain ⟨x, hi, hd⟩ := seqEntries_first he
    exact entries_shape hs ho hc hi (hd.mono fun _ _ => indP_ns ⟨by decide, by decide⟩)
      fun len Q hl h0 hi' => Or.inr (Or.inl ⟨m', s₂, h0, hl, hi', he⟩)
  | blockMap _ _ m' _ _ s₂ _ _ _ ho hc he =>
    obtain ⟨x, _, _, hi, hen⟩ := mapEntries_first he
    exact entries_shape hs ho hc hi ((mapEntry_head hen).mono fun _ _ => mapP_ns)
      fun len Q hl h0 hi' => Or.inr (Or.inr ⟨m', s₂, h0, hl, hi', he⟩)
  | flowInBlock _ _ _ s₁ s₂ _ _ hsep _ hn hc =>
    have e := sep_det hsep (nsP_sepStop ((flowNode_head hn).mono fun _ _ => flowP_ns))
    subst e
    exact Or.inr (Or.inl ⟨sep_ge hsep hs, s₂, hn, hc⟩)
  | emptyNode _ _ _ _ hc => exact Or.inl ⟨hc, rfl⟩

/-- A flow node ending its line is not also properties and a body. -/
lemma flow_vs_props {n : Nat} {c : YamlContext} {len : Nat} {L m₀ m P m' : SurfPos}
    {ev ev₁ ev₂ : List Event} (hL : n ≤ L.col) (hn : TFlowNode n .flowOut L m₀ ev)
    (hcom : SSLComments m₀ m) (hb : NodeStop n c (skipSep m))
    (hp : TCNsProperties n c L P ev₁) (tP : TagStop P)
    (hbody : Body n c len (skipSep P) m' ev₂) : False := by
  rcases flow_props_split hn (props_hd hp) with ⟨P', s₂, e₁, e₂, h0, h1, h2, h3, -⟩ | h0
  · have t' := sepHead_tagStop (sep_sepHead h1 (props_col h0))
    have es : s₂ = skipSep P' := sep_det h1 (contentHead_sepStop (content_head h3))
    rcases props_two hp h0 tP t' with ⟨rfl, -⟩ | ⟨hs', h1'⟩ | ⟨hs', h1'⟩
    · subst es
      exact body_vs_flow hbody (.content _ _ _ _ _ h3) hcom (nodeStop_bstop hb)
        (sep_ge h1 (props_ge hL h0))
    · obtain ⟨u, ev_k, hk, hc⟩ := body_key hbody (prop1_hd h1')
      obtain ⟨e, hpp⟩ := prop1_props (n := n) (c := .flowOut) h1'
      exact key_not_flowInBlock hk hc (sep_ge hs' (props_ge hL hp))
        (.propsContent _ _ _ _ _ _ _ _ hpp h1 h2 h3) hcom (nodeStop_bstop hb)
    · subst es
      exact (prop1_hd h1').clash (contentHead_flowHead (content_head h3)) fun _ _ p q => q.2 p
  · have t' : TagStop m₀ := sepHead_tagStop (by
      rcases sslComments_shape' hcom with ⟨-, h⟩ | h
      · have := props_col h0; omega
      · exact h)
    have hb' : NodeStop n c (skipSep m₀) := by rw [sslComments_skip hcom]; exact hb
    rcases props_two hp h0 tP t' with ⟨rfl, -⟩ | ⟨hs', h1'⟩ | ⟨hs', h1'⟩
    · exact body_not_stop hbody hb'
    · obtain ⟨P₁, y₁, p1, t1, hw, hy, -⟩ := body_propKey hbody (prop1_hd h1')
      cases prop1_det p1 h1' t1 t'
      exact comments_whites_clash hcom (props_col h0) hw (hy.mono fun _ _ h => h.1)
    · exact bstop_absurd (nodeStop_bstop hb') (prop1_hd h1').ne_nil (sep_ge hs' (props_ge hL h0))

/-- A body that starts at a property is not also that property and a body behind it. -/
lemma body_vs_props {n n' : Nat} {c c' : YamlContext} {len : Nat} {L m P : SurfPos}
    {ev ev₁ : List Event} (hbody : Body n c len L m ev) (hp : TCNsProperties n' c' L P ev₁)
    (tP : TagStop P) (haft : After P) : False := by
  obtain ⟨P₁, y₁, p1, t1, hw, hy, h2⟩ := body_propKey hbody (props_hd hp)
  obtain ⟨P₁', t₁', r⟩ := props_split hp tP
  have fin : Prop1 L P₁' → (P₁' = P ∨ (SSeparate n' c' P₁' (skipSep P₁') ∧
      Prop1 (skipSep P₁') P)) → False := by
    intro q r
    cases prop1_det p1 q t1 t₁'
    rcases r with rfl | ⟨-, q2⟩
    · exact after_clash haft hw hy (prop1_col q)
    · have e := whites_land hw (hy.mono fun _ _ h => h.1)
      subst e
      obtain ⟨P₂, y₂, p2, t2, hw2, hy2⟩ := h2 (prop1_hd q2)
      cases prop1_det p2 q2 t2 tP
      exact after_clash haft hw2 hy2 (prop1_col q2)
  rcases r with ⟨a, r⟩ | ⟨a, r⟩
  · exact fin (Or.inl a) (r.imp (·.1) fun r => ⟨r.1, Or.inr r.2.1⟩)
  · exact fin (Or.inr a) (r.imp (·.1) fun r => ⟨r.1, Or.inl r.2.1⟩)

/-- The node step: a block node has one end and one trace under `NodeStop`, given the entries
rules from every line start no longer than the node's own. -/
lemma bNode_step {n : Nat} {c : YamlContext} {s : SurfPos}
    (HS : ∀ k s₂, s₂.chars.length ≤ s.chars.length → BSeqEntriesDet k s₂)
    (HM : ∀ k s₂, s₂.chars.length ≤ s.chars.length → BMapEntriesDet k s₂) : BNodeDet n c s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  have stopA : ∀ {m : SurfPos}, SSLComments s m → NodeStop n c (skipSep m) →
      NodeStop n c (skipSep s) := fun hc f => by rw [sslComments_skip hc]; exact f
  rcases node_shape hs h₁ with ⟨c₁, rfl⟩ | ⟨l₁, m₀₁, n₁, c₁⟩ | b₁ |
      ⟨l₁, P₁, e₁, e₁', p₁, t₁, rfl, b₁, a₁⟩ <;>
    rcases node_shape hs h₂ with ⟨c₂, rfl⟩ | ⟨l₂, m₀₂, n₂, c₂⟩ | b₂ |
      ⟨l₂, P₂, e₂, e₂', p₂, t₂, rfl, b₂, a₂⟩
  · exact ⟨by rw [← sslComments_skip c₁, ← sslComments_skip c₂], rfl⟩
  · exact (bstop_absurd (nodeStop_bstop (stopA c₁ f₁)) (flowNode_head n₂).ne_nil l₂).elim
  · exact (body_not_stop b₂ (stopA c₁ f₁)).elim
  · exact (bstop_absurd (nodeStop_bstop (stopA c₁ f₁)) (props_hd p₂).ne_nil l₂).elim
  · exact (bstop_absurd (nodeStop_bstop (stopA c₂ f₂)) (flowNode_head n₁).ne_nil l₁).elim
  · obtain ⟨rfl, rfl⟩ := flowNode_det_end l₁ n₁ n₂ (Or.inl ⟨m₁, c₁, nodeStop_bstop f₁⟩)
      (Or.inl ⟨m₂, c₂, nodeStop_bstop f₂⟩)
    exact ⟨by rw [← sslComments_skip c₁, ← sslComments_skip c₂], rfl⟩
  · exact (body_vs_flow b₂ n₁ c₁ (nodeStop_bstop f₁) l₁).elim
  · exact (flow_vs_props l₁ n₁ c₁ f₁ p₂ t₂ b₂).elim
  · exact (body_not_stop b₁ (stopA c₂ f₂)).elim
  · exact (body_vs_flow b₁ n₂ c₂ (nodeStop_bstop f₂) l₂).elim
  · exact body_det HS HM b₁ b₂ f₁ f₂
  · exact (body_vs_props b₁ p₂ t₂ a₂).elim
  · exact (bstop_absurd (nodeStop_bstop (stopA c₂ f₂)) (props_hd p₁).ne_nil l₁).elim
  · exact (flow_vs_props l₂ n₂ c₂ f₂ p₁ t₁ b₁).elim
  · exact (body_vs_props b₂ p₁ t₁ a₁).elim
  · rcases props_two p₁ p₂ t₁ t₂ with ⟨rfl, rfl⟩ | ⟨-, h1'⟩ | ⟨-, h1'⟩
    · obtain ⟨e, rfl⟩ := body_det HS HM b₁ b₂ f₁ f₂
      exact ⟨e, rfl⟩
    · obtain ⟨Pk, y, p, t, hw, hy, -⟩ := body_propKey b₁ (prop1_hd h1')
      cases prop1_det p h1' t t₂
      exact (after_clash a₂ hw hy (prop1_col h1')).elim
    · obtain ⟨Pk, y, p, t, hw, hy, -⟩ := body_propKey b₂ (prop1_hd h1')
      cases prop1_det p h1' t t₁
      exact (after_clash a₁ hw hy (prop1_col h1')).elim

/-! ## A key stays on its line: columns only grow -/

/-- The two key contexts, where separators and scalars are one-line. -/
def KeyCtx (c : YamlContext) : Prop := c = .blockKey ∨ c = .flowKey

lemma KeyCtx.inFlow {c : YamlContext} (h : KeyCtx c) : KeyCtx (inFlowCtx c) := by
  rcases h with rfl | rfl <;> exact Or.inr rfl

/-- `b` is at `a`'s column or behind it. -/
def ColLe (b a : SurfPos) : Prop := a.col ≤ b.col

lemma ColLe.trans {c b a : SurfPos} (h₁ : ColLe c b) (h₂ : ColLe b a) : ColLe c a :=
  Nat.le_trans h₂ h₁

lemma glit_cle {ch : Char} {a b : SurfPos} (h : GLit ch a b) : ColLe b a := by
  cases h; simp [ColLe]

lemma gopt_cle {P : SurfPos → SurfPos → Prop} (f : ∀ a b, P a b → ColLe b a) {a b : SurfPos}
    (h : GOpt P a b) : ColLe b a := by
  cases h with
  | none => exact Nat.le_refl _
  | some _ h => exact f _ _ h

lemma sepK_cle {n : Nat} {c : YamlContext} (hk : KeyCtx c) {a b : SurfPos} (h : SSeparate n c a b) :
    ColLe b a := by
  rcases hk with rfl | rfl <;> exact whites_col (sepInLine_whites h)

lemma alias_cle {a b : SurfPos} (h : SCNsAliasNode a b) : ColLe b a := by
  cases h with
  | mk =>
    have := gchar_run_col (gplus_star ‹GPlus (GChar isNsAnchorChar) _ _›)
    simp only [ColLe] at this ⊢; omega

lemma tprops_cle {n : Nat} {c : YamlContext} (hk : KeyCtx c) {a b : SurfPos} {ev : List Event}
    (h : TCNsProperties n c a b ev) : ColLe b a := by
  have t : ∀ {x y : SurfPos}, SCNsTagProperty x y → ColLe y x := fun h => by
    have := tag_col h; simp only [ColLe]; omega
  have an : ∀ {x y : SurfPos}, SCNsAnchorProperty x y → ColLe y x := fun h => by
    have := anchor_col h; simp only [ColLe]; omega
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    cases ho with
    | none => exact t ht.1
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsAnchorProperty _ _ _› with
      | mk _ _ _ _ _ hs ha => exact (an ha.1).trans ((sepK_cle hk hs.1).trans (t ht.1))
  | anchorFirst _ _ _ _ _ ha ho =>
    cases ho with
    | none => exact an ha.1
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsTagProperty _ _ _› with
      | mk _ _ _ _ _ hs ht => exact (t ht.1).trans ((sepK_cle hk hs.1).trans (an ha.1))

lemma star_cle {P : SurfPos → SurfPos → Prop} (f : ∀ a b, P a b → ColLe b a) {a b : SurfPos}
    (h : GStar P a b) : ColLe b a := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ h _ ih => exact ih.trans (f _ _ h)

lemma plain_cle {n : Nat} {c : YamlContext} (hk : KeyCtx c) {a b : SurfPos} (h : SNsPlain n c a b) :
    ColLe b a := by
  have key : SNsPlainOneLine c a b := by rcases hk with rfl | rfl <;> exact h
  cases key with
  | mk =>
    rename_i hf hs
    refine (star_cle (fun x y hxy => ?_) hs).trans (by cases hf <;> simp [ColLe])
    cases hxy with
    | mk =>
      rename_i hw hc
      have := whites_col hw; have := plainChar_col hc; simp only [ColLe]; omega
    | hash => exact glit_cle ‹_›

lemma sq_cle {n : Nat} {c : YamlContext} (hk : KeyCtx c) {a b : SurfPos}
    (h : SCSingleQuoted n c a b) : ColLe b a := by
  cases h with
  | mk =>
    rename_i s₁ s₂ h0 h1 h2
    have key : GStar SNbSingleChar s₁ s₂ := by rcases hk with rfl | rfl <;> exact h1
    exact (glit_cle h2).trans ((star_cle (fun x y hxy => by cases hxy <;> simp [ColLe]) key).trans
      (glit_cle h0))

lemma dq_cle {n : Nat} {c : YamlContext} (hk : KeyCtx c) {a b : SurfPos}
    (h : SCDoubleQuoted n c a b) : ColLe b a := by
  cases h with
  | mk =>
    rename_i s₁ s₂ h0 h1 h2
    have key : GStar SNbDoubleChar s₁ s₂ := by rcases hk with rfl | rfl <;> exact h1
    exact (glit_cle h2).trans ((star_cle (fun x y hxy => by cases hxy <;> simp [ColLe]) key).trans
      (glit_cle h0))

mutual

lemma tFlowNode_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowNode n c a b ev) : ColLe b a := by
  match h with
  | .alias _ _ _ _ _ h0 =>
    exact (alias_cle h0.1)
  | .content _ _ _ _ _ h0 =>
    exact (tFlowContent_cle (by first | exact hk | exact hk.inFlow) h0)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h2 =>
    exact (((tFlowContent_cle (by first | exact hk | exact hk.inFlow) h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (tprops_cle (by first | exact hk | exact hk.inFlow) h0))
  | .propsEmpty _ _ _ _ _ h0 =>
    exact (tprops_cle (by first | exact hk | exact hk.inFlow) h0)

lemma tFlowContent_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowContent n c a b ev) : ColLe b a := by
  match h with
  | .plain _ _ _ _ h0 =>
    exact (plain_cle (by first | exact hk | exact hk.inFlow) h0)
  | .flowSeq _ _ _ _ _ h0 =>
    exact (tFlowSequence_cle (by first | exact hk | exact hk.inFlow) h0)
  | .flowMap _ _ _ _ _ h0 =>
    exact (tFlowMapping_cle (by first | exact hk | exact hk.inFlow) h0)
  | .singleQ _ _ _ _ h0 =>
    exact (sq_cle (by first | exact hk | exact hk.inFlow) h0)
  | .doubleQ _ _ _ _ h0 =>
    exact (dq_cle (by first | exact hk | exact hk.inFlow) h0)

lemma tCFlowJsonContent_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TCFlowJsonContent n c a b ev) : ColLe b a := by
  match h with
  | .flowSeq _ _ _ _ _ h0 =>
    exact (tFlowSequence_cle (by first | exact hk | exact hk.inFlow) h0)
  | .flowMap _ _ _ _ _ h0 =>
    exact (tFlowMapping_cle (by first | exact hk | exact hk.inFlow) h0)
  | .singleQ _ _ _ _ h0 =>
    exact (sq_cle (by first | exact hk | exact hk.inFlow) h0)
  | .doubleQ _ _ _ _ h0 =>
    exact (dq_cle (by first | exact hk | exact hk.inFlow) h0)

lemma tCFlowJsonNode_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TCFlowJsonNode n c a b ev) : ColLe b a := by
  match h with
  | .content _ _ _ _ _ h0 =>
    exact (tCFlowJsonContent_cle (by first | exact hk | exact hk.inFlow) h0)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((tCFlowJsonContent_cle (by first | exact hk | exact hk.inFlow) h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (tprops_cle (by first | exact hk | exact hk.inFlow) h0))

lemma tFlowSequence_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowSequence n c a b ev) : ColLe b a := by
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    exact (((glit_cle h2).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (glit_cle h0))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    exact ((((glit_cle h3).trans (tFlowSeqEntries_cle (by first | exact hk | exact hk.inFlow) h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (glit_cle h0))

lemma tFlowSeqEntries_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowSeqEntries n c a b ev) : ColLe b a := by
  match h with
  | .single _ _ _ _ _ _ h0 h1 =>
    exact ((gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1).trans (tFlowSeqEntry_cle (by first | exact hk | exact hk.inFlow) h0))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowSeqEntries_cle (by first | exact hk | exact hk.inFlow) h4).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowSeqEntry_cle (by first | exact hk | exact hk.inFlow) h0))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    exact ((((gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowSeqEntry_cle (by first | exact hk | exact hk.inFlow) h0))

lemma tFlowSeqEntry_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowSeqEntry n c a b ev) : ColLe b a := by
  match h with
  | .node _ _ _ _ _ h0 =>
    exact (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h0)
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h4).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h3)).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h0))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((glit_cle h2).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h0))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h4).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tCFlowJsonNode_cle (by first | exact hk | exact hk.inFlow) h0))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    exact (((((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h6).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h5)).trans (glit_cle h4)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (tCFlowJsonNode_cle (by first | exact hk | exact hk.inFlow) h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    exact (((((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h6).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h5)).trans (glit_cle h4)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((glit_cle h4).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1 =>
    exact ((sepK_cle (by first | exact hk | exact hk.inFlow) h1).trans (glit_cle h0))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .emptyKeyEmpty _ _ _ _ h0 =>
    exact (glit_cle h0)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h4).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h3)).trans (glit_cle h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    exact (((glit_cle h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))

lemma tFlowMapping_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowMapping n c a b ev) : ColLe b a := by
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    exact (((glit_cle h2).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (glit_cle h0))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    exact ((((glit_cle h3).trans (tFlowMapEntries_cle (by first | exact hk | exact hk.inFlow) h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (glit_cle h0))

lemma tFlowMapEntries_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowMapEntries n c a b ev) : ColLe b a := by
  match h with
  | .single _ _ _ _ _ _ h0 h1 =>
    exact ((gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1).trans (tFlowMapEntry_cle (by first | exact hk | exact hk.inFlow) h0))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowMapEntries_cle (by first | exact hk | exact hk.inFlow) h4).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowMapEntry_cle (by first | exact hk | exact hk.inFlow) h0))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    exact ((((gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowMapEntry_cle (by first | exact hk | exact hk.inFlow) h0))

lemma tFlowMapEntry_cle {n : Nat} {c : YamlContext} {a b : SurfPos} {ev : List Event} (hk : KeyCtx c)
    (h : TFlowMapEntry n c a b ev) : ColLe b a := by
  match h with
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    exact (((((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h6).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h5)).trans (glit_cle h4)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((glit_cle h4).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h4).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h3)).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h0))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((glit_cle h2).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h0))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h4).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (glit_cle h2)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h1)).trans (tCFlowJsonNode_cle (by first | exact hk | exact hk.inFlow) h0))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    exact (((((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h6).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h5)).trans (glit_cle h4)).trans (gopt_cle (fun _ _ => sepK_cle (by first | exact hk | exact hk.inFlow)) h3)).trans (tCFlowJsonNode_cle (by first | exact hk | exact hk.inFlow) h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .bareKey _ _ _ _ _ h0 =>
    exact (tFlowNode_cle (by first | exact hk | exact hk.inFlow) h0)
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    exact (((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .emptyKeyEmpty _ _ _ _ h0 =>
    exact (glit_cle h0)
  | .explicitEmptyNodes _ _ _ _ _ h0 h1 =>
    exact ((sepK_cle (by first | exact hk | exact hk.inFlow) h1).trans (glit_cle h0))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    exact (((((tFlowNode_cle (by first | exact hk | exact hk.inFlow) h4).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h3)).trans (glit_cle h2)).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    exact (((glit_cle h2).trans (sepK_cle (by first | exact hk | exact hk.inFlow) h1)).trans (glit_cle h0))
end

/-- An implicit key ends at its start's column or behind it. -/
lemma key_cle {s u : SurfPos} {ev : List Event} (h : TImplicitKey s u ev) : s.col ≤ u.col := by
  cases h with
  | jsonKey _ _ _ _ hn ho => exact Nat.le_trans (tFlowNode_cle (Or.inl rfl) hn) (sepInLine_col ho)
  | yamlKey _ _ _ hp ho => exact Nat.le_trans (plain_cle (Or.inl rfl) hp) (sepInLine_col ho)

/-! ## The mapping-entry step -/

lemma glit_col {d : Char} {a b : SurfPos} (h : GLit d a b) : b.col = a.col + 1 := by cases h; rfl

lemma blankBool_head {r : List Char}
    (h : r.head?.all L4YAML.CharPredicates.isBlankBool = true) : blankHead r = true := by
  cases r with
  | nil => rfl
  | cons d r =>
    simp only [List.head?_cons, Option.all_some, isBlankBool, isWhiteSpaceBool, isSpaceBool,
      isTabBool, isLineBreakBool, isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true,
      beq_iff_eq] at h
    simp only [blankHead, List.head?_cons, Option.all_some, Bool.or_eq_true, beq_iff_eq]
    rcases h with (h | h) | (h | h) <;> simp [h]

lemma colon_ind {a s₁ : SurfPos} (hl : GLit ':' a s₁) (hq : SepHead s₁) : Hd (IndP ':') a := by
  cases hl with
  | mk rest col => exact ⟨_, _, _, rfl, rfl, sepHead_blank hq (by simp)⟩

lemma colon_ind_blank {a s₁ : SurfPos} (hl : GLit ':' a s₁) (hb : BlockExplicitValueAt s₁) :
    Hd (IndP ':') a := by
  cases hl with
  | mk rest col => exact ⟨_, _, _, rfl, rfl, blankBool_head hb.2⟩

lemma question_ind {a s₁ : SurfPos} (hl : GLit '?' a s₁) (hq : BlockQuestionAt s₁) :
    Hd (IndP '?') a := by
  cases hl with
  | mk rest col => exact ⟨_, _, _, rfl, rfl, blankBool_head hq.2⟩

lemma comments_sepHead {d : Char} {a s₁ s₂ : SurfPos} (hl : GLit d a s₁) (hc : SSLComments s₁ s₂) :
    SepHead s₁ := by
  rcases sslComments_shape' hc with ⟨-, h0⟩ | hh
  · cases hl; simp at h0
  · exact hh

/-- A mapping entry, with an empty value read as an empty node: `?` key and `:` value, `?` key
alone, implicit key and value, or `:` value alone. -/
def EntryShape (n : Nat) (s m : SurfPos) (ev : List Event) : Prop :=
  (∃ s₁ s₂ s₃ s₄ ev1 ev2, GLit '?' s s₁ ∧ Hd (IndP '?') s ∧ TBlockIndented n .blockOut s₁ s₂ ev1 ∧
    SIndent n s₂ s₃ ∧ GLit ':' s₃ s₄ ∧ BlockExplicitValueAt s₄ ∧
    TBlockIndented n .blockOut s₄ m ev2 ∧ ev = ev1 ++ ev2) ∨
  (∃ s₁, GLit '?' s s₁ ∧ Hd (IndP '?') s ∧ TBlockIndented n .blockOut s₁ m ev) ∨
  (∃ u s₂ ev1 ev2, TImplicitKey s u ev1 ∧ GLit ':' u s₂ ∧ colonAt u = true ∧
    TBlockNode (n + 1) .blockOut s₂ m ev2 ∧ ev = ev1 ++ ev2) ∨
  (∃ s₁, GLit ':' s s₁ ∧ Hd (IndP ':') s ∧ TBlockNode (n + 1) .blockOut s₁ m ev)

lemma entry_shape {n : Nat} {s m : SurfPos} {ev : List Event} (h : TBlockMapEntry n s m ev) :
    EntryShape n s m ev := by
  cases h with
  | explicit _ _ s₁ s₂ s₃ s₄ _ ev1 ev2 hl hq hk hi hc hb hv =>
    exact Or.inl ⟨s₁, s₂, s₃, s₄, ev1, ev2, hl, question_ind hl hq, hk, hi, hc, hb, hv, rfl⟩
  | explicitEmpty _ _ s₁ _ _ hl hq hk => exact Or.inr (Or.inl ⟨s₁, hl, question_ind hl hq, hk⟩)
  | implicitKeyNode _ _ u s₂ _ ev1 ev2 hk hl hn =>
    exact Or.inr (Or.inr (Or.inl ⟨u, s₂, ev1, ev2, hk, hl,
      colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp))), hn, rfl⟩))
  | implicitKeyEmpty _ _ u s₂ _ _ hk hl hc =>
    exact Or.inr (Or.inr (Or.inl ⟨u, s₂, ev, [], hk, hl,
      colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc)), .emptyNode _ _ _ _ hc, by simp⟩))
  | emptyKeyNode _ _ s₁ _ _ hl hn =>
    exact Or.inr (Or.inr (Or.inr ⟨s₁, hl, colon_ind hl (node_sepHead hn (by cases hl; simp)), hn⟩))
  | emptyKeyEmpty _ _ s₁ _ hl hc =>
    exact Or.inr (Or.inr (Or.inr ⟨s₁, hl, colon_ind hl (comments_sepHead hl hc),
      .emptyNode _ _ _ _ hc⟩))

/-- A `?` key in front of its `:`: the `:` is where the key's separators end, at column `n`. -/
lemma explicit_follow {n : Nat} {c : YamlContext} {s₁ s₂ s₃ s₄ : SurfPos} {ev : List Event}
    (hk : TBlockIndented n c s₁ s₂ ev) (hi : SIndent n s₂ s₃) (hc : GLit ':' s₃ s₄) :
    s₃ = skipSep s₂ ∧ s₃.col = n ∧ NodeStop (n + 1) .blockOut (skipSep s₂) := by
  have hd : Hd NsP s₃ := by cases hc; exact ⟨_, _, _, rfl, by decide, by decide⟩
  obtain ⟨-, e, hcol⟩ := indent_land (endIndented hk) hi hd
  refine ⟨e, hcol, ?_⟩
  rw [← e]
  refine Or.inr ⟨by omega, fun h => ?_⟩
  cases hc; simp [dashAt] at h

/-- The mapping-entry step: two readings end together, or one is the `?` key alone. -/
lemma pair_step {n : Nat} {s : SurfPos}
    (HI : ∀ t : SurfPos, t.chars.length < s.chars.length → BIndentedDet n .blockOut t)
    (HN : ∀ t : SurfPos, t.chars.length < s.chars.length → BNodeDet (n + 1) .blockOut t) :
    BMapEntryPairDet n s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  have qk : ∀ {u : SurfPos} {e : List Event}, Hd (IndP '?') s → TImplicitKey s u e → False :=
    fun hq hk => hq.clash (key_head hk) fun _ _ p q => flow_ind q p (Or.inr (Or.inr rfl))
  have ck : ∀ {u : SurfPos} {e : List Event}, Hd (IndP ':') s → TImplicitKey s u e → False :=
    fun hq hk => hq.clash (key_head hk) fun _ _ p q => flow_ind q p (Or.inr (Or.inl rfl))
  have qc : Hd (IndP '?') s → Hd (IndP ':') s → False := fun a b => a.clash b fun _ _ p q => by
    obtain ⟨rfl, -⟩ := p; cases q.1
  rcases entry_shape h₁ with ⟨a₁, a₂, a₃, a₄, e1, e2, l₁, q₁, k₁, i₁, c₁, b₁, v₁, rfl⟩ |
      ⟨a₁, l₁, q₁, k₁⟩ | ⟨u₁, a₂, e1, e2, k₁, l₁, c₁, n₁, rfl⟩ | ⟨a₁, l₁, q₁, n₁⟩ <;>
    rcases entry_shape h₂ with ⟨d₁, d₂, d₃, d₄, g1, g2, l₂, q₂, k₂, i₂, c₂, b₂, v₂, rfl⟩ |
      ⟨d₁, l₂, q₂, k₂⟩ | ⟨u₂, d₂, g1, g2, k₂, l₂, c₂, n₂, rfl⟩ | ⟨d₁, l₂, q₂, n₂⟩
  · cases glit_det l₁ l₂
    obtain ⟨x₁, hc₁, fs₁⟩ := explicit_follow k₁ i₁ c₁
    obtain ⟨x₂, -, fs₂⟩ := explicit_follow k₂ i₂ c₂
    obtain ⟨e, rfl⟩ := HI _ (glit_len l₁) (by rw [glit_col l₁]; omega) k₁ k₂ fs₁ fs₂
    rw [← x₁, ← x₂] at e; subst e
    cases glit_det c₁ c₂
    have len : a₄.chars.length < s.chars.length := by
      have := glit_len l₁; have := (tBlockIndented_suffix k₁).length_le
      have := (sIndent_suffix i₁).length_le; have := glit_len c₁; omega
    obtain ⟨e, rfl⟩ := HI _ len (by rw [glit_col c₁]; omega) v₁ v₂ f₁ f₂
    exact Or.inl ⟨e, rfl⟩
  · cases glit_det l₁ l₂
    obtain ⟨x₁, hc₁, fs₁⟩ := explicit_follow k₁ i₁ c₁
    obtain ⟨e, rfl⟩ := HI _ (glit_len l₁) (by rw [glit_col l₁]; omega) k₁ k₂ fs₁ f₂
    exact Or.inr (Or.inr ⟨by rw [← e, ← x₁]; exact hc₁, a₄, e2, by rw [← e, ← x₁]; exact c₁,
      b₁, v₁, rfl⟩)
  · exact (qk q₁ k₂).elim
  · exact (qc q₁ q₂).elim
  · cases glit_det l₁ l₂
    obtain ⟨x₂, hc₂, fs₂⟩ := explicit_follow k₂ i₂ c₂
    obtain ⟨e, rfl⟩ := HI _ (glit_len l₁) (by rw [glit_col l₁]; omega) k₁ k₂ f₁ fs₂
    exact Or.inr (Or.inl ⟨by rw [e, ← x₂]; exact hc₂, d₄, g2, by rw [e, ← x₂]; exact c₂,
      b₂, v₂, rfl⟩)
  · cases glit_det l₁ l₂
    obtain ⟨e, rfl⟩ := HI _ (glit_len l₁) (by rw [glit_col l₁]; omega) k₁ k₂ f₁ f₂
    exact Or.inl ⟨e, rfl⟩
  · exact (qk q₁ k₂).elim
  · exact (qc q₁ q₂).elim
  · exact (qk q₂ k₁).elim
  · exact (qk q₂ k₁).elim
  · obtain ⟨rfl, rfl⟩ := implicitKey_det k₁ k₂ c₁ c₂
    cases glit_det l₁ l₂
    have len : a₂.chars.length < s.chars.length := by
      have := glit_len l₁; have := (tImplicitKey_suffix k₁).length_le; omega
    obtain ⟨e, rfl⟩ := HN _ len (by have := key_cle k₁; rw [glit_col l₁]; omega) n₁ n₂ f₁ f₂
    exact Or.inl ⟨e, rfl⟩
  · exact (ck q₂ k₁).elim
  · exact (qc q₂ q₁).elim
  · exact (qc q₂ q₁).elim
  · exact (ck q₁ k₂).elim
  · cases glit_det l₁ l₂
    obtain ⟨e, rfl⟩ := HN _ (glit_len l₁) (by rw [glit_col l₁]; omega) n₁ n₂ f₁ f₂
    exact Or.inl ⟨e, rfl⟩

/-! ## The sequence steps -/

lemma sindent_length {k : Nat} {a b : SurfPos} (h : SIndent k a b) :
    a.chars.length = k + b.chars.length := by
  induction h with
  | zero => simp
  | succ n rest col s' _ ih => simp only [List.length_cons] at ih ⊢; omega

/-- What follows a sequence's first entry: nothing, or the entries from there. -/
def SeqRest (k : Nat) (a m : SurfPos) (ev : List Event) : Prop :=
  (m = a ∧ ev = []) ∨ TBlockSeqEntries k a m ev

lemma seqEntries_split {k : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockSeqEntries k s m ev) :
    ∃ x s₂ m₁ e₁ e₂, SIndent k s x ∧ GLit '-' x s₂ ∧ TBlockIndented k .blockIn s₂ m₁ e₁ ∧
      SeqRest k m₁ m e₂ ∧ ev = e₁ ++ e₂ := by
  cases h with
  | single _ _ s₁ s₂ _ _ _ hi hl hn hb =>
    exact ⟨s₁, s₂, m, ev, [], hi, hl, hb, Or.inl ⟨rfl, rfl⟩, by simp⟩
  | cons _ _ s₁ s₂ s₃ _ ev1 ev2 hi hl hn hb ht =>
    exact ⟨s₁, s₂, s₃, ev1, ev2, hi, hl, hb, Or.inr ht, rfl⟩

lemma seqTail_rest {k : Nat} {a m : SurfPos} {ev : List Event} :
    TCompactSeqTail k a m ev → SeqRest k a m ev
  | .nil _ _ => Or.inl ⟨rfl, rfl⟩
  | .cons _ _ _ _ _ _ _ _ hi hl hn hb ht =>
    match seqTail_rest ht with
    | Or.inl ⟨e, e'⟩ =>
      Or.inr (by subst e; subst e'; simpa using TBlockSeqEntries.single _ _ _ _ a _ _ hi hl hn hb)
    | Or.inr h => Or.inr (.cons _ _ _ _ _ _ _ _ hi hl hn hb h)

/-- The rest of a sequence, read at its start's separators' end. -/
def SeqRestF (k : Nat) (a m : SurfPos) (ev : List Event) : Prop :=
  (m = a ∧ ev = [] ∧ SeqStop k (skipSep a)) ∨
  (SIndent k a (skipSep a) ∧ (skipSep a).col = k ∧ Hd (IndP '-') (skipSep a) ∧
    TBlockSeqEntries k a m ev)

lemma seqRest_follow {k : Nat} {a m : SurfPos} {ev : List Event} (ha : EndShape a)
    (h : SeqRest k a m ev) (f : SeqStop k (skipSep m)) :
    NodeStop (k + 1) .blockIn (skipSep a) ∧ SeqRestF k a m ev := by
  rcases h with ⟨rfl, rfl⟩ | h
  · refine ⟨?_, Or.inl ⟨rfl, rfl, f⟩⟩
    rcases f with (f | f) | ⟨f, -⟩
    · exact Or.inl f
    · exact Or.inr ⟨by omega, fun h => nomatch h.1⟩
    · exact Or.inr ⟨by omega, fun h => nomatch h.1⟩
  · obtain ⟨x, hi, hd⟩ := seqEntries_first h
    obtain ⟨-, e, hcol⟩ := indent_land ha hi (hd.mono fun _ _ => indP_ns ⟨by decide, by decide⟩)
    subst e
    exact ⟨Or.inr ⟨by omega, fun h => nomatch h.1⟩, Or.inr ⟨hi, hcol, hd, h⟩⟩

lemma seqStop_dash {k : Nat} {q : SurfPos} (f : SeqStop k q) (hd : Hd (IndP '-') q)
    (hc : q.col = k) : False := by
  rcases f with f | ⟨-, f⟩
  · exact bstop_absurd f hd.ne_nil (by omega)
  · rw [dashAt_iff.mpr hd] at f; cases f

/-- A `-` entry and the rest of its sequence, twice from one `-`. -/
lemma dash_core {k : Nat} {x : SurfPos} (hx : x.col = k)
    (HI : ∀ t : SurfPos, t.chars.length < x.chars.length → BIndentedDet k .blockIn t)
    (HS : ∀ t : SurfPos, t.chars.length < x.chars.length → BSeqEntriesDet k t)
    {s₂ m₁ m s₂' m₁' m' : SurfPos} {e₁ e₂ e₁' e₂' : List Event}
    (hl : GLit '-' x s₂) (hi : TBlockIndented k .blockIn s₂ m₁ e₁) (hr : SeqRest k m₁ m e₂)
    (hl' : GLit '-' x s₂') (hi' : TBlockIndented k .blockIn s₂' m₁' e₁') (hr' : SeqRest k m₁' m' e₂')
    (f : SeqStop k (skipSep m)) (f' : SeqStop k (skipSep m')) :
    skipSep m = skipSep m' ∧ e₁ ++ e₂ = e₁' ++ e₂' := by
  cases glit_det hl hl'
  obtain ⟨ns, r⟩ := seqRest_follow (endIndented hi) hr f
  obtain ⟨ns', r'⟩ := seqRest_follow (endIndented hi') hr' f'
  obtain ⟨e, rfl⟩ := HI _ (glit_len hl) (by rw [glit_col hl]; omega) hi hi' ns ns'
  rcases r with ⟨rfl, rfl, st⟩ | ⟨i, c, d, t⟩ <;> rcases r' with ⟨rfl, rfl, st'⟩ | ⟨i', c', d', t'⟩
  · exact ⟨e, rfl⟩
  · rw [e] at st; exact (seqStop_dash st d' c').elim
  · rw [← e] at st'; exact (seqStop_dash st' d c).elim
  · rw [← e] at i'
    cases sindent_inj i i'
    have len : m₁.chars.length < x.chars.length := by
      have := glit_len hl; have := (tBlockIndented_suffix hi).length_le; omega
    have h0 : m₁.col = 0 := by have := sindent_col i; omega
    obtain ⟨e', rfl⟩ := HS _ len h0 t t' f f'
    exact ⟨e', rfl⟩

lemma seqEntries_step {k : Nat} {s : SurfPos}
    (HI : ∀ t : SurfPos, t.chars.length < s.chars.length → BIndentedDet k .blockIn t)
    (HS : ∀ t : SurfPos, t.chars.length < s.chars.length → BSeqEntriesDet k t) :
    BSeqEntriesDet k s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  obtain ⟨x, s₂, a, e₁, e₂, i, l, b, r, rfl⟩ := seqEntries_split h₁
  obtain ⟨x', s₂', a', e₁', e₂', i', l', b', r', rfl⟩ := seqEntries_split h₂
  cases sindent_det i i'
  have len := (sIndent_suffix i).length_le
  exact dash_core (by have := sindent_col i; omega) (fun t ht => HI t (by omega))
    (fun t ht => HS t (by omega)) l b r l' b' r' f₁ f₂

lemma compactSeq_step {k : Nat} {s : SurfPos}
    (HI : ∀ t : SurfPos, t.chars.length < s.chars.length → BIndentedDet k .blockIn t)
    (HS : ∀ t : SurfPos, t.chars.length < s.chars.length → BSeqEntriesDet k t) :
    BCompactSeqDet k s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  cases h₁ with
  | mk _ _ _ _ _ _ _ l _ b t =>
    cases h₂ with
    | mk _ _ _ _ _ _ _ l' _ b' t' =>
      exact dash_core hs HI HS l b (seqTail_rest t) l' b' (seqTail_rest t') (Or.inl f₁) (Or.inl f₂)

lemma seqEntry_step {n : Nat} {s : SurfPos}
    (HI : ∀ t : SurfPos, t.chars.length < s.chars.length → BIndentedDet n .blockIn t) :
    BSeqEntryDet n s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  obtain ⟨s₁, l, -, b⟩ := h₁
  obtain ⟨s₁', l', -, b'⟩ := h₂
  cases glit_det l l'
  exact HI _ (glit_len l) (by rw [glit_col l]; omega) b b' f₁ f₂

/-! ## The mapping steps -/

/-- What follows a mapping's first entry: nothing, or the entries from there. -/
def MapRest (k : Nat) (a m : SurfPos) (ev : List Event) : Prop :=
  (m = a ∧ ev = []) ∨ TBlockMapEntries k a m ev

lemma mapEntries_split {k : Nat} {s m : SurfPos} {ev : List Event}
    (h : TBlockMapEntries k s m ev) :
    ∃ x m₁ e₁ e₂, SIndent k s x ∧ TBlockMapEntry k x m₁ e₁ ∧ MapRest k m₁ m e₂ ∧
      ev = e₁ ++ e₂ := by
  cases h with
  | single _ _ s₁ _ _ hi he => exact ⟨s₁, m, ev, [], hi, he, Or.inl ⟨rfl, rfl⟩, by simp⟩
  | cons _ _ s₁ s₂ _ ev1 ev2 hi he _ ht => exact ⟨s₁, s₂, ev1, ev2, hi, he, Or.inr ht, rfl⟩

lemma mapTail_rest {k : Nat} {a m : SurfPos} {ev : List Event} :
    TCompactMapTail k a m ev →
      (m = a ∧ ev = []) ∨ (TBlockMapEntries k a m ev ∧ LaterColonAt k a)
  | .nil _ _ => Or.inl ⟨rfl, rfl⟩
  | .cons _ _ _ _ _ _ _ hi ho he ht =>
    have hlc : LaterColonAt k a := fun x hx => by cases sindent_det hi hx; exact ho
    match mapTail_rest ht with
    | Or.inl ⟨e, e'⟩ =>
      Or.inr ⟨by subst e; subst e'; simpa using TBlockMapEntries.single _ _ _ _ _ hi he, hlc⟩
    | Or.inr ⟨h, hl⟩ => Or.inr ⟨.cons _ _ _ _ _ _ _ hi he hl h, hlc⟩

/-- The rest of a mapping, read at its start's separators' end. -/
def MapRestF (k : Nat) (a m : SurfPos) (ev : List Event) : Prop :=
  (m = a ∧ ev = [] ∧ BStopAt k (skipSep a)) ∨
  (SIndent k a (skipSep a) ∧ (skipSep a).col = k ∧ (skipSep a).chars ≠ [] ∧
    TBlockMapEntries k a m ev)

lemma mapRest_follow {k : Nat} {a m : SurfPos} {ev : List Event} (ha : EndShape a)
    (h : MapRest k a m ev) (f : BStopAt k (skipSep m)) :
    NodeStop (k + 1) .blockOut (skipSep a) ∧ MapRestF k a m ev := by
  rcases h with ⟨rfl, rfl⟩ | h
  · refine ⟨?_, Or.inl ⟨rfl, rfl, f⟩⟩
    rcases f with f | f
    · exact Or.inl f
    · exact Or.inr ⟨by omega, fun h => by omega⟩
  · obtain ⟨x, m', ev', hi, he⟩ := mapEntries_first h
    have hd := mapEntry_head he
    obtain ⟨-, e, hcol⟩ := indent_land ha hi (hd.mono fun _ _ => mapP_ns)
    subst e
    exact ⟨Or.inr ⟨by omega, fun h => (dashAt_iff.mp h.2.2).clash hd fun _ _ => dash_map⟩,
      Or.inr ⟨hi, hcol, hd.ne_nil, h⟩⟩

lemma mapRests_agree {k : Nat} {a a' m m' : SurfPos} {e e' : List Event}
    (HM : BMapEntriesDet k a) (hs : skipSep a = skipSep a') (r : MapRestF k a m e)
    (r' : MapRestF k a' m' e') (f : BStopAt k (skipSep m)) (f' : BStopAt k (skipSep m')) :
    skipSep m = skipSep m' ∧ e = e' := by
  rcases r with ⟨rfl, rfl, st⟩ | ⟨i, c, d, t⟩ <;> rcases r' with ⟨rfl, rfl, st'⟩ | ⟨i', c', d', t'⟩
  · exact ⟨hs, rfl⟩
  · rw [hs] at st; exact (bstop_absurd st d' (by omega)).elim
  · rw [← hs] at st'; exact (bstop_absurd st' d (by omega)).elim
  · rw [← hs] at i'
    cases sindent_inj i i'
    exact HM (by have := sindent_col i; omega) t t' f f'

/-- The pair side: the first reading's entry is the `?` key alone, the second's has the value. -/
lemma entry_pair_case {k : Nat} {x m₁ m m₁' m' : SurfPos} {e₁ e₂ e₁' e₂' : List Event}
    (HI : ∀ t : SurfPos, t.chars.length < x.chars.length → BIndentedDet k .blockOut t)
    (HM : ∀ t : SurfPos, t.chars.length < x.chars.length → BMapEntriesDet k t)
    (len : m₁.chars.length < x.chars.length)
    (hp : EntryPair k m₁ e₁ m₁' e₁') (r : MapRestF k m₁ m e₂) (hr' : MapRest k m₁' m' e₂')
    (ns' : NodeStop (k + 1) .blockOut (skipSep m₁')) (f : BStopAt k (skipSep m))
    (f' : BStopAt k (skipSep m')) :
    skipSep m = skipSep m' ∧ e₁ ++ e₂ = e₁' ++ e₂' := by
  obtain ⟨hcol, s₄, ev', hl, hb, hv, rfl⟩ := hp
  have hne : (skipSep m₁).chars ≠ [] := by
    intro h; have := glit_len hl; rw [h] at this; simp at this
  rcases r with ⟨rfl, rfl, st⟩ | ⟨i, -, -, t⟩
  · exact (bstop_absurd st hne (by omega)).elim
  · obtain ⟨x', m₂, e₃, e₄, i', he, R, rfl⟩ := mapEntries_split t
    cases sindent_det i i'
    have hci := colon_ind_blank hl hb
    have lx := (sIndent_suffix i).length_le
    have l₄ := glit_len hl
    have l₂ := mapEntry_len he
    rcases entry_shape he with ⟨_, _, _, _, _, _, -, q, -⟩ | ⟨_, -, q, -⟩ |
        ⟨u, _, _, _, hk, -⟩ | ⟨s₁, hl₁, -, hn⟩
    · exact (q.clash hci fun _ _ p q => by obtain ⟨rfl, -⟩ := p; cases q.1).elim
    · exact (q.clash hci fun _ _ p q => by obtain ⟨rfl, -⟩ := p; cases q.1).elim
    · exact (hci.clash (key_head hk) fun _ _ p q => flow_ind q p (Or.inr (Or.inl rfl))).elim
    · cases glit_det hl hl₁
      obtain ⟨ns₂, R'⟩ := mapRest_follow (endMapEntry he) R f
      obtain ⟨es, rfl⟩ := HI _ (by omega) (by rw [glit_col hl]; omega) (.node _ _ _ _ _ hn) hv
        ns₂ ns'
      obtain ⟨-, r'⟩ := mapRest_follow (endIndented hv) hr' f'
      obtain ⟨em, rfl⟩ := mapRests_agree (HM _ (by omega)) es R' r' f f'
      exact ⟨em, by simp⟩

/-- A mapping entry and the rest of its mapping, twice from one start. -/
lemma entry_core {k : Nat} {x : SurfPos} (hx : x.col = k) (HP : BMapEntryPairDet k x)
    (HI : ∀ t : SurfPos, t.chars.length < x.chars.length → BIndentedDet k .blockOut t)
    (HM : ∀ t : SurfPos, t.chars.length < x.chars.length → BMapEntriesDet k t)
    {m₁ m m₁' m' : SurfPos} {e₁ e₂ e₁' e₂' : List Event}
    (he : TBlockMapEntry k x m₁ e₁) (hr : MapRest k m₁ m e₂)
    (he' : TBlockMapEntry k x m₁' e₁') (hr' : MapRest k m₁' m' e₂')
    (f : BStopAt k (skipSep m)) (f' : BStopAt k (skipSep m')) :
    skipSep m = skipSep m' ∧ e₁ ++ e₂ = e₁' ++ e₂' := by
  obtain ⟨ns, r⟩ := mapRest_follow (endMapEntry he) hr f
  obtain ⟨ns', r'⟩ := mapRest_follow (endMapEntry he') hr' f'
  rcases HP hx he he' ns ns' with ⟨e, rfl⟩ | hp | hp
  · obtain ⟨em, rfl⟩ := mapRests_agree (HM _ (mapEntry_len he)) e r r' f f'
    exact ⟨em, rfl⟩
  · exact entry_pair_case HI HM (mapEntry_len he) hp r hr' ns' f f'
  · obtain ⟨a, b⟩ := entry_pair_case HI HM (mapEntry_len he') hp r' hr ns f' f
    exact ⟨a.symm, b.symm⟩

lemma mapEntries_step {k : Nat} {s : SurfPos}
    (HP : ∀ t : SurfPos, t.chars.length ≤ s.chars.length → BMapEntryPairDet k t)
    (HI : ∀ t : SurfPos, t.chars.length < s.chars.length → BIndentedDet k .blockOut t)
    (HM : ∀ t : SurfPos, t.chars.length < s.chars.length → BMapEntriesDet k t) :
    BMapEntriesDet k s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  obtain ⟨x, a, e₁, e₂, i, he, r, rfl⟩ := mapEntries_split h₁
  obtain ⟨x', a', e₁', e₂', i', he', r', rfl⟩ := mapEntries_split h₂
  cases sindent_det i i'
  have len := (sIndent_suffix i).length_le
  exact entry_core (by have := sindent_col i; omega) (HP _ len) (fun t ht => HI t (by omega))
    (fun t ht => HM t (by omega)) he r he' r' f₁ f₂

lemma compactMap_step {k : Nat} {s : SurfPos} (HP : BMapEntryPairDet k s)
    (HI : ∀ t : SurfPos, t.chars.length < s.chars.length → BIndentedDet k .blockOut t)
    (HM : ∀ t : SurfPos, t.chars.length < s.chars.length → BMapEntriesDet k t) :
    BCompactMapDet k s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  cases h₁ with
  | mk _ _ _ _ _ _ he t =>
    cases h₂ with
    | mk _ _ _ _ _ _ he' t' =>
      exact entry_core hs HP HI HM he ((mapTail_rest t).imp id (·.1)) he'
        ((mapTail_rest t').imp id (·.1)) f₁ f₂

/-! ## The indented step and the induction -/

lemma keyLine_vs_props {n : Nat} {c : YamlContext} {L P : SurfPos} {ev : List Event}
    (hk : KeyLine L) (hp : TCNsProperties n c L P ev) (tP : TagStop P) (haft : After P) : False := by
  obtain ⟨P₁, y₁, p1, t1, hw, hy, h2⟩ := hk
  obtain ⟨P₁', t₁', r⟩ := props_split hp tP
  have fin : Prop1 L P₁' → (P₁' = P ∨ (SSeparate n c P₁' (skipSep P₁') ∧
      Prop1 (skipSep P₁') P)) → False := by
    intro q r
    cases prop1_det p1 q t1 t₁'
    rcases r with rfl | ⟨-, q2⟩
    · exact after_clash haft hw hy (prop1_col q)
    · have e := whites_land hw (hy.mono fun _ _ h => h.1)
      subst e
      obtain ⟨P₂, y₂, p2, t2, hw2, hy2⟩ := h2 (prop1_hd q2)
      cases prop1_det p2 q2 t2 tP
      exact after_clash haft hw2 hy2 (prop1_col q2)
  rcases r with ⟨a, r⟩ | ⟨a, r⟩
  · exact fin (Or.inl a) (r.imp (·.1) fun r => ⟨r.1, Or.inr r.2.1⟩)
  · exact fin (Or.inr a) (r.imp (·.1) fun r => ⟨r.1, Or.inl r.2.1⟩)

lemma entry_propKey {k : Nat} {Q m : SurfPos} {ev : List Event} (he : TBlockMapEntry k Q m ev)
    (hp : Hd PropP Q) : KeyLine Q := by
  rcases entry_cases he with h | ⟨u, ev₁, hk, hc⟩
  · exact (hp.clash h fun _ _ p q => by
      rcases q with q | q
      · exact prop_ind p q (Or.inr (Or.inr rfl))
      · exact prop_ind p q (Or.inr (Or.inl rfl))).elim
  · exact key_props hk hc hp

/-- A compact collection behind `j` spaces is not also a block node from the same place. -/
lemma node_vs_compact {n j k : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (hs : s.col = n + 1) (hn : TBlockNode (n + 1) c s m ev)
    (f : NodeStop (n + 1) c (skipSep m)) (hi : SIndent j s (skipSep s))
    (hQ : Hd (IndP '-') (skipSep s) ∨ ∃ m' ev', TBlockMapEntry k (skipSep s) m' ev') : False := by
  have hcol := sindent_col hi
  have hlen := sindent_length hi
  have hne : (skipSep s).chars ≠ [] := by
    rcases hQ with h | ⟨_, _, h⟩
    · exact h.ne_nil
    · exact (mapEntry_head h).ne_nil
  rcases node_shape (by omega) hn with ⟨hc, -⟩ | ⟨l, m₀, hfn, hcom⟩ | b | ⟨l, P, e1, e2, hp, tP, -, b, aft⟩
  · rw [← sslComments_skip hc] at f
    exact bstop_absurd (nodeStop_bstop f) hne (by omega)
  · rcases hQ with h | ⟨_, _, h⟩
    · exact (flowNode_head hfn).clash h fun _ _ p q => flow_ind p q (Or.inl rfl)
    · exact entry_vs_flow h hfn hcom (nodeStop_bstop f) l
  · rcases b with ⟨-, sc, -⟩ | ⟨k', s₂, c₂, l₂, i, -⟩ | ⟨k', s₂, c₂, l₂, i, -⟩
    · rcases hQ with h | ⟨_, _, h⟩
      · exact (scl_head sc).clash h fun _ _ => bar_dash
      · exact (scl_head sc).clash (mapEntry_head h) fun _ _ => bar_map
    · have := sindent_col i; have := sindent_length i; omega
    · have := sindent_col i; have := sindent_length i; omega
  · rcases hQ with h | ⟨_, _, h⟩
    · exact (props_hd hp).clash h fun _ _ p q => prop_ind p q (Or.inl rfl)
    · exact keyLine_vs_props (entry_propKey h (props_hd hp)) hp tP aft

/-- An indented node: a block node (empty included), or a compact collection behind spaces. -/
def IndShape (n : Nat) (c : YamlContext) (s m : SurfPos) (ev : List Event) : Prop :=
  TBlockNode (n + 1) c s m ev ∨
  (∃ j, SIndent j s (skipSep s) ∧ TCompactSeq (n + 1 + j) (skipSep s) m ev) ∨
  (∃ j, SIndent j s (skipSep s) ∧ TCompactMap (n + 1 + j) (skipSep s) m ev)

lemma compactSeq_head {k : Nat} {x m : SurfPos} {ev : List Event} (h : TCompactSeq k x m ev) :
    Hd (IndP '-') x := by
  cases h with
  | mk _ _ _ _ _ _ _ l g b _ => exact dash_dashAt l g b

lemma compactMap_entry {k : Nat} {x m : SurfPos} {ev : List Event} (h : TCompactMap k x m ev) :
    ∃ m' ev', TBlockMapEntry k x m' ev' := by
  cases h with
  | mk _ _ _ _ _ _ he _ => exact ⟨_, _, he⟩

lemma indent_skipEq {j : Nat} {s Q : SurfPos} (h : SIndent j s Q) (hQ : Hd NsP Q) :
    Q = skipSep s := by
  rw [sindent_skip h, skipSep_stop (nsP_sepStop hQ)]

lemma ind_shape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TBlockIndented n c s m ev) : IndShape n c s m ev := by
  cases h with
  | compactSeq _ _ j _ s₁ _ _ hi hc =>
    have e := indent_skipEq hi ((compactSeq_head hc).mono fun _ _ =>
      indP_ns ⟨by decide, by decide⟩)
    subst e; exact Or.inr (Or.inl ⟨j, hi, hc⟩)
  | compactMap _ _ j _ s₁ _ _ hi hc =>
    obtain ⟨_, _, he⟩ := compactMap_entry hc
    have e := indent_skipEq hi ((mapEntry_head he).mono fun _ _ => mapP_ns)
    subst e; exact Or.inr (Or.inr ⟨j, hi, hc⟩)
  | node _ _ _ _ _ hn => exact Or.inl hn
  | empty _ _ _ _ hc => exact Or.inl (.emptyNode _ _ _ _ hc)

lemma indented_step {n : Nat} {c : YamlContext} {s : SurfPos} (HN : BNodeDet (n + 1) c s)
    (HCS : ∀ k (t : SurfPos), t.chars.length ≤ s.chars.length → BCompactSeqDet k t)
    (HCM : ∀ k (t : SurfPos), t.chars.length ≤ s.chars.length → BCompactMapDet k t) :
    BIndentedDet n c s := by
  intro hs m₁ m₂ ev₁ ev₂ h₁ h₂ f₁ f₂
  have bs : ∀ {m : SurfPos} (j : Nat), NodeStop (n + 1) c (skipSep m) →
      BStopAt (n + 1 + j) (skipSep m) := fun j f => bstop_mono (nodeStop_bstop f) (by omega)
  rcases ind_shape h₁ with n₁ | ⟨j₁, i₁, c₁⟩ | ⟨j₁, i₁, c₁⟩ <;>
    rcases ind_shape h₂ with n₂ | ⟨j₂, i₂, c₂⟩ | ⟨j₂, i₂, c₂⟩
  · exact HN (by omega) n₁ n₂ f₁ f₂
  · exact (node_vs_compact (k := 0) hs n₁ f₁ i₂ (Or.inl (compactSeq_head c₂))).elim
  · exact (node_vs_compact hs n₁ f₁ i₂ (Or.inr (compactMap_entry c₂))).elim
  · exact (node_vs_compact (k := 0) hs n₂ f₂ i₁ (Or.inl (compactSeq_head c₁))).elim
  · have := sindent_col i₁; have := sindent_col i₂
    have e : j₁ = j₂ := by omega
    subst e
    exact HCS _ _ (sIndent_suffix i₁).length_le (by omega) c₁ c₂ (bs _ f₁) (bs _ f₂)
  · obtain ⟨_, _, he⟩ := compactMap_entry c₂
    exact ((compactSeq_head c₁).clash (mapEntry_head he) fun _ _ => dash_map).elim
  · exact (node_vs_compact hs n₂ f₂ i₁ (Or.inr (compactMap_entry c₁))).elim
  · obtain ⟨_, _, he⟩ := compactMap_entry c₁
    exact ((compactSeq_head c₂).clash (mapEntry_head he) fun _ _ => dash_map).elim
  · have := sindent_col i₁; have := sindent_col i₂
    have e : j₁ = j₂ := by omega
    subst e
    exact HCM _ _ (sIndent_suffix i₁).length_le (by omega) c₁ c₂ (bs _ f₁) (bs _ f₂)

/-- The joint induction, on the remaining input's length: at each length the entry rule first,
then the entries, the node, the compact collections and the indented node. -/
lemma blockAllDet_len : ∀ (L : Nat) (s : SurfPos), s.chars.length = L → BlockAllDet s := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    have IH : ∀ t : SurfPos, t.chars.length < L → BlockAllDet t := fun t ht => ih _ ht t rfl
    have iI : ∀ n c, BlockCtx c → ∀ t : SurfPos, t.chars.length < L → BIndentedDet n c t :=
      fun n c hc t ht => ((IH t ht n).1 c hc).2
    have iN : ∀ n c, BlockCtx c → ∀ t : SurfPos, t.chars.length < L → BNodeDet n c t :=
      fun n c hc t ht => ((IH t ht n).1 c hc).1
    have iS : ∀ n (t : SurfPos), t.chars.length < L → BSeqEntriesDet n t :=
      fun n t ht => (IH t ht n).2.1
    have iM : ∀ n (t : SurfPos), t.chars.length < L → BMapEntriesDet n t :=
      fun n t ht => (IH t ht n).2.2.1
    have le_of : ∀ {P : SurfPos → Prop}, (∀ t : SurfPos, t.chars.length < L → P t) →
        (∀ t : SurfPos, t.chars.length = L → P t) → ∀ t : SurfPos, t.chars.length ≤ L → P t :=
      fun a b t ht => (Nat.lt_or_eq_of_le ht).elim (a t) (b t)
    have P : ∀ n (t : SurfPos), t.chars.length = L → BMapEntryPairDet n t := fun n t ht =>
      pair_step (fun u hu => iI n _ (Or.inr rfl) u (by omega))
        (fun u hu => iN (n + 1) _ (Or.inr rfl) u (by omega))
    have P' : ∀ n (t : SurfPos), t.chars.length ≤ L → BMapEntryPairDet n t := fun n =>
      le_of (fun t ht => (IH t ht n).2.2.2.2.1) (P n)
    have S : ∀ n (t : SurfPos), t.chars.length = L → BSeqEntriesDet n t := fun n t ht =>
      seqEntries_step (fun u hu => iI n _ (Or.inl rfl) u (by omega))
        (fun u hu => iS n u (by omega))
    have S' : ∀ n (t : SurfPos), t.chars.length ≤ L → BSeqEntriesDet n t := fun n =>
      le_of (iS n) (S n)
    have M : ∀ n (t : SurfPos), t.chars.length = L → BMapEntriesDet n t := fun n t ht =>
      mapEntries_step (fun u hu => P' n u (by omega))
        (fun u hu => iI n _ (Or.inr rfl) u (by omega)) (fun u hu => iM n u (by omega))
    have M' : ∀ n (t : SurfPos), t.chars.length ≤ L → BMapEntriesDet n t := fun n =>
      le_of (iM n) (M n)
    have N : ∀ n c (t : SurfPos), t.chars.length = L → BNodeDet n c t := fun n c t ht =>
      bNode_step (fun k u hu => S' k u (by omega)) (fun k u hu => M' k u (by omega))
    have CS : ∀ n (t : SurfPos), t.chars.length = L → BCompactSeqDet n t := fun n t ht =>
      compactSeq_step (fun u hu => iI n _ (Or.inl rfl) u (by omega))
        (fun u hu => iS n u (by omega))
    have CS' : ∀ n (t : SurfPos), t.chars.length ≤ L → BCompactSeqDet n t := fun n =>
      le_of (fun t ht => (IH t ht n).2.2.2.2.2.1) (CS n)
    have CM : ∀ n (t : SurfPos), t.chars.length = L → BCompactMapDet n t := fun n t ht =>
      compactMap_step (P n t ht) (fun u hu => iI n _ (Or.inr rfl) u (by omega))
        (fun u hu => iM n u (by omega))
    have CM' : ∀ n (t : SurfPos), t.chars.length ≤ L → BCompactMapDet n t := fun n =>
      le_of (fun t ht => (IH t ht n).2.2.2.2.2.2) (CM n)
    intro s hL n
    exact ⟨fun c _ => ⟨N n c s hL, indented_step (N (n + 1) c s hL)
        (fun k u hu => CS' k u (by omega)) (fun k u hu => CM' k u (by omega))⟩,
      S n s hL, M n s hL, seqEntry_step (fun u hu => iI n _ (Or.inl rfl) u (by omega)),
      P n s hL, CS n s hL, CM n s hL⟩

/-- Every block rule has one end and one trace under its follow, from every start. -/
lemma blockAllDet (s : SurfPos) : BlockAllDet s := blockAllDet_len _ s rfl

end

end L4YAML.Proofs.Serialization.TraceOf
