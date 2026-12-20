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

end

end L4YAML.Proofs.Serialization.TraceOf
