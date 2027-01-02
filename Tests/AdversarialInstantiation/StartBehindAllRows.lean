module

public import Tests.Guards.Proofs.StartBehindAll
public import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
public meta import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
public import Tests.AdversarialInstantiation.StartBehindPlainRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindPlainRowsCollect

/-!
# Item 1054 — instances of the grammar sides of `startBehindNode`, compiled before the proof, and the payment read

The sides are statements about the grammar's relations, so their instances are terms and refutations, not rows of a
scan: each `example` below is one instance, at the shapes named beside it.  A term of a `Prop` pins nothing about
which side was taken (§7); what is pinned is that the instance is inhabited, or refuted.

* `done_stop`: from a cursor off column 0, a rest-of-line comment, a blank line and an indented comment line, then
  `x`: `Done` holds at each of the three ends, the last is the stop line and the two others reach it by comment
  lines.  `Done` staying at the cursor off column 0 is refuted.
* `\r\n`: the grammar's break also reads the `\r` alone, so the comment line has two ends; both reach the stop
  line (the diamond).  `\r` alone at the end of the input: `Done` holds and no end is a stop line.
* `Done`'s `blank`: `#` at the cursor off column 0 holds with `blank` and is refuted without.
* `tails_skip`: the sequence tail and the mapping tail at widths 0 and 2 and a `?` level's `:` at width 2 read
  nothing on an indented comment line.
* `rest_skip`: behind a blank line `...` gives the same `endDocument` from the comment line and from the stop
  line; without `fin.chars = []` it is false (`Rest` reads nothing at the comment line, and from the stop line `x`
  no `Rest` ends there).

The payment is read off `payment` at the end: the seven content cases of `start` are `.behindNode`, the two close
arms open.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1054
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.StartBehindGap (StopLine)
open L4YAML.Tests.Guards.OwedStepSplit (payment Payment Field Arm)


def a : SurfPos := ⟨" #c\n\n  #d\nx".toList, 3⟩
def b1 : SurfPos := ⟨"\n  #d\nx".toList, 0⟩
def b2 : SurfPos := ⟨"  #d\nx".toList, 0⟩
def L : SurfPos := ⟨"x".toList, 0⟩

lemma stopL : StopLine L := by
  refine ⟨by decide, rfl, ?_⟩
  intro y h
  cases h; rename_i s₁ s₂ h1 h2 h3
  have e1 : s₁ = L := by
    cases h1
    · rename_i hp; cases hp; rename_i hw _; cases hw
    · rfl
  subst e1
  have e2 : s₂ = L := by
    cases h2
    · rfl
    · rename_i ht; cases ht
  subst e2
  cases h3; rename_i hb; cases hb

macro "ne" : tactic => `(tactic| (intro h; have := congrArg (fun p : SurfPos => p.chars.length) h; revert this; decide))
macro "ct" : tactic => `(tactic| (unfold isCommentTextChar L4YAML.CharPredicates.isLineBreakProp L4YAML.CharPredicates.isLineFeedProp L4YAML.CharPredicates.isCarriageReturnProp; decide))

lemma l1 : SLComment b1 b2 := .mk _ _ _ _ (.startOfLine _) (.none _) (.break _ _ (.lf _ _))
lemma l2 : SLComment b2 L :=
  .mk _ ⟨"#d\nx".toList, 2⟩ ⟨"\nx".toList, 4⟩ _
    (.whites _ _ (.mk _ _ _ (.space _ _) (.cons _ _ _ (.space _ _) (.nil _))))
    (.some _ _ (.mk _ _ _ (.cons _ _ _ (.mk _ _ _ (by ct)) (.nil _))))
    (.break _ _ (.lf _ _))
lemma s0 : SSBComment a b1 :=
  .withSep _ ⟨"#c\n\n  #d\nx".toList, 4⟩ ⟨"\n\n  #d\nx".toList, 6⟩ _
    (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
    (.some _ _ (.mk _ _ _ (.cons _ _ _ (.mk _ _ _ (by ct)) (.nil _))))
    (.break _ _ (.lf _ _))

-- the three ends of `Done` from `a`
example : Done false a b1 [] := ⟨rfl, .inr (.inl (.withComment _ _ _ s0 (.nil _))), .inl (by ne)⟩
example : Done false a b2 [] := ⟨rfl, .inr (.inl (.withComment _ _ _ s0 (.cons _ _ _ l1 (.nil _)))), .inl (by ne)⟩
example : Done false a L [] :=
  ⟨rfl, .inr (.inl (.withComment _ _ _ s0 (.cons _ _ _ l1 (.cons _ _ _ l2 (.nil _))))), .inl (by ne)⟩
example : ¬ Done false a a [] := by
  rintro ⟨-, -, h | h | h⟩
  · exact h rfl
  · revert h; decide
  · revert h; decide
-- `done_stop`'s conclusion at each
example : b1 ≠ L ∧ GStar SLComment b1 L := ⟨by ne, .cons _ _ _ l1 (.cons _ _ _ l2 (.nil _))⟩
example : b2 ≠ L ∧ GStar SLComment b2 L := ⟨by ne, .cons _ _ _ l2 (.nil _)⟩

-- `\r\n`: the break reads `\r` alone too; the end at `\n` still reaches the stop line by comment lines
def c : SurfPos := ⟨"\r\nx".toList, 1⟩
def c1 : SurfPos := ⟨"\nx".toList, 0⟩
example : Done false c c1 [] := ⟨rfl, .inr (.inl (.withComment _ _ _ (.noSep _ _ (.break _ _ (.cr _ _))) (.nil _))), .inl (by ne)⟩
example : Done false c L [] := ⟨rfl, .inr (.inl (.withComment _ _ _ (.noSep _ _ (.break _ _ (.crLf _ _))) (.nil _))), .inl (by ne)⟩
example : c1 ≠ L ∧ GStar SLComment c1 L :=
  ⟨by ne, .cons _ _ _ (.mk _ _ _ _ (.startOfLine _) (.none _) (.break _ _ (.lf _ _))) (.nil _)⟩

-- `#` at the cursor off column 0: only with `blank`
def d : SurfPos := ⟨"#c\nx".toList, 2⟩
example : Done true d L [] :=
  ⟨rfl, .inr (.inr ⟨rfl, ⟨"\nx".toList, 4⟩, .mk _ _ _ (.cons _ _ _ (.mk _ _ _ (by ct)) (.nil _)),
    L, .break _ _ (.lf _ _), .nil _⟩), .inl (by ne)⟩
example : ¬ Done false d L [] := by
  rintro ⟨-, h | h | h, -⟩
  · revert h; ne
  · cases h; rename_i h1 _
    cases h1
    · rename_i hs _ _; cases hs; rename_i hp; cases hp; rename_i hw _; cases hw
    · rename_i hb; cases hb; rename_i hb; cases hb
  · exact absurd h.1 (by decide)

-- `tails_skip` at a comment line: no entry starts there
example : ∀ m e, TCompactSeqTail 0 b2 m e → m = b2 ∧ e = [] := by
  intro m e h
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ s₁ _ _ _ _ _ hi hl => cases hi; cases hl
example : ∀ m e, TCompactSeqTail 2 b2 m e → m = b2 ∧ e = [] := by
  intro m e h
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ s₁ _ _ _ _ _ hi hl =>
    cases hi with | succ _ _ _ _ hi => cases hi with | succ _ _ _ _ hi => cases hi; cases hl
example : ∀ m e, ExplicitValue 2 b2 m e → False := by
  rintro m e ⟨a₁, a₂, hi, hl, -⟩
  cases hi with | succ _ _ _ _ hi => cases hi with | succ _ _ _ _ hi => cases hi; cases hl

-- `rest_skip`: the suffix read behind a comment line is read from the stop line
def r : SurfPos := ⟨"\n...\n".toList, 0⟩
def R : SurfPos := ⟨"...\n".toList, 0⟩
def fin : SurfPos := ⟨[], 0⟩
lemma suf : TLDocumentSuffix R fin [.endDocument] :=
  .mk _ ⟨"\n".toList, 3⟩ _ (.mk _) (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _))
example : Rest r fin [.endDocument] :=
  .mk _ r _ [] [.endDocument] (.nil _)
    (.cons _ fin _ [.endDocument] [] (.right _ _ _
      (.mk _ R _ [] [.endDocument] ⟨.cons _ _ _ (.mk _ _ _ _ (.startOfLine _) (.none _) (.break _ _ (.lf _ _))) (.nil _), rfl⟩
        (.mk _ R _ [] [.endDocument] (.none _) (.cons _ _ _ _ [] suf (.nil _))))) (.nil _))
example : Rest R fin [.endDocument] := .mk _ fin _ [.endDocument] [] (.cons _ _ _ _ [] suf (.nil _)) (.nil _)
-- without `fin.chars = []` it is false: `Rest` reads nothing at `r`, and cannot from `R` back to `r`
example : Rest r r [] := .mk _ r _ [] [] (.nil _) (.nil _)

-- `tails_skip`, the mapping tail: no entry starts on a comment line (widths 0 and 2)
example : ∀ m e, TCompactMapTail 0 b2 m e → m = b2 ∧ e = [] := by
  intro m e h
  cases h
  · exact ⟨rfl, rfl⟩
  · rename_i _ he hi _
    cases hi
    obtain ⟨ch, rest, col, e, hp⟩ := mapEntry_head he
    cases e
    rcases hp with hp | hp | hp
    · exact absurd hp.1 (by decide)
    · exact absurd hp.1 (by decide)
    · exact absurd hp.1 (by decide)
example : ∀ m e, TCompactMapTail 2 b2 m e → m = b2 ∧ e = [] := by
  intro m e h
  cases h
  · exact ⟨rfl, rfl⟩
  · rename_i _ he hi _
    cases hi; rename_i hi; cases hi; rename_i hi; cases hi
    obtain ⟨ch, rest, col, e, hp⟩ := mapEntry_head he
    cases e
    rcases hp with hp | hp | hp
    · exact absurd hp.2.1 (by decide)
    · exact absurd hp.1 (by decide)
    · exact absurd hp.1 (by decide)

-- `rest_skip` without `fin.chars = []` is false: `Rest` reads nothing at the comment line `q`, and from the
-- stop line `L` it never ends at `q`
def q : SurfPos := ⟨"\nx".toList, 0⟩
example : GStar SLComment q L := .cons _ _ _ (.mk _ _ _ _ (.startOfLine _) (.none _) (.break _ _ (.lf _ _))) (.nil _)
example : Rest q q [] := .mk _ q _ [] [] (.nil _) (.nil _)
lemma noSuf {x : SurfPos} {e : List Event} : ¬ TLDocumentSuffix L x e := by
  intro h; cases h; rename_i h _; cases h
lemma starSuf {x : SurfPos} {e : List Event} (h : TStar TLDocumentSuffix L x e) : x = L := by
  cases h
  · rfl
  · rename_i h _; exact absurd h noSuf
lemma starCom {x : SurfPos} (h : GStar SLComment L x) : x = L := by
  cases h
  · rfl
  · rename_i h _; exact absurd h (stopL.2.2 _)
lemma stepL {x : SurfPos} {e : List Event} (h : StreamStep L x e) : x = L := by
  cases h
  · rename_i h; cases h; rename_i h _; cases h; rename_i h _; exact absurd h noSuf
  · rename_i h; cases h; rename_i h1 h2
    obtain rfl := starCom h1.1
    cases h2; rename_i h2 h3
    cases h2
    · exact starSuf h3
    · rename_i h2; cases h2; rename_i h2 _; cases h2
example : ∀ ev, ¬ Rest L q ev := by
  intro ev h
  cases h; rename_i h1 h2
  obtain rfl := starSuf h1
  have key : ∀ x y e, TStar StreamStep x y e → x = L → y = L := by
    intro x y e h
    induction h with
    | nil => exact id
    | cons _ _ _ _ _ hs _ ih => intro hx; subst hx; exact ih (stepL hs)
  have := key _ _ _ h2 rfl
  have := congrArg (fun p : SurfPos => p.chars.length) this
  revert this; decide

-- `\r` alone at the end of input: `Done` ends at the end only, and no end is a stop line
def e : SurfPos := ⟨['\r'], 1⟩
example : Done false e ⟨[], 0⟩ [] :=
  ⟨rfl, .inr (.inl (.withComment _ _ _ (.noSep _ _ (.break _ _ (.cr _ _))) (.nil _))), .inl (by ne)⟩
example : ∀ L, Done false e L [] → ¬ StopLine L := by
  rintro ⟨lc, lcol⟩ ⟨-, h, -⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2
  subst h2
  rcases h with h | h | h
  · have := congrArg SurfPos.col h; simp [e] at this
  · have hs := L4YAML.Proofs.SurfaceSpan.sslComments_suffix h
    have hl := hs.length_le
    have he := hs.eq_of_length
    cases lc with
    | nil => exact h1 rfl
    | cons x xs =>
      cases xs with
      | nil =>
        have := he rfl
        simp only [e, List.cons.injEq, and_true] at this
        subst this
        exact h3 _ (.mk _ _ _ _ (.startOfLine _) (.none _) (.break _ _ (.cr _ _)))
      | cons _ _ => simp [e] at hl
  · exact absurd h.1 (by decide)

/-- the `start` cases paid by `startBehindNode`, off `payment` -/
def paidNow : List Arm := Arm.all.filter fun a => payment .start a == .behindNode
/-- the `start` cases still open, off `payment` -/
def openNow : List Arm := Arm.all.filter fun a => payment .start a == .open

#guard paidNow == L4YAML.Tests.Guards.OwedStart.content
#guard paidNow.length == 7 && openNow == [.seqEnd, .mapEnd]

end Tests.AdversarialInstantiation.P1054
