/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import L4YAML.Proofs.Serialization.TraceOf.Converse
import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc

/-!
# A comment where `%TAG`'s prefix stands: two members the scanner refuses (item 889)

`SLDirective.tag`'s prefix run is a `GStar` with no maximality premise and may be empty, so the grammar
reads a `#` behind the handle and a white as a comment.  The scanner reads it as the prefix (`[93]`,
which YAML 1.2.2 makes non-empty and lets start with `#`), then checks its escapes and what follows it.
So `%TAG ! #%⏎---` is a member refused with `malformedUriEscape` (38) and `%TAG ! # a⏎---` a member
refused with `directiveTrailingContent` (9): `IffGapCensus` registers both as refuters of their
`scans` leaves.  No scanner or grammar edit.
-/

namespace L4YAML.Tests.Guards.TagPrefixCommentRefused

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.Converse L4YAML.Proofs.Serialization.EventsOf

def end3 : List Char := ['-', '-', '-']

/-- `%TAG !` then a comment `c` (white, `#`, text) and a line feed: the handle `!`, the empty prefix. -/
lemma tagDirective (c rest : List Char) (hc : ∀ x ∈ c, isCommentTextChar x)
    (hd : [Event.declareTag "!"] = (declaredHandle
      ('%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ ['\n']))).toList.map .declareTag) :
    TLDirective ⟨'%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ '\n' :: rest), 0⟩ ⟨rest, 0⟩
      [.declareTag "!"] := by
  have text : ∀ (c : List Char) (col : Nat), (∀ x ∈ c, isCommentTextChar x) →
      GStar SCommentChar ⟨c ++ '\n' :: rest, col⟩ ⟨'\n' :: rest, col + c.length⟩ := by
    intro c
    induction c with
    | nil => intro col _; exact .nil _
    | cons x c ih =>
      intro col h
      have := ih (col + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact .cons _ _ _ (GChar.mk x _ col (h x List.mem_cons_self))
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using this)
  refine ⟨SLDirective.tag _ 0 ⟨'!' :: ' ' :: '#' :: (c ++ '\n' :: rest), 5⟩ ⟨' ' :: '#' :: (c ++ '\n' :: rest), 6⟩
      ⟨' ' :: '#' :: (c ++ '\n' :: rest), 6⟩ ⟨' ' :: '#' :: (c ++ '\n' :: rest), 6⟩ _
      (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNsChar; decide))
      (.cons _ _ _ (SSWhite.space _ 4) (.nil _))
      (.cons _ _ _ (GChar.mk '!' _ 5 (Or.inr rfl)) (.nil _))
      (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isWordCharProp; decide))
      ⟨['!'], rfl, Or.inl rfl⟩
      (.nil _) (.nil _)
      (.withComment _ ⟨rest, 0⟩ _ (.withSep _ ⟨'#' :: (c ++ '\n' :: rest), 7⟩ ⟨'\n' :: rest, 8 + c.length⟩ _
        (.whites _ _ (GPlus.mk _ _ _ (SSWhite.space _ 6) (.nil _)))
        (.some _ _ (.mk _ 7 _ (text c 8 hc))) (.break _ _ (SBBreak.lf _ _))) (.nil _))
      ⟨[], rfl, by decide⟩, ?_⟩
  have e : span ⟨'%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ '\n' :: rest), 0⟩ ⟨rest, 0⟩ =
      '%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ ['\n']) := by
    have h : ('%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ '\n' :: rest)).length - rest.length =
        ('%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ ['\n'])).length := by simp; omega
    have h2 : '%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ '\n' :: rest) =
        ('%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ ['\n'])) ++ rest := by simp
    simp only [span, h]; rw [h2]; exact List.take_left' rfl
  rw [e]; exact hd

/-- The stream: one directive, `---`, the empty document. -/
lemma read (c : List Char) (hc : ∀ x ∈ c, isCommentTextChar x)
    (hd : [Event.declareTag "!"] = (declaredHandle
      ('%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ ['\n']))).toList.map .declareTag) :
    TLYamlStream ⟨'%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ '\n' :: end3), 0⟩ ⟨[], 3⟩
      [Event.beginDocument, .declareTag "!"] := by
  have h := TLYamlStream.single ⟨'%' :: 'T' :: 'A' :: 'G' :: ' ' :: '!' :: ' ' :: '#' :: (c ++ '\n' :: end3), 0⟩
    _ ⟨[], 3⟩ ⟨[], 3⟩ _ [] (.comments _ _ (.nil _))
    (.some _ _ _ (.directive _ _ _
      (TLDirectiveDocument.mk _ ⟨end3, 0⟩ ⟨[], 3⟩ ⟨[], 3⟩ _ _
        (.plain _ _ _ (TPlus.mk _ _ _ _ _ ⟨tagDirective c end3 hc hd, fun ⟨_, hr, _⟩ => by simp at hr⟩ (.nil _)))
        (SCDirectivesEnd.mk [])
        (TAlt.right _ _ _ (TSeq.mk _ ⟨[], 3⟩ _ [] []
          ⟨GEps.mk _, rfl⟩ ⟨.withComment _ _ _ (.noSep _ _ (.eof 3)) (.nil _), rfl⟩)))))
    (.nil _)
  simpa using h

/-- the constructor `scan` refuses with (99: scans) -/
def refusedWith (i : String) : Nat := match scan i with | .error e => e.ctorIdx | .ok _ => 99

/-- `%TAG ! #%⏎---`: a member, refused with `malformedUriEscape` (38). -/
lemma member_38 : ExactSurfaceLanguage "%TAG ! #%\n---" ∧ TraceWellFormed "%TAG ! #%\n---" :=
  have h : TraceOf "%TAG ! #%\n---" _ := ⟨3, read ['%'] (by simp [isCommentTextChar, isLineBreakProp, isLineFeedProp, isCarriageReturnProp]) (by decide)⟩
  ⟨⟨_, h⟩, fun _ h' => traceOf_det h' h ▸ (checkFrom_correct _ _).1 (by decide)⟩
#guard refusedWith "%TAG ! #%\n---" == 38

/-- `%TAG ! # a⏎---`: a member, refused with `directiveTrailingContent` (9). -/
lemma member_9 : ExactSurfaceLanguage "%TAG ! # a\n---" ∧ TraceWellFormed "%TAG ! # a\n---" :=
  have h : TraceOf "%TAG ! # a\n---" _ := ⟨3, read [' ', 'a'] (by simp [isCommentTextChar, isLineBreakProp, isLineFeedProp, isCarriageReturnProp]) (by decide)⟩
  ⟨⟨_, h⟩, fun _ h' => traceOf_det h' h ▸ (checkFrom_correct _ _).1 (by decide)⟩
#guard refusedWith "%TAG ! # a\n---" == 9


/-- A member refused with constructor `k`: the negation of `ScansAt k`, unfolded. -/
def RefusedMember (k : Nat) : Prop :=
  ∃ input e, scan input = .error e ∧ e.ctorIdx = k ∧ ExactSurfaceLanguage input ∧ TraceWellFormed input

lemma refusedMember_of {i : String} {k : Nat} (h : refusedWith i = k) (hk : k ≠ 99)
    (hm : ExactSurfaceLanguage i ∧ TraceWellFormed i) : RefusedMember k := by
  unfold refusedWith at h
  split at h
  · next e he => exact ⟨i, e, he, h, hm⟩
  · exact absurd h.symm hk

lemma refusedMember_38 : RefusedMember 38 := refusedMember_of (by native_decide) (by decide) member_38
lemma refusedMember_9 : RefusedMember 9 := refusedMember_of (by native_decide) (by decide) member_9

/-- The neighbours: the same lines with a prefix in front of the comment scan, and so does the empty prefix. -/
def neighbours : Bool :=
  ["%TAG ! a #%\n---", "%TAG ! a # a\n---", "%TAG !\n---", "%TAG ! #a\n---", "%TAG ! #%41\n---",
    "%TAG ! %\n---", "%TAG ! a b\n---", "%TAG ! #% a\n---"].map refusedWith == [99, 99, 99, 99, 99, 38, 9, 38]
#guard neighbours

end L4YAML.Tests.Guards.TagPrefixCommentRefused
