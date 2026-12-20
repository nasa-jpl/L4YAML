module

public import L4YAML.Proofs.Serialization.TraceOf.Document
public meta import L4YAML.Proofs.Serialization.TraceOf.Document

/-! # `traceOf_unique` against `[206] c-forbidden` (Rule 2): the refutations, closed

`[207] l-bare-document` is `s-l+block-node(-1,BLOCK-IN)` *excluding `c-forbidden` content*.
Before item 666 `TLBareDocument` carried no such exclusion, so a column-0 `...` / `---` line was
both a continuation line of a plain scalar and a document marker.  `TLBareDocument.mk` now takes
`SForbiddenFree`: the folded reading's span is refused (`plainOverMarker_not_free`), the marker
readings stand. -/

namespace L4YAML.Tests.Guards.TraceOfForbiddenAmbiguity

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf

private lemma nsc_a : isNsChar 'a' := by unfold isNsChar; decide
private lemma nsc_dot : isNsChar '.' := by unfold isNsChar; decide
private lemma nsc_dash : isNsChar '-' := by unfold isNsChar; decide
private lemma notInd_a : ¬ isIndicatorProp 'a' := by unfold isIndicatorProp; decide

private lemma eofComments (col : Nat) : SSLComments ⟨[], col⟩ ⟨[], col⟩ :=
  .withComment _ _ _ (.noSep _ _ (.eof col)) (.nil _)

/-- The plain scalar `a m m m` folded over the break: `[69]` grants the continuation line
indent 0 at `n = 0`, and `m` is an `ns-plain-safe` character. -/
private lemma plainOverMarker (m : Char) (hns : isNsChar m) (hc : m ≠ ':') (hh : m ≠ '#') :
    TBlockNode 0 .blockIn ⟨['a', '\n', m, m, m], 0⟩ ⟨[], 3⟩ [] :=
  .flowInBlock 0 .blockIn _ _ ⟨[], 3⟩ _ []
    (.inline 0 _ _ (.startOfLine _)) (by first | exact .of_same | exact .of_succ | decide)
    (.content 0 .flowOut _ _ [] (.plain 0 .flowOut _ _
      (SNsPlainMultiLine.mk 0 .flowOut _ ⟨['\n', m, m, m], 1⟩ _
        (SNsPlainOneLine.mk .flowOut _ _ _
          (SNsPlainFirst.nonIndicator .flowOut 'a' _ 0 nsc_a notInd_a) (.nil _))
        (.cons _ ⟨[], 3⟩ _
          (SSNsPlainNextLine.mk 0 .flowOut _ _ ⟨[m, m, m], 0⟩ ⟨[m, m, m], 0⟩ ⟨[m, m, m], 0⟩
            ⟨[m, m], 1⟩ _
            (.nil _) (SBBreak.lf _ 1) (.nil _)
            (SFlowLinePrefix.mk 0 _ _ _ (.zero _) (.none _))
            (SNsPlainChar.safe .flowOut m _ 0 hns hc hh)
            (.cons _ ⟨[m], 2⟩ _
              (SNbNsPlainInLineEntry.mk .flowOut _ _ _ (.nil _)
                (SNsPlainChar.safe .flowOut m _ 1 hns hc hh))
              (.cons _ ⟨[], 3⟩ _
                (SNbNsPlainInLineEntry.mk .flowOut _ _ _ (.nil _)
                  (SNsPlainChar.safe .flowOut m _ 2 hns hc hh))
                (.nil _))))
          (.nil _)))))
    (eofComments 3)

/-- The bare document `a⏎`, ending at the start of the marker line. -/
private lemma docA (rest : List Char) :
    TBlockNode 0 .blockIn ⟨'a' :: '\n' :: rest, 0⟩ ⟨rest, 0⟩ [] :=
  .flowInBlock 0 .blockIn _ _ ⟨'\n' :: rest, 1⟩ _ []
    (.inline 0 _ _ (.startOfLine _)) (by first | exact .of_same | exact .of_succ | decide)
    (.content 0 .flowOut _ _ [] (.plain 0 .flowOut _ _
      (SNsPlainMultiLine.mk 0 .flowOut _ ⟨'\n' :: rest, 1⟩ _
        (SNsPlainOneLine.mk .flowOut _ _ _
          (SNsPlainFirst.nonIndicator .flowOut 'a' _ 0 nsc_a notInd_a) (.nil _))
        (.nil _))))
    (.withComment _ ⟨rest, 0⟩ _ (.noSep _ _ (.break _ _ (SBBreak.lf _ 1))) (.nil _))

/-- The span of `a⏎`, up to the marker line: its only line start is `a`. -/
private lemma freeA (rest : List Char) : SForbiddenFree ⟨'a' :: '\n' :: rest, 0⟩ ⟨rest, 0⟩ := by
  intro pre post hs hlt hl hf
  simp only [List.length_cons] at hlt
  match pre, hs, hlt, hl with
  | [], hs, _, _ => simp at hs; subst hs; cases hf
  | [_], hs, _, hl =>
    simp at hs
    rcases hl with ⟨h, _⟩ | ⟨b, hb, hbr⟩
    · cases h
    · simp at hb; subst hb; rw [← hs.1] at hbr
      exact absurd hbr (by unfold isLineBreakProp; decide)
  | _ :: _ :: _, _, hlt, _ => simp at hlt; omega

/-- **The folded reading is no `[207]`**: the span of the plain scalar `a m m m` holds a `[206]`
line start (`m` is `.` or `-`), so `TLBareDocument.mk` refuses it. -/
lemma plainOverMarker_not_free (m : Char) (hm : m = '.' ∨ m = '-') :
    ¬ SForbiddenFree ⟨['a', '\n', m, m, m], 0⟩ ⟨[], 3⟩ := fun h =>
  h ['a', '\n'] [m, m, m] rfl (by simp) (.inr ⟨'\n', rfl, by unfold isLineBreakProp; decide⟩)
    (by rcases hm with rfl | rfl
        · exact .documentEnd [] trivial
        · exact .directivesEnd [] trivial)

/-! ## Refutation 3 (CLOSED by `[206]` on `[207]`, item 666): `a⏎...` -/

/-- The folded reading's node is still a block node; only its span is refused. -/
lemma dotsPlain_node : TBlockNode 0 .blockIn ⟨['a', '\n', '.', '.', '.'], 0⟩ ⟨[], 3⟩ [] :=
  plainOverMarker '.' nsc_dot (by decide) (by decide)

/-- `a⏎`, then the `[205] l-document-suffix` `...` — the scanner's reading. -/
lemma traceOf_dotsMarker : TraceOf "a\n..." [Event.endDocument] := by
  have := TLYamlStream.single ⟨['a', '\n', '.', '.', '.'], 0⟩ _ ⟨['.', '.', '.'], 0⟩ ⟨[], 3⟩
    [] [Event.endDocument] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (TLBareDocument.mk _ _ _ (docA _) (freeA _))))
    (.cons _ ⟨[], 3⟩ _ _ [] (TLDocumentSuffix.mk _ _ _ (SCDocumentEnd.mk []) (eofComments 3)) (.nil _))
  exact ⟨RootBlockIndent.other (by decide), 3, by simpa using this⟩

/-! ## Refutation 4 (CLOSED by `[206]` on `[207]`, item 666): `a⏎---`, an explicit second document -/

lemma dashesPlain_node : TBlockNode 0 .blockIn ⟨['a', '\n', '-', '-', '-'], 0⟩ ⟨[], 3⟩ [] :=
  plainOverMarker '-' nsc_dash (by decide) (by decide)

/-- `a⏎`, then the explicit empty document `---` — the scanner's reading, and the
continuation `[211]` explicit-only keeps. -/
lemma traceOf_dashesMarker : TraceOf "a\n---" [Event.beginDocument] := by
  have := TLYamlStream.implicitContinue ⟨['a', '\n', '-', '-', '-'], 0⟩ ⟨['-', '-', '-'], 0⟩ _
    ⟨[], 3⟩ ⟨[], 3⟩ [] [Event.beginDocument] []
    (by simpa using (TLYamlStream.single _ _ _ _ [] [] (.comments _ _ (.nil _))
      (.some _ _ _ (.bare _ _ _ (.mk _ _ _ (docA _) (freeA _)))) (.nil _)))
    (.nil _)
    (.some _ _ _ (TLExplicitDocument.withContent _ ⟨[], 3⟩ _ []
      (SCDirectivesEnd.mk [])
      (TAlt.right _ _ _ (TSeq.mk _ ⟨[], 3⟩ _ [] [] ⟨GEps.mk _, rfl⟩ ⟨eofComments 3, rfl⟩))))
    (.nil _)
  exact ⟨RootBlockIndent.other (by decide), 3, by simpa using this⟩

end L4YAML.Tests.Guards.TraceOfForbiddenAmbiguity
