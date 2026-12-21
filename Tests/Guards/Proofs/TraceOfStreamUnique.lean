module

public import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
public meta import L4YAML.Proofs.Serialization.TraceOf.Document

/-! # `traceOf_unique` instantiated (Rule 2): the stream step on the empty input, `...`, `---`
and `---⏎...`, each under the document step `DocDet`, which stays a hypothesis.  `DocDet`'s
follow is needed: the empty document at `a` ends in front of `a`. -/

namespace L4YAML.Tests.Guards.TraceOfStreamUnique

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf

private lemma eofComments (col : Nat) : SSLComments ⟨[], col⟩ ⟨[], col⟩ :=
  .withComment _ _ _ (.noSep _ _ (.eof col)) (.nil _)

private lemma lfComments (r : List Char) (col : Nat) : SSLComments ⟨'\n' :: r, col⟩ ⟨r, 0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.«break» _ _ (.lf _ _))) (.nil _)

private abbrev eof (col : Nat) : SurfPos := ⟨[], col⟩

/-- The empty input's trace. -/
lemma traceOf_empty : TraceOf "" [] :=
  ⟨0, .single _ _ _ _ [] [] (.comments _ _ (.nil _)) (.none _) (.nil _)⟩

private lemma suffixAt (r : List Char) (m : SurfPos) (h : SSLComments ⟨r, 3⟩ m) :
    TLDocumentSuffix ⟨'.' :: '.' :: '.' :: r, 0⟩ m [.endDocument] :=
  .mk _ _ _ (.mk r) h

/-- `...`: one suffix. -/
lemma traceOf_dots : TraceOf "..." [.endDocument] :=
  ⟨3, .single _ _ _ _ [] [.endDocument] (.comments _ _ (.nil _)) (.none _)
    (.cons _ _ _ _ [] (suffixAt [] (eof 3) (eofComments 3)) (.nil _))⟩

private lemma emptyBody (r m : SurfPos) (h : SSLComments r m) : TLExplicitBody r m [] :=
  .right _ _ _ (.mk r r m [] [] ⟨.mk _, rfl⟩ ⟨h, rfl⟩)

/-- `---`: an explicit document with the empty body. -/
lemma traceOf_dashes : TraceOf "---" [.beginDocument] :=
  ⟨3, .single _ _ _ _ [.beginDocument] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.explicit _ _ _ (.withContent _ _ _ [] (.mk []) (emptyBody _ _ (eofComments 3)))))
    (.nil _)⟩

/-- `---⏎...`: the document, then its suffix. -/
lemma traceOf_dashes_dots : TraceOf "---\n..." [.beginDocument, .endDocument] :=
  ⟨3, .single _ ⟨"---\n...".toList, 0⟩ ⟨"...".toList, 0⟩ _ [.beginDocument] [.endDocument]
    (.comments _ _ (.nil _))
    (.some _ _ _ (.explicit _ _ _ (.withContent _ _ _ [] (.mk _) (emptyBody _ _ (lfComments _ 3)))))
    (.cons _ _ _ _ [] (suffixAt [] (eof 3) (eofComments 3)) (.nil _))⟩

/-- `traceOf_unique` at the four inputs: under the document step each has that one trace. -/
example (hD : DocDet) {ev : List Event} (h : TraceOf "" ev) : ev = [] :=
  traceOf_unique hD h traceOf_empty

example (hD : DocDet) {ev : List Event} (h : TraceOf "..." ev) : ev = [.endDocument] :=
  traceOf_unique hD h traceOf_dots

example (hD : DocDet) {ev : List Event} (h : TraceOf "---" ev) : ev = [.beginDocument] :=
  traceOf_unique hD h traceOf_dashes

example (hD : DocDet) {ev : List Event} (h : TraceOf "---\n..." ev) :
    ev = [.beginDocument, .endDocument] :=
  traceOf_unique hD h traceOf_dashes_dots

/-- The same four with no hypothesis (`traceOf_det`). -/
example {ev : List Event} (h : TraceOf "" ev) : ev = [] := traceOf_det h traceOf_empty

example {ev : List Event} (h : TraceOf "..." ev) : ev = [.endDocument] :=
  traceOf_det h traceOf_dots

example {ev : List Event} (h : TraceOf "---" ev) : ev = [.beginDocument] :=
  traceOf_det h traceOf_dashes

example {ev : List Event} (h : TraceOf "---\n..." ev) : ev = [.beginDocument, .endDocument] :=
  traceOf_det h traceOf_dashes_dots

private abbrev a0 : SurfPos := ⟨"a".toList, 0⟩

/-- The empty bare document at `a`: it ends in front of `a`. -/
lemma emptyDocAt_a : TLBareDocument a0 a0 [] :=
  .mk _ _ _ (.emptyNode 0 .blockIn _ _ (.startOfLine _ _ (.nil _))) (fun _ _ _ hlt _ => by
    simp at hlt)

/-- `DocDet`'s follow excludes that reading: `a` is neither the input's end nor `[206]`. -/
lemma not_docFollow_a : ¬ DocFollow (skipSep a0) := by
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · have e : skipSep a0 = a0 := by simp +decide [skipSep, skip]
    rw [e] at h
    cases h

/-- `DocDet` instantiated at the empty input: a bare document there with its follow is empty. -/
example (hD : DocDet) {m : SurfPos} {ev : List Event} (h : TLBareDocument (eof 0) m ev)
    (f : DocFollow (skipSep m)) : skipSep m = eof 0 ∧ ev = [] :=
  bare_of_follow hD h (.inl rfl) f

/-- `DocDet` instantiated in front of `---`: a bare document there with its follow is empty. -/
example (hD : DocDet) {m : SurfPos} {ev : List Event}
    (h : TLBareDocument ⟨"---".toList, 0⟩ m ev) (f : DocFollow (skipSep m)) : ev = [] :=
  (bare_of_follow hD h (.inr ⟨rfl, .directivesEnd [] trivial⟩) f).2

end L4YAML.Tests.Guards.TraceOfStreamUnique
