module

public import Tests.AdversarialInstantiation.StartBehindHashRows
public meta import Tests.AdversarialInstantiation.StartBehindHashRows

/-!
# Item 1057 — rows for what stands behind a plain scalar, and the byte-level instance

Membership is `Tests.TraceEnum.traces`, a search not proved against `TraceOf`.
-/

@[expose] public section

open L4YAML L4YAML.Scanner L4YAML.CharPredicates

namespace Tests.AdversarialInstantiation.P1057
open P1056 (gRow)

/-! The byte-level instance: a read inside a character's bytes returns the default character `'A'`, which is
plain-safe and may start a plain scalar.  So, unlike a quote, "what was read" does not say what stands behind. -/
example : String.Pos.Raw.get "\uFEFF" ⟨1⟩ = 'A' := by decide
example : String.Pos.Raw.get "a\uFEFF" ⟨2⟩ = 'A' ∧ String.Pos.Raw.get "a\uFEFF" ⟨3⟩ = 'A' := by decide
example : (default : Char) = 'A' := rfl
#guard (isPlainSafeBool 'A' false, isPlainSafeBool 'A' true, canStartPlainScalarBool 'A' none false) == (true, true, true)

/-- Plain scalars with a byte order mark inside, at their end, behind their blanks, on a continuation line and
in front of one; one line and several. -/
def plainRows : List String := ["a\uFEFF", "a\uFEFFb", "a \uFEFF", "a\uFEFF b", "a b\uFEFF #c", "a\n\uFEFFb", "a\n \uFEFFb", "a\n b\uFEFF",
  "a\n b\uFEFF #c", "a: b\uFEFF", "a: b\uFEFF\nc: d", "a: b \uFEFF\nc: d", "a: b\n \uFEFF\nc: d", "a: b\n  c\uFEFF #d\ne: f",
  "- a\uFEFF\n- b", "- a\n  \uFEFF\n- b", "- a \uFEFF #c", "a\uFEFF: b", "a \uFEFF: b", "? a\uFEFF\n: b", "a\t\uFEFF\tb", "a\n\n\uFEFF\nb",
  "a\uFEFF\n", "a\uFEFF\n#c", "a\uFEFF\r\nb", "é\uFEFF #c", "a é\uFEFF", "\uFEFFa\uFEFF", "\uFEFFa \uFEFF #c", "a\uFEFF\uFEFF", "[a\uFEFF]", "{a: b\uFEFF}",
  "a", "a b", "a\n b", "a: b", "- a #c"]

/-! **L1 HELD**: behind a plain scalar off column 0 no byte order mark stands behind the cursor (9), at 6 member
and 38 other states (8).  With the mark in it an input is no member, so the members are the five plain ones. -/
#guard gRow true plainRows == [8, 0, 6, 1, 0, 0, 0, 0, 6, 0, 0, 0]
#guard gRow false plainRows == [50, 0, 35, 0, 0, 0, 0, 0, 38, 0, 0, 0]

end Tests.AdversarialInstantiation.P1057
