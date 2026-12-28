import Tests.Guards.Proofs.PlainSidesSkeleton
/-! Item 1019: the two key-side hypotheses of `PlainSidesSkeleton.lean` that are false as stated, refuted on the
stated constants.  Nothing else is proved here. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)
open L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.PlainSidesCorrected
open L4YAML.Tests.Guards.PlainSides

/-- **`ValStart` is false at `b`**, column 0: the start of a line is a separation, so the comments alternative of
`Val` reads nothing there, and `b` is none of a blank, a break or the end. -/
lemma not_valStart : ¬ ValStart := fun h => by
  have := h 0 ['b'] 0 ⟨['b'], 0⟩ [] (.right _ _ _ ⟨.startOfLine _ _ (.nil _), rfl⟩)
  simp [colonEnd] at this

/-- The key `a` of `a:b⏎c`, read by the grammar in front of the first `:`. -/
lemma key_a : TImplicitKey ⟨"a:b\nc".toList, 0⟩ ⟨':' :: "b\nc".toList, 1⟩ [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0
    (by simp [isNsPlainSafe, isNsChar, isLineBreakProp, isWhiteSpaceProp, isPrintableProp, isLineFeedProp,
      isCarriageReturnProp, isSpaceProp, isTabProp]) (by simp [isIndicatorProp])) (.nil _)) (.none _)

/-- **`KeySaved` is false at `a:b⏎c`**, at the scanner's first step: the grammar reads the key `a`, the scanner's
scalar runs to the second line, and the key saved is on the first. -/
lemma not_keySaved : ∃ s', scanNextToken (scanSeed "a:b\nc") = .ok (some s') ∧
    ¬ KeySaved "a:b\nc" (scanSeed "a:b\nc") s' := by
  have h : ((scanNextToken (scanSeed "a:b\nc")).toOption.join.map keyOk) = some false := by decide +kernel
  have hq : skipSep (surf "a:b\nc" (scanSeed "a:b\nc")) = ⟨"a:b\nc".toList, 0⟩ := rfl
  match hs : scanNextToken (scanSeed "a:b\nc") with
  | .ok (some s') =>
    refine ⟨s', rfl, fun hK => ?_⟩
    have := (hK _ _ _ _ (hq ▸ key_a) rfl).1
    simp [hs, Except.toOption, this] at h
  | .ok none => simp [hs, Except.toOption] at h
  | .error _ => simp [hs, Except.toOption] at h

#print axioms not_valStart
#print axioms not_keySaved
end L4YAML.Tests.Guards.PlainSidesCorrected
