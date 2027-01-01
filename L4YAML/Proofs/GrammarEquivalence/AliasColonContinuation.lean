module
public import L4YAML.Proofs.Scanner.ColFloor
public import L4YAML.Proofs.Scanner.ScanStrictCoupling
public import L4YAML.Proofs.Scanner.CloseStaleExplicitKey
public import L4YAML.Proofs.Scanner.ScannerLinePreservation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.ColFloor
open L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.CloseStaleExplicitKey
namespace L4YAML.Tests.Guards.AliasColonContinuation

/-- The colon observed by the alias validator is precisely the next
preprocessed content character when the alias is on an ordinary line. -/
lemma colon_preprocess {s : ScannerState}
    (hn : s.needIndentCheck = false)
    (hc : (skipTrailingSpaces s (s.inputEnd - s.offset + 1)).peek? = some ':') :
    scanNextToken_preprocess s =
      .ok (some (closeStaleExplicitKey (saveSimpleKey (skipWhitespace s)), ':')) := by
  rw [skipTrailingSpaces_eq,skipWhitespaceLoop_saturate _ _ (by omega)] at hc
  have hw : skipToContentWs s = .ok (skipWhitespace s) := by simp [skipToContentWs,hn]
  have hcomm : skipToContentComment (skipWhitespace s) = skipWhitespace s := by
    simp [skipToContentComment,hc]
  have hskip : skipToContent s = .ok (skipWhitespace s) := by
    unfold skipToContent
    simp [skipToContentLoop,hw,hcomm,hc,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
  have hmore : (skipWhitespace s).hasMore = true := by
    unfold ScannerState.hasMore
    have h := L4YAML.Proofs.ScannerCoupling.peek_some_hasMore _ _ hc
    simpa using h
  have hn' : (skipWhitespace s).needIndentCheck = false :=
    (skipWhitespace_preserves_needIndentCheck s).trans hn
  unfold scanNextToken_preprocess
  simp only [bind,Except.bind,pure,Except.pure,hskip,hmore,hn',Bool.not_true,
    Bool.and_false,Bool.false_eq_true,ite_false,Nat.lt_irrefl,
    closeStaleExplicitKey_peek,saveSimpleKey_peek,hc]
  simp

/-- Preprocessing a real colon cannot report normal scanner termination. -/
lemma colon_no_eof {s : ScannerState}
    (hn : s.needIndentCheck = false)
    (hc : (skipTrailingSpaces s (s.inputEnd - s.offset + 1)).peek? = some ':') :
    scanNextToken s ≠ .ok none := by
  intro h
  unfold scanNextToken at h
  simp only [bind,Except.bind,pure,Except.pure,colon_preprocess hn hc] at h
  repeat' split at h
  all_goals simp_all

end L4YAML.Tests.Guards.AliasColonContinuation
