module
public import L4YAML.Proofs.GrammarEquivalence.QuotedFloorWalk
public import L4YAML.Proofs.Output.EmitterScannability.ScanSteps

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.EmitterScannability
open L4YAML.Proofs.PreprocessIndentStable (currentIndent_of_indents_eq)
open L4YAML.Tests.Guards.GrammarQuoteFloor L4YAML.Tests.Guards.QuotedSentinel
open L4YAML.Tests.Guards.QuotedFloorWalk (dq_length sq_length)
namespace L4YAML.Tests.Guards.QuotedTabFold

/-- Exact native fold before its tab check: the authentic line-break,
blank-line and indentation prefixes leave an actual tab in the retained
source span. Since that tab cannot precede the source floor, the scanner's
refusal is impossible. This proof applies to either quote style. -/
lemma fold_accept {n : Nat} {s : ScannerState} {q z : SurfPos} {c : Char}
    {f : SurfPos → SurfPos} (hf : WsInv f)
    (hlen : ∀ b, f b=tail z → z.chars.length<b.chars.length)
    (hcorr : ScannerSurfCorr s q) (hspan : Span n q z)
    (hend : f q=tail z) (hfloor : s.currentIndent < (n:Int))
    (hpk : s.peek?=some c) (hb : isLineBreakBool c=true) :
    ∃ t, foldQuotedNewlines s=.ok t := by
  let l := foldQuotedNewlinesLoop (consumeNewline s) 0 (s.inputEnd-(consumeNewline s).offset+1)
  let land := skipSpaces l.1
  obtain ⟨a,hbr,hca⟩ := consumeNewline_sbreak_corr s q c hcorr hpk hb
  obtain ⟨b,hem,hcb⟩ := foldQuotedNewlinesLoop_prod (consumeNewline s) a 0 _ hca
  obtain ⟨k,d,hi,hcd⟩ := skipSpaces_corr l.1 b hcb
  have hd := ((hf.sbbreak hbr).trans ((hf.gstar_slEmpty hem).trans (hf.sindent hi))).symm.trans hend
  have hspan' := hspan.drop (((br 0 hbr).trans (atom hem fun _ _ h => empty 0 h (by omega))).trans (indent 0 hi))
    (Nat.le_of_lt (hlen d hd))
  have hc : land.currentIndent=s.currentIndent := by
    apply currentIndent_of_indents_eq
    unfold land l
    rw [skipSpaces_preserves_indents,foldQuotedNewlinesLoop_preserves_indents,consumeNewline_preserves_indents]
  unfold foldQuotedNewlines; dsimp only []
  split
  · rename_i hgate
    split
    · rename_i htab
      have ht : land.peek?=some '\t' := htab
      have hhead : d.chars.head?=some '\t' := (peek_eq_head_of_corr hcd).symm.trans ht
      have hn := hspan'.head_tab_floor (hlen d hd) hhead
      have hle : (land.col:Int)≤land.currentIndent := hgate
      have he : d.col=land.col := hcd.col_eq
      rw [←he,hc] at hle
      omega
    · split <;> exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

lemma dq_fold_accept {n : Nat} {s : ScannerState} {q z : SurfPos} {c : Char}
    (hc : ScannerSurfCorr s q) (hspan : Span n q z) (hend : dqSent q=tail z)
    (hfloor : s.currentIndent < (n:Int)) (hpk : s.peek?=some c) (hb : isLineBreakBool c=true) :
    ∃ t, foldQuotedNewlines s=.ok t :=
  fold_accept dqSent_ws (fun _ => dq_length) hc hspan hend hfloor hpk hb

lemma sq_fold_accept {n : Nat} {s : ScannerState} {q z : SurfPos} {c : Char}
    (hc : ScannerSurfCorr s q) (hspan : Span n q z) (hend : sqSent q=tail z)
    (hfloor : s.currentIndent < (n:Int)) (hpk : s.peek?=some c) (hb : isLineBreakBool c=true) :
    ∃ t, foldQuotedNewlines s=.ok t :=
  fold_accept sqSent_ws (fun _ => sq_length) hc hspan hend hfloor hpk hb
end L4YAML.Tests.Guards.QuotedTabFold
