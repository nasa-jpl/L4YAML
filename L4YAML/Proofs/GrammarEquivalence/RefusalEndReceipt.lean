module
public import L4YAML.Proofs.GrammarEquivalence.RefusalFlowEnd
public import L4YAML.Proofs.GrammarEquivalence.RefusalLocal
public import L4YAML.Proofs.GrammarEquivalence.OwedHere

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.PreprocessProduction
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.RefusalFlowEnd
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.RefusalEndReceipt

/-- The native EOF receipt already distinguishes a consumed separator from a
comment that begins at the physical cursor. Reuse it rather than re-lexing. -/
lemma exhausted_of_scan_none {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok none) : Exhausted (surf i s) := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨f,hcomment,hf,_⟩ := L4YAML.Proofs.StreamAccum.preprocess_none_ssl_comments s sp hcorr
    (preprocess_none_of_scan_none h)
  have he : skipSep sp = skipSep f := by
    rcases hcomment with hl | ⟨_,c,b,hc,hb,hr⟩
    · exact sslComments_skip hl
    · exact (optText_comment_skip (.some _ _ hc) hb).trans (gstar_slComment_skip hr)
  unfold Exhausted
  rw [L4YAML.Tests.Guards.OwedHere.surf_of_corr (prefix_input path) hcorr,he]
  simp [skipSep,hf,skip]

end L4YAML.Tests.Guards.RefusalEndReceipt
