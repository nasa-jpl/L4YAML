module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.Serialization.TraceOf.DocBridge

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.NodeProduction


open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeDirective



lemma line_tail {r : SurfPos}
    (h : r.chars = [] ∨ ∃ x xs, r.chars = x :: xs ∧ isLineBreakBool x = true) :
    ∃ m, SSLComments r m := by
  obtain ⟨cs,col⟩ := r
  rcases h with h | ⟨x,xs,h,hx⟩
  · change cs = [] at h; subst cs
    exact ⟨_,.withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _)⟩
  · change cs = x :: xs at h; subst cs
    have he : x = '\n' ∨ x = '\r' := by simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] using hx
    rcases he with rfl | rfl
    · exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)⟩
    · cases xs with
      | nil => exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.cr _ _))) (.nil _)⟩
      | cons y ys =>
        by_cases hy : y = '\n'
        · subst y
          exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.crLf _ _))) (.nil _)⟩
        · exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.cr _ _))) (.nil _)⟩

lemma directive_receipt {s t : ScannerState} {q r : SurfPos}
    (h : SLDirective q r) (hc : ScannerSurfCorr s q)
    (hpk : s.peek? = some '%') (hd : scanDirective s = .ok t) :
    ∃ m, ScannerSurfCorr t m ∧ skipSep m = skipSep r := by
  obtain ⟨m,hs,hcm,htail,_⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDirective_trace s q hc hpk t hd
  obtain ⟨f,hf⟩ := line_tail htail
  have hd' := L4YAML.Proofs.StreamAccum.scannedDirective_toSL hs htail hf
  exact ⟨m,hcm,(sslComments_skip hf).trans ((directive_end hd').trans (directive_end h).symm)⟩





end L4YAML.Tests.Guards.GrammarTapeDirective
