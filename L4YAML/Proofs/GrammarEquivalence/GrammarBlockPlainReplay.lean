module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPlainSource

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Acceptance


open L4YAML.Tests.Guards.GrammarBlockScalarSuccess L4YAML.Tests.Guards.GrammarBlockPlainSource
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart

open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Need Read Action)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockPlainReplay

lemma native_block_plain {p t : ScannerState} {c : Char}
    (hq : ¬ QuoteChar c) (ha : c≠'&') (hal : c≠'*') (htag : c≠'!')
    (hscalar : ¬ ScalarHeader c) (hd : scanNextToken_dispatchContent p c=.ok t) :
    canStartPlainScalarBool c (p.peekAt? 1) p.inFlow=true ∧ scanPlainScalar p=.ok t := by
  have hdq : c≠'"' := fun h => hq (.inl h)
  have hsq : c≠'\'' := fun h => hq (.inr h)
  have hli : c≠'|' := fun h => hscalar (.inl h)
  have hfo : c≠'>' := fun h => hscalar (.inr h)
  simp [scanNextToken_dispatchContent,ha,hal,htag,hdq,hsq,hli,hfo,bind,Except.bind,pure,Except.pure] at hd
  split at hd
  · rename_i h; exact ⟨h,hd⟩
  · cases hd



/-- The remaining source-only plain contract: the implicit key's colon, or
a block node's source floor and actual termination witness. All continuation
folds and document exclusion are reconstructed, not supplied by a native
scanner verdict. -/
inductive SourcePlainReceipt (p : ScannerState) (q r : SurfPos) : Prop where
  | key : SNsPlainOneLine .blockKey q r → KeyFollow r → SourcePlainReceipt p q r
  | node {n : Nat} {ctx : YamlContext} {land : SurfPos} {hadWhite : Bool} :
      GrammarBlockPlainSource.BlockCtx ctx → SNsPlainMultiLine n ctx q r →
      (n : Int)>(adOf p).currentIndent → (max 0 ((adOf p).currentIndent+1)).toNat≤n →
      GStar SSWhite r land →
      (PlainStopOk false hadWhite land.chars ∨ PlainBreakStopOk n (max 0 ((adOf p).currentIndent+1)).toNat land) →
      (hadWhite=true → land.chars.length<r.chars.length) → SourcePlainReceipt p q r

lemma block_first_line_col {ctx : YamlContext} {q r : SurfPos} (h : SNsPlainOneLine ctx q r) : 1≤r.col := by
  cases h with
  | mk _ _ hf hs => exact steps_col (GStar.imp' (fun _ _ he => PStep.entry (n:=0) he) hs) (first_col hf)

lemma exact_plain_endpoint {p t : ScannerState} {q r : SurfPos}
    (hf : (adOf p).inFlow=false) (hcorr : ScannerSurfCorr (adOf p) q)
    (hfree : SForbiddenFree q r) (hprogress : SelectedProgress q r)
    (hs : scanPlainScalar (adOf p)=.ok t) (hreceipt : SourcePlainReceipt p q r) :
    ∃ land, GStar SSWhite r land ∧ ScannerSurfCorr t land := by
  have hm : ExactMarkerFree q := forbidden_head hfree hprogress
  have hdoc : (adOf p).col=0 → atDocumentBoundary (adOf p)=false := fun _ => boundary_false hcorr hm
  cases hreceipt with
  | key h hg => exact actual_block_key_plain_exact (n:=0) hf hcorr h hg hdoc hs
  | node hc hg hfloor hci hw hstop hwhite =>
    cases hg with
    | mk _ first hfirst hnext =>
      have hlen := L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_one_strict hfirst
      obtain ⟨pre,hpre⟩ := L4YAML.Proofs.SurfaceSpan.snsPlainOneLine_suffix hfirst
      have hcol := block_first_line_col hfirst
      have hf' : SForbiddenFree _ r := hfree.restrict hpre.symm (by intro hz; omega)
      have hnext' := block_nextLines_exact hc hnext hcol hf'
      obtain ⟨u,_,hu,hcorr',_⟩ := scan_block_plain_exact (adOf p) hf hcorr (block_one_line_ok hc hfirst)
        hnext' hw hstop hwhite hdoc hfloor hci
      rw [hs] at hu
      cases hu
      exact ⟨_,hw,hcorr'⟩





end L4YAML.Tests.Guards.GrammarBlockPlainReplay
