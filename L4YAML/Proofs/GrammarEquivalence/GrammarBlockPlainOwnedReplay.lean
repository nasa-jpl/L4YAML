module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockOwnerWarrant
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPlainOwnerStop

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarDocumentEndCut (plain_multi_strict)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay

lemma plain_next_col {n : Nat} {c : YamlContext} {a b : SurfPos}
    (h : GStar (SSNsPlainNextLine n c) a b) (hc : 1≤a.col) : 1≤b.col := by
  induction h with
  | nil => exact hc
  | cons a m b h1 _ ih => exact ih (steps_col (nextLine_steps h1) hc)

lemma extended_source_end {n ci : Nat} {w : SurfPos} {b : Bool}
    (h : SourcePlainEnd n b w) (hf : ci=n) : ExtendedPlainEnd n ci b w := by
  subst ci
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨rfl,h⟩

/-- The lexical endpoint of an ORIGINAL block plain node follows from its
source custody, actual preceding native grant, actual original trailing
comments, and original owner follow. No native stop or floor premise. -/
lemma plain_endpoint_from_warrant {i : String} {s p t : ScannerState}
    {o : Owner} {q r e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) (hcorr : ScannerSurfCorr p q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hg : SNsPlainMultiLine o.floor .flowOut q r)
    (hcomment : SSLComments r e) (hfollow : OwnerFollow o.floor e)
    (hfree : SForbiddenFree q r) (hd : scanPlainScalar (adOf p)=.ok t) :
    skipSep (surf i t)=skipSep r ∧ t.flowLevel=0 := by
  obtain ⟨hf,hz⟩ := prepared_floor_at_custody hw hc he hcorr hp
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  have hadcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hdoc : (adOf p).col=0 → atDocumentBoundary (adOf p)=false :=
    fun _ => boundary_false hadcorr (forbidden_head hfree (plain_multi_strict hg))
  have hfloor : (o.floor:Int)>(adOf p).currentIndent := by
    unfold NativeFloor at hf
    omega
  have hci : (max 0 ((adOf p).currentIndent+1)).toNat≤o.floor := by exact Nat.le_of_eq hf
  cases hg with
  | mk _ first hfirst hnext =>
    have hfirstcol := block_first_line_col hfirst
    have hlastcol : 1≤r.col := plain_next_col hnext hfirstcol
    obtain ⟨w,b,hwhite,hstop,hstrict⟩ := comments_plain_end hcomment hlastcol hfollow
    obtain ⟨pre,hpre⟩ := snsPlainOneLine_suffix hfirst
    have hlen := L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_one_strict hfirst
    have hfree' : SForbiddenFree _ r := hfree.restrict hpre.symm (by intro hz; omega)
    have hnext' := block_nextLines_exact (by rfl : GrammarBlockPlainSource.BlockCtx .flowOut) hnext hfirstcol hfree'
    obtain ⟨u,_,hu,hcorr',_⟩ := scan_block_plain_extended (adOf p) hflow hadcorr
      (block_one_line_ok (by rfl) hfirst) hnext' hwhite (extended_source_end hstop hf)
      hstrict hdoc hfloor hci
    rw [hd] at hu
    cases hu
    constructor
    · rw [surf_of_corr (prefix_input (.step path hs)) hcorr']
      exact (gstar_sswhite_skip hwhite).symm
    · rw [scanPlainScalar_preserves_flowLevel _ _ hd,hadz]

end L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay
