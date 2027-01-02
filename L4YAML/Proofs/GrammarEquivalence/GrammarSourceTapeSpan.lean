module
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainExactMarker
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentTypedStop
public import L4YAML.Proofs.GrammarEquivalence.GrammarNormalizedFold
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.Foundation.SurfaceSpanSupply

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape (Role Read Action)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (Tape)
namespace L4YAML.Tests.Guards.GrammarSourceTapeSpan

/-- Each source read owns an actual contiguous suffix of the input text. -/
lemma read_suffix {mode : Bool} {q r : SurfPos} {act : Action}
    (h : Read mode q r act) : r.chars <:+ q.chars := by
  cases h with
  | sep h => exact sSeparate_suffix h
  | inlineSep h => exact sSeparateInLine_suffix h
  | indent h => exact sIndent_suffix h
  | comments h => exact sslComments_suffix h
  | lineComment h => exact slComment_suffix h
  | docPrefix h => exact slDocumentPrefix_suffix h
  | directive h => exact slDirective_suffix h
  | docStart h => exact scDirectivesEnd_suffix h
  | docEnd h => exact scDocumentEnd_suffix h
  | emptyNode h => cases h; exact List.suffix_refl _
  | plain h _ _ => exact snsPlain_suffix h
  | quotedSingle h _ _ => exact scSingleQuoted_suffix h
  | quotedDouble h _ => exact scDoubleQuoted_suffix h
  | literal h _ => exact sclLiteral_suffix h
  | folded h _ => exact sclFolded_suffix h
  | tag h _ => exact scNsTagProperty_suffix h
  | anchor h => exact scNsAnchorProperty_suffix h
  | alias h _ => exact scNsAliasNode_suffix h
  | dash h => exact glit_suffix h
  | question h _ => exact glit_suffix h
  | colon h _ => exact glit_suffix h
  | gluedColon h => exact glit_suffix h
  | comma h => exact glit_suffix h

lemma fragment_suffix {q r : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Fragment q r a b u v ps qs) : r.chars <:+ q.chars := by
  cases h with
  | neutral h _ _ => exact read_suffix h
  | seqOpen h _ => exact glit_suffix h
  | seqClose h _ => exact glit_suffix h
  | mapOpen h _ => exact glit_suffix h
  | mapClose h _ => exact glit_suffix h

/-- A tape ending at a document boundary cannot contain a read that extends
past that boundary. Pending key wrappers preserve the same source span. -/
lemma tape_suffix {q r : SurfPos} {a b ps qs : List Bool} {u v : Role}
    {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape q r a b u v ps qs ls ex floor lock) : r.chars <:+ q.chars := by
  induction h with
  | nil _ => exact List.suffix_refl _
  | atom h _ _ _ _ => exact fragment_suffix h
  | append _ _ ih1 ih2 => exact ih2.trans ih1
  | pending _ _ _ _ _ _ hl _ h _ _ ih => exact (fragment_suffix h).trans ih
  | started _ _ _ _ hl _ h _ _ ih => exact (fragment_suffix h).trans ih
  | explicitPending _ _ _ _ hl _ h _ _ ih => exact (fragment_suffix h).trans ih
  | explicitStarted _ _ _ hl _ h _ _ ih => exact (fragment_suffix h).trans ih

end L4YAML.Tests.Guards.GrammarSourceTapeSpan
