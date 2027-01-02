module
public import L4YAML.Proofs.GrammarEquivalence.PropertyRouteCarrier
public import L4YAML.Proofs.GrammarEquivalence.TraceSidesCensus

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CursorReplay
namespace L4YAML.Tests.Guards.TraceColonRest
/-- The entire colon obligation is discharged at a successful depth-zero step.
This composes the four previously paid residual sides with the new universal residue proof. -/
lemma block_colon_owed_false {input : String} {sc p s' : ScannerState}
    (B : BaseStep input sc s')
    (hp : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (hg : BlockGate p ':') (hi : IndicatorStep p s' ':') :
    ¬ ColonOwed ⟨input.toList, 0⟩ sc p := by
  have h0' : s'.flowLevel = 0 := by
    have h := dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    change s'.flowLevel = (adOf p).flowLevel at h
    rw [adOf_flowLevel, preprocess_preserves_flowLevel _ _ _ hp, B.2.1] at h
    exact h
  intro h
  rcases h.split with h | h | h | h | h
  · exact sideColonKeySide input sc s' p B h0' hp hg hi h
  · exact sideColonExplicit input sc s' p B h0' hp hg hi h
  · exact sideColonLine input sc s' p B h0' hp hg hi h
  · exact sideColonNoKey input sc s' p B h0' hp hg hi h
  · exact not_colonOwedRest B hp hg hi h

end L4YAML.Tests.Guards.TraceColonRest
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute L4YAML.Tests.Guards.PropertyRouteCarrier
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus
namespace L4YAML.Tests.Guards.RepairedTraceCut






end L4YAML.Tests.Guards.RepairedTraceCut
