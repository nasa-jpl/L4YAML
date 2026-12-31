import Tests.Guards.Proofs.Section77.GrammarSuccessQuoteUntil
import Tests.Guards.Proofs.Section77.GrammarFlowSuccessfulPart
import Tests.Guards.Proofs.Section77.GrammarTapeDirective
import Tests.Guards.Proofs.Section77.GrammarTapeNext
import Tests.Guards.Proofs.Section77.GrammarTapeAnchor
import Tests.Guards.Proofs.Section77.GrammarTapeAlias
import Tests.Guards.Proofs.Section77.GrammarActualStops
import Tests.Guards.Proofs.Section77.GrammarTapeTag
import L4YAML.Proofs.Scanner.StepFacts
import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
import Tests.Guards.Proofs.Section77.GrammarTapeDirective
import Tests.Guards.Proofs.Section77.GrammarTapeNext
import Tests.Guards.Proofs.Section77.GrammarTapeAnchor
import Tests.Guards.Proofs.Section77.GrammarTapeAlias
import Tests.Guards.Proofs.Section77.GrammarActualStops
import Tests.Guards.Proofs.Section77.GrammarTapeTag
import L4YAML.Proofs.Scanner.StepFacts
import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
import Tests.Guards.Proofs.Section77.GrammarFlowFollowTape
import Tests.Guards.Proofs.Section77.GrammarContextTape
import Tests.Guards.Proofs.Section77.GrammarTapeDirective
import Tests.Guards.Proofs.Section77.GrammarTapeNext
import Tests.Guards.Proofs.Section77.GrammarTapeAnchor
import Tests.Guards.Proofs.Section77.GrammarTapeAlias
import Tests.Guards.Proofs.Section77.GrammarActualStops
import Tests.Guards.Proofs.Section77.GrammarTapeTag
import L4YAML.Proofs.Scanner.StepFacts
import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
import Tests.Guards.Proofs.Section77.GrammarTapeAnchor
import L4YAML.Proofs.Production.NodeProduction
import Tests.Guards.Proofs.Section77.GrammarSuccessfulRecipe
import Tests.Guards.Proofs.Section77.GrammarDocumentWindow
import Tests.Guards.Proofs.Section77.GrammarOwnedQuestionAccept
import Tests.Guards.Proofs.Section77.GrammarTrackedFlowAccept
import Tests.Guards.Proofs.Section77.GrammarPlainDispatchAccept
import Tests.Guards.Proofs.Section77.GrammarNativeLanding
import Tests.Guards.Proofs.Section77.GrammarOwnedColonCut
import Tests.Guards.Proofs.Section77.GrammarDocumentWindow
import Tests.Guards.Proofs.Section77.GrammarOwnedQuestionAccept
import Tests.Guards.Proofs.Section77.GrammarTrackedFlowAccept
import Tests.Guards.Proofs.Section77.GrammarPlainDispatchAccept
import Tests.Guards.Proofs.Section77.GrammarNativeLanding
import Tests.Guards.Proofs.Section77.GrammarOwnedColonCut
import Tests.Guards.Proofs.Section77.GrammarSourceQuote
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeQuoteSpan
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe


open L4YAML.Tests.Guards.GrammarSourceQuote
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance




open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarTrackedSpanCut L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarOwnedColonCut (OwnerReceipt)
open L4YAML.Tests.Guards.GrammarSourceTapeSpan

open L4YAML.Tests.Guards.GrammarSourceQuote

open L4YAML.Tests.Guards.GrammarAcceptancePlan

namespace L4YAML.Tests.Guards.GrammarBlockSuccessfulPart



/-- Every actual selected significant source fragment strictly advances;
virtual grammar document-prefix comments are transparent. -/
def SelectedProgress (q r : SurfPos) : Prop := r.chars.length<q.chars.length

open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRoleTape (Read Need)
open L4YAML.Tests.Guards.GrammarOuterTrailing (OuterEnd)




open L4YAML.Tests.Guards.GrammarSignificant (OutsideHead)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarRoleTape (Need)


open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut (ExplicitDelta)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut (Delta)
open L4YAML.Tests.Guards.GrammarOwnedColonCut (OwnerReceipt colon_sig)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)








end L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
