import Tests.Guards.Proofs.Section77.GrammarOwnedQuestionAccept
import Tests.Guards.Proofs.Section77.GrammarTrackedFlowAccept
import Tests.Guards.Proofs.Section77.GrammarPlainDispatchAccept
import Tests.Guards.Proofs.Section77.GrammarNativeLanding
import Tests.Guards.Proofs.Section77.GrammarOwnedColonCut
import Tests.Guards.Proofs.Section77.GrammarTrackedFlowAccept
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedCut


open L4YAML.Tests.Guards.GrammarOwnedQuestionAccept
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
namespace L4YAML.Tests.Guards.GrammarOwnedDispatch

/-- One native dispatch covers the five collection punctuation bytes and
both indicator bytes; it carries exact grammar ownership through every
transition. No caller supplies a scanner key-line equality. -/
def Indicator (s p : ScannerState) (c : Char) : Prop :=
  FlowChar c ∨ (c=':' ∧ ((p.peekAt? 1).all (fun x => isBlankBool x || isFlowIndicatorBool x)=true ∨ nativeRole s=.json)) ∨
  (c='?' ∧ (p.peekAt? 1).all isBlankBool=true)




end L4YAML.Tests.Guards.GrammarOwnedDispatch
