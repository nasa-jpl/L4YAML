module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutPlainFloor

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarLayoutStreamRun L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor (RootEnv)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarDispatchChoice

/-- The grammar identifies the native dispatch arm without assuming that its
guards pass. A recognized structural or indicator branch can fail, but it
cannot fall through as an unknown byte. The residual content arm has an
actual lexical start witness. -/
inductive Choice (p : ScannerState) (c : Char) : Prop where
  | structural : scanNextToken_dispatchStructural p c ≠ .ok none → Choice p c
  | flow : scanNextToken_dispatchFlowIndicators (adOf p) c ≠ .ok none → Choice p c
  | block : scanNextToken_dispatchBlockIndicators (adOf p) c ≠ .ok none → Choice p c
  | content : (c='&' ∨ c='*' ∨ c='!' ∨ c='|' ∨ c='>' ∨ c='"' ∨ c='\'' ∨
      canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) → Choice p c






lemma plain_first_can {p : ScannerState} {q r : SurfPos} {b : Bool} {c : Char}
    (hc : ScannerSurfCorr p q) (hf : p.inFlow=b) (hh : q.chars.head?=some c)
    (hg : PlainFirstOk b q r) :
    canStartPlainScalarBool c (p.peekAt? 1) p.inFlow=true := by
  cases hg with
  | nonIndicator ch rest col hs hi =>
    simp at hh; subst c
    have hne : ¬(ch='-' ∨ ch='?' ∨ ch=':') := by rintro (rfl|rfl|rfl) <;> contradiction
    cases b <;> simp [isPlainSafeBool] at hs <;> simp [canStartPlainScalarBool,hne,hi,hf,hs]
  | indicator ch next rest col hi hs =>
    simp at hh; subst c
    have hpk : p.peekAt? 1=some next := by rw [peekAt_of_corr hc]; rfl
    simp only [canStartPlainScalarBool,hi,if_true,hpk,hf]
    cases b <;> simpa [isPlainSafeBool] using hs










end L4YAML.Tests.Guards.GrammarDispatchChoice
