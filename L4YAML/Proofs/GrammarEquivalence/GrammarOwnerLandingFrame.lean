module
public import L4YAML.Proofs.GrammarEquivalence.NodePropertyAtStep
public import L4YAML.Proofs.GrammarEquivalence.UndefinedAliasAtStep
public import L4YAML.Proofs.GrammarEquivalence.GrammarFullPreprocessTab
public import L4YAML.Proofs.GrammarEquivalence.GrammarHistorySelection
public import L4YAML.Proofs.GrammarEquivalence.StreamFresh
public import L4YAML.Proofs.GrammarEquivalence.StreamLanding
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardSource
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus
public import L4YAML.Proofs.GrammarEquivalence.UniversalShape27
public import L4YAML.Proofs.GrammarEquivalence.FuelClosure
public import L4YAML.Proofs.GrammarEquivalence.ActualTripleSeparation
public import L4YAML.Proofs.GrammarEquivalence.KeyContentComplete
public import L4YAML.Proofs.GrammarEquivalence.GrammarMapFrameGuard
public import L4YAML.Proofs.GrammarEquivalence.BareDocumentAtStep

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarUnwindTrailing L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarOwnerLandingFrame

/-- A collection opener may land one column to the left of the owner's
normal child floor (indentless sequence). This is still exact preparation,
not a fabricated scalar custody. -/
def OwnerLanding (o : Owner) (q : SurfPos) : Prop :=
  ∃ a, OwnerStart o a ∧ PrepPlan o.floor a q

lemma owner_landing_floor {i : String} {s : ScannerState} {o : Owner} {q : SurfPos}
    (hw : NativeWarrant i s o) (h : OwnerLanding o q)
    (hal : skipSep q=skipSep (surf i s)) : NativeFloor s=o.floor ∧ s.flowLevel=0 := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,u,hb,hpath,hseg,hz,hf,hal',_⟩ := hw
  have he := owner_start_unique ha hb
  subst b
  exact prep_plan_transports ht hpath hseg hz hf hal' hal

lemma owner_landing_preprocess_safe {i : String} {s : ScannerState} {A : Warrant} {o : Owner} {q : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hh : HashReady s)
    (ha : A o) (h : OwnerLanding o q) (hcol : o.floor≤q.col+1) (hstop : SepStop q) :
    TrailingAtStep.Ok false (scanNextToken_preprocess s) := by
  apply prep_safe_of_no_pop
  intro t hs hm
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  have hland := raw_landing hsp hh hs hm
  have hq : skipSep sp=q := by have hh := hb.aligned; rw [surf_of_corr (prefix_input path) hsp] at hh; rw [←hh,skipSep_stop hstop]
  rw [hq] at hland
  have hfloor := (owner_landing_floor (hb.env o ha) h hb.aligned).1
  have hind := skipToContent_preserves_indents s t hs
  have hci : t.currentIndent=s.currentIndent := by unfold ScannerState.currentIndent; rw [hind]
  rw [hci,←hland.col_eq]
  unfold NativeFloor at hfloor
  omega

end L4YAML.Tests.Guards.GrammarOwnerLandingFrame
