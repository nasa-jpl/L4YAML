module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainAcceptance
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowFollowTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarContextTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeDirective
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeAnchor
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeAlias
public import L4YAML.Proofs.GrammarEquivalence.GrammarActualStops
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeTag
public import L4YAML.Proofs.Scanner.StepFacts
public import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarAcceptancePlan

/-- Source-level witnesses of the common guards, shared by all grammar arms.
These concern only the native preprocessed and incoming states. -/
structure LandingGuards (s p : ScannerState) : Prop where
  dangling : scanNextToken_checkDanglingNode s p = .ok ()
  flowIndent : scanNextToken_checkFlowValueIndent s p = .ok ()

structure ContentGuards (p : ScannerState) : Prop where
  directives : scanNextToken_checkNoPendingDirectives p = .ok ()
  bare : scanNextToken_checkBareDocument p = .ok ()

/-- The grammar executable plan, not a proof that a successful step was
well-formed. Each constructor supplies the actual source dispatch evidence
BEFORE running the whole scanner step. -/
inductive Recipe (s : ScannerState) : Option ScannerState → Prop where
  | endOfInput : scanNextToken_preprocess s = .ok none → Recipe s none
  | structural {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok (some t) → Recipe s (some t)
  | flow {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok none → ContentGuards p →
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some t) → Recipe s (some t)
  | indicator {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok none → ContentGuards p →
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok none →
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some t) → Recipe s (some t)
  | content {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok none → ContentGuards p →
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok none →
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none →
      scanNextToken_checkAdjacentValue (adOf p) c = .ok () →
      scanNextToken_dispatchContent (adOf p) c = .ok t → Recipe s (some t)

lemma Recipe.run {s : ScannerState} {out : Option ScannerState} (h : Recipe s out) :
    scanNextToken s = .ok out := by
  cases h with
  | endOfInput hp => simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp]
  | structural hp hg hd => simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd]
  | flow hp hg hd hc hf => simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd,hc.directives,hc.bare,hf]
  | indicator hp hg hd hc hf hi =>
    simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd,hc.directives,hc.bare,hf,hi]
  | content hp hg hd hc hf hi ha ht =>
    simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd,hc.directives,hc.bare,hf,hi,ha,ht]

/-- The four final checks are separated from the scanner token emission. -/
structure EndRecipe (s : ScannerState) : Prop where
  closedFlow : s.flowLevel = 0
  closedDirectives : s.directivesPresent = false
  noDangling : scanLoop_checkDanglingNode s = .ok ()
  noUnderIndent : scanLoop_checkFlowValueIndent s = .ok ()


/-- One grammar invariant is enough if every reached member state gives a
native plan: either a complete grammar end, or one actual planned step whose
successor preserves the same invariant. No successful whole-step hypothesis. -/
structure GrammarSimulation (I : String → ScannerState → Prop) : Prop where
  seed : ∀ i, Member i → I i (scanSeed i)
  next : ∀ i s, Member i → ScanPrefix i s → I i s →
    (Recipe s none ∧ EndRecipe s) ∨ ∃ t, Recipe s (some t) ∧ I i t





end L4YAML.Tests.Guards.GrammarAcceptancePlan
