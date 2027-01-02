module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSpanQuestionAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarKeyLineWitness

open L4YAML.Tests.Guards.GrammarSpanColonAccept
namespace L4YAML.Tests.Guards.GrammarOriginLedger

/-- Native reservations at every flow depth, indexed by the actual scanner
stack (slot zero is the suspended block reservation). -/
structure Ledger (s : ScannerState) (parked : Array (Option SurfPos)) (active : Option SurfPos) : Prop where
  size : parked.size = s.flowLevel
  sound : KpSound s parked
  held : HeldOrigin s active

lemma Ledger.seed {s : ScannerState} (h : s.flowLevel = 0) : Ledger s #[] none :=
  ⟨by simp [h], KpSound.empty s, HeldOrigin.none s⟩




/-- Preparation does not change any suspended key origin. -/
lemma Ledger.prep {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)}
    {o : Option SurfPos} (h : Ledger s ks o)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    ks.size = p.flowLevel ∧ KpSound p ks := by
  refine ⟨?_, h.sound.transport (preprocess_preserves_simpleKeyStack _ _ _ hp)
    (preprocess_preserves_explicitKeyStack _ _ _ hp) (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)⟩
  rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  exact h.size

lemma open_seq {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : ks.size = s.flowLevel) (hpark : KpSound s ks) (ho : PreparedOrigin s o) :
    Ledger (scanFlowSequenceStart s) (ks.push o) none := by
  refine ⟨?_,park_origin_seq hpark ho,HeldOrigin.none _⟩
  rw [Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,hsize]

lemma open_map {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : ks.size = s.flowLevel) (hpark : KpSound s ks) (ho : PreparedOrigin s o) :
    Ledger (scanFlowMappingStart s) (ks.push o) none := by
  refine ⟨?_,park_origin_map hpark ho,HeldOrigin.none _⟩
  rw [Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,hsize]

lemma close_seq {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : (ks.push o).size = s.flowLevel) (hpark : KpSound s (ks.push o)) :
    Ledger (scanFlowSequenceEnd s) ks o := by
  obtain ⟨hks,ho⟩ := restore_origin_seq hpark
  refine ⟨?_,hks,ho⟩
  rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos s (by simp at hsize; omega),←hsize,Array.size_push]
  omega

lemma close_map {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : (ks.push o).size = s.flowLevel) (hpark : KpSound s (ks.push o)) :
    Ledger (scanFlowMappingEnd s) ks o := by
  obtain ⟨hks,ho⟩ := restore_origin_map hpark
  refine ⟨?_,hks,ho⟩
  rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos s (by simp at hsize; omega),←hsize,Array.size_push]
  omega

/-- A native transition with unchanged flow stack may discard its active
reservation, without discarding any parked grammar key origin. -/
lemma reset {s t : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (h : Ledger s ks o) (hl : t.flowLevel = s.flowLevel)
    (hk : t.simpleKeyStack = s.simpleKeyStack) (he : t.explicitKeyStack = s.explicitKeyStack)
    (hi : t.input = s.input) : Ledger t ks none :=
  ⟨hl.symm ▸ h.size, h.sound.transport hk he hi, HeldOrigin.none _⟩

end L4YAML.Tests.Guards.GrammarOriginLedger
