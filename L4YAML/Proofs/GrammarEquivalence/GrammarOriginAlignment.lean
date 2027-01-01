module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedSpanCut

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarOriginLedger
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
namespace L4YAML.Tests.Guards.GrammarOriginAlignment

/-- Every live source origin has its exact native reservation, at the
current depth or in the appropriate suspended stack slot. -/
structure Aligned (s : ScannerState) (ks : Array (Option SurfPos)) (o : Option SurfPos)
    (live : List Origin) : Prop where
  ledger : Ledger s ks o
  active : ∀ n ∈ live, n.depth = s.flowLevel → o = some n.start
  parked : ∀ n ∈ live, n.depth < s.flowLevel → ks[n.depth]? = some (some n.start)


/-- New obligations cannot need an older frame; all such origins still
refer to their existing exact suspended reservation. -/
lemma Aligned.parked_next {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new) :
    ∀ n ∈ new, n.depth < s.flowLevel → ks[n.depth]? = some (some n.start) := by
  intro n hn hdepth
  rcases hd.1 n hn with he | ⟨he,_,_,_⟩
  · exact h.parked n he hdepth
  · omega

/-- Actual preparation installs the uniquely relevant active origin.
If a fresh span starts, every old active origin would contradict the
native fresh-entry flag; otherwise all active origins retain their key. -/
lemma choose_active {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new)
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hentry : role = .fresh → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none) :
    ∃ active, PreparedOrigin p active ∧
      ∀ n ∈ new, n.depth = s.flowLevel → active = some n.start := by
  classical
  by_cases hnew : ∃ n ∈ new, n.depth = s.flowLevel ∧ n ∉ old
  · obtain ⟨n,hn,hnDepth,hnOld⟩ := hnew
    obtain ⟨_,_,hrole,_⟩ := (hd.1 n hn).resolve_left hnOld
    obtain ⟨hallow,hexp⟩ := hentry hrole
    refine ⟨some q,fresh_prepared_origin hf hallow hexp hp hc,?_⟩
    intro m hm hmDepth
    rcases hd.1 m hm with hmOld | ⟨_,hstart,_,_⟩
    · have hheld := h.ledger.held m.start (h.active m hmOld hmDepth)
      have hfalse := hheld.2.2.1
      rw [hallow] at hfalse
      contradiction
    · rw [hstart]
  · refine ⟨o,?_,?_⟩
    · intro sp he
      exact held_prepared_keyAt hf (h.ledger.held sp he) hp sp rfl
    · intro n hn hnDepth
      exact h.active n (Classical.byContradiction (fun he => hnew ⟨n,hn,hnDepth,he⟩)) hnDepth

/-- The aligned ledger, not a line equality guessed from the colon, supplies
its actual key source span at the original owner depth. -/
lemma prepared_colon_line {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old : List Origin} {n : Origin}
    (h : Aligned s ks o old) (hn : n ∈ old) (hd : n.depth = s.flowLevel)
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p n.colon) (hspan : n.colon.chars <:+ n.start.chars)
    (hl : L4YAML.Proofs.Serialization.TraceOf.KeyOneLine n.start n.colon) :
    p.simpleKey.pos.line = p.line := by
  have hh := h.ledger.held n.start (h.active n hn hd)
  exact keyLine_of_oneLine (held_prepared_keyAt hf hh hp n.start rfl).2.2 hc hspan.length_le hl

/-- Every actual flow content arm preserves the source-derived active and
suspended reservations, even when the active key starts in this step. -/
lemma aligned_content {s p t : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new)
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hentry : role = .fresh → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none)
    (hs : scanNextToken_dispatchContent p c = .ok t) : ∃ active, Aligned t ks active new := by
  obtain ⟨active,ho,hactive⟩ := choose_active h hd hf hp hc hentry
  obtain ⟨hsize,hpark⟩ := h.ledger.prep hp
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have ht := dispatchContent_preserves_flowLevel _ _ _ hs
  have hpf : p.inFlow = true := by simpa [ScannerState.inFlow,hl] using hf
  refine ⟨active,⟨⟨by rw [ht]; exact hsize, hpark.transport
    (dispatchContent_preserves_simpleKeyStack _ _ _ hs) (dispatchContent_preserves_explicitKeyStack _ _ _ hs)
    (dispatchContent_input hc hs), content_origin ho hpf hc hs⟩,?_,?_⟩⟩
  · intro n hn hdepth
    rw [ht,hl] at hdepth
    exact hactive n hn hdepth
  · intro n hn hdepth
    rw [ht,hl] at hdepth
    exact h.parked_next hd n hn hdepth

/-- New and retained source notes are all at or above the old owner, so
pushing the chosen active reservation gives precisely the new parked map. -/
lemma push_alignment {s t : ScannerState} {ks : Array (Option SurfPos)} {o active : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ old, n.depth ≤ s.flowLevel)
    (ha : ∀ n ∈ new, n.depth = s.flowLevel → active = some n.start)
    (hl : t.flowLevel = s.flowLevel+1) (hledger : Ledger t (ks.push active) none) :
    Aligned t (ks.push active) none new := by
  have hb : ∀ n ∈ new, n.depth ≤ s.flowLevel := by
    intro n hn
    rcases hd.1 n hn with he | ⟨he,_,_,_⟩
    · exact hbound n he
    · omega
  refine ⟨hledger,?_,?_⟩
  · intro n hn he
    have := hb n hn
    omega
  · intro n hn hlt
    by_cases he : n.depth = s.flowLevel
    · rw [he,←h.ledger.size,Array.getElem?_push,ite_eq_left rfl,ha n hn he]
    · have hlt' : n.depth < s.flowLevel := by have := hb n hn; omega
      rw [Array.getElem?_push_lt (by rw [h.ledger.size]; exact hlt')]
      have hh := h.parked_next hd n hn hlt'
      simpa [Array.getElem?_eq_getElem (by rw [h.ledger.size]; exact hlt')] using hh

lemma aligned_open_seq {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ old, n.depth ≤ s.flowLevel)
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hentry : role = .fresh → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none) :
    ∃ active, Aligned (scanFlowSequenceStart p) (ks.push active) none new := by
  obtain ⟨active,ho,ha⟩ := choose_active h hd hf hp hc hentry
  obtain ⟨hsize,hpark⟩ := h.ledger.prep hp
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  refine ⟨active,push_alignment h hd hbound ha ?_ (open_seq hsize hpark ho)⟩
  rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,hl]

lemma aligned_open_map {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ old, n.depth ≤ s.flowLevel)
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hentry : role = .fresh → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none) :
    ∃ active, Aligned (scanFlowMappingStart p) (ks.push active) none new := by
  obtain ⟨active,ho,ha⟩ := choose_active h hd hf hp hc hentry
  obtain ⟨hsize,hpark⟩ := h.ledger.prep hp
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  refine ⟨active,push_alignment h hd hbound ha ?_ (open_map hsize hpark ho)⟩
  rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,hl]

/-- A pop restores exactly the key of the parent depth, and cannot
misattribute a live key at a shallower depth to the just-popped frame. -/
lemma pop_alignment {s t : ScannerState} {ks : Array (Option SurfPos)} {o active : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s (ks.push active) o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ new, n.depth ≤ t.flowLevel)
    (hs : 0 < s.flowLevel) (hl : t.flowLevel = s.flowLevel-1) (hledger : Ledger t ks active) :
    Aligned t ks active new := by
  have hm : ∀ n ∈ new, n ∈ old := by
    intro n hn
    rcases hd.1 n hn with he | ⟨he,_,_,_⟩
    · exact he
    · have := hbound n hn; omega
  refine ⟨hledger,?_,?_⟩
  · intro n hn he
    have hlt : n.depth < s.flowLevel := by omega
    have hkey := h.parked n (hm n hn) hlt
    have hidx : n.depth = ks.size := he.trans hledger.size.symm
    rw [hidx,Array.getElem?_push,ite_eq_left rfl] at hkey
    exact Option.some.inj hkey
  · intro n hn hlt
    have hlt' : n.depth < s.flowLevel := by omega
    have hkey := h.parked n (hm n hn) hlt'
    have hidx : n.depth < ks.size := by rw [hledger.size]; exact hlt
    rw [Array.getElem?_push_lt hidx] at hkey
    simpa [Array.getElem?_eq_getElem hidx] using hkey

lemma aligned_close_seq {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o active : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s (ks.push active) o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ new, n.depth ≤ s.flowLevel-1)
    (hs : 0 < s.flowLevel) (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    Aligned (scanFlowSequenceEnd p) ks active new := by
  obtain ⟨hsize,hpark⟩ := h.ledger.prep hp
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have hl' := L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos p (by omega)
  exact pop_alignment h hd (by rw [hl',hl]; exact hbound) hs (hl'.trans (by rw [hl])) (close_seq hsize hpark)

lemma aligned_close_map {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)} {o active : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s (ks.push active) o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ new, n.depth ≤ s.flowLevel-1)
    (hs : 0 < s.flowLevel) (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    Aligned (scanFlowMappingEnd p) ks active new := by
  obtain ⟨hsize,hpark⟩ := h.ledger.prep hp
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have hl' := L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos p (by omega)
  exact pop_alignment h hd (by rw [hl',hl]; exact hbound) hs (hl'.trans (by rw [hl])) (close_map hsize hpark)

/-- Active reset is safe precisely when the original residual grammar has
no live origin at that depth. Suspended keys retain their actual receipts. -/
lemma aligned_reset {s t : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {old new : List Origin} {q : SurfPos} {role : Role}
    (h : Aligned s ks o old) (hd : Delta s.flowLevel q role old new)
    (hbound : ∀ n ∈ new, n.depth < s.flowLevel)
    (hl : t.flowLevel = s.flowLevel) (hk : t.simpleKeyStack = s.simpleKeyStack)
    (he : t.explicitKeyStack = s.explicitKeyStack) (hi : t.input = s.input) : Aligned t ks none new := by
  refine ⟨reset h.ledger hl hk he hi,?_,?_⟩
  · intro n hn he
    have := hbound n hn
    omega
  · intro n hn _
    exact h.parked_next hd n hn (hbound n hn)

end L4YAML.Tests.Guards.GrammarOriginAlignment
