module
public import L4YAML.Proofs.GrammarEquivalence.CompletedGapRefutation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedGapRefutation
open L4YAML.Tests.Guards.DanglingFlowRelay
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.DanglingContentRelay
namespace L4YAML.Tests.Guards.FlowGapRefutation

/-- A held flow run in a successful scan reaches a completed dangling
park with its reservation and absent explicit mark still intact. -/
lemma flow_completed_park {input : String} {sc0 s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (h1 : 1 ≤ s.flowLevel)
    (hh : AnchorHeld sc0 s (s.flowLevel-1))
    (hkey : s.simpleKeyStack[0]? = some sc0.simpleKey)
    (hmark : NoMarkAt s sc0.simpleKey.pos.line)
    (fuel : Nat) (hs : scanLoop s fuel = .ok raw) :
    ∃ q, Tail s q ∧ ScanPrefix input q ∧ CompletedPark q ∧
      danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey ∧
      NoMarkAt q sc0.simpleKey.pos.line ∧
      ∃ remaining, remaining < fuel ∧ scanLoop q remaining = .ok raw := by
  induction fuel generalizing s with
  | zero => simp [scanLoop] at hs
  | succ n ih =>
    cases ht : scanNextToken s with
    | error e => simp [scanLoop,ht] at hs
    | ok o =>
      cases o with
      | none => simp [scanLoop,ht,show 0 < s.flowLevel by omega] at hs
      | some t =>
        have htail : scanLoop t n = .ok raw := by simpa [scanLoop,ht] using hs
        have had : s.allowDirectives = false :=
          no_directive_in_flow_of_prefix path (by unfold ScannerState.inFlow; simp; omega)
        have hh' := anchor_step_restore path ht h1 had hh hkey
        obtain ⟨p,c,hpre,_⟩ := step_arms ht
        have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
        have hmark' := hmark.transport (step_no_block_key_marks path ht hpre (by
          intro hf
          unfold ScannerState.inFlow at hf
          rw [hfl] at hf
          simp at hf; omega))
        by_cases hz : t.flowLevel = 0
        · obtain ⟨hd,hk⟩ := hh'.2 hz
          exact ⟨t,.step .refl ht,.step path ht,close_completed_park path ht h1 hz,hd,hk,hmark',n,by omega,htail⟩
        · have h1' : 1 ≤ t.flowLevel := by omega
          obtain ⟨hhold,hkey'⟩ := hh'.1 h1'
          obtain ⟨q,htq,hqpath,hqpark,hqd,hqk,hqm,m,hm,hqscan⟩ :=
            ih (.step path ht) h1' hhold hkey' hmark' htail
          have chain {x y z : ScannerState} (hxy : Tail x y) (hyz : Tail y z) : Tail x z := by
            induction hyz with
            | refl => exact hxy
            | step _ he ih' => exact .step ih' he
          exact ⟨q,chain (.step .refl ht) htq,hqpath,hqpark,hqd,hqk,hqm,m,by omega,hqscan⟩

/-- A real flow open behind the dangling property preserves the
outer simple key as the first stack element. -/
lemma flow_open_key {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (hc : c = '[' ∨ c = '{')
    (h : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q)) :
    1 ≤ q.flowLevel ∧ q.simpleKeyStack[0]? = some p.simpleKey := by
  have hp0 : p.flowLevel = 0 := L4YAML.Proofs.PendingKeySound.inFlow_false_iff p |>.mp hf
  have hri := repInv_of_prefix path
  have hpf := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre hri.2
  have hs := L4YAML.Proofs.BlockBalance.stack_empty hpf hf
  have hstack : p.simpleKeyStack = #[] := Array.eq_empty_of_size_eq_zero hs
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadstack : (adOf p).simpleKeyStack = p.simpleKeyStack := by unfold adOf; split <;> rfl
  have hadlev : (adOf p).flowLevel = 0 := by unfold adOf; split <;> exact hp0
  rcases hc with rfl | rfl
  · unfold scanNextToken_dispatchFlowIndicators at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · cases h
    · simp at h
      subst q
      rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,hadlev]
      rw [scanFlowSequenceStart_stack_pushed,hadstack,hadsk,hstack]
      simp
  · unfold scanNextToken_dispatchFlowIndicators at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · cases h
    · simp at h
      subst q
      rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,hadlev]
      rw [scanFlowMappingStart_stack_pushed,hadstack,hadsk,hstack]
      simp

/-- A flow open cannot escape the contradiction of a dangling property's
unresolved reservation. A successful base close restores it and the
completed-park theorem forces its real key slot. -/
lemma flow_gap_refuted {input : String} {s p q : ScannerState} {c : Char} {raw : Array PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q))
    (hc : c = '[' ∨ c = '{')
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (hprop : PropLast s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true)
    (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    (hgap : raw[s.simpleKey.tokenIndex+1]!.val = .placeholder)
    (hs : scan input = .ok raw) : False := by
  obtain ⟨hline,hc0,htok,hind,hsk,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  have h0 : s.flowLevel = 0 := (L4YAML.Proofs.PendingKeySound.inFlow_false_iff s).mp hf
  obtain ⟨h1,hkeyq⟩ := flow_open_key path hstep hpre hpf hc h
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hpropOpen := propOpen_of_stayProp hstep h0 hpre hcorr (by omega) ⟨hprop,hd,hnic,hska⟩
  have hheld := anchorHeld_of_open hstep h0 h1 hpre hpropOpen
  have hm := hmark.transport (step_no_block_key_marks path hstep hpre (by
    intro _ he; rcases hc with hc | hc <;> rw [hc] at he <;> cases he))
  rw [←hsk] at hm
  have hqpath : ScanPrefix input q := .step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hs
  obtain ⟨r,htail,hrpath,hrpark,hrdang,hrkey,hrmark,_,_,_⟩ :=
    flow_completed_park hqpath h1 hheld hkeyq hm fuel hscan
  rw [hsk] at hrkey hrmark
  rw [←hrkey] at hkey hoff hbound hgap hrmark
  have hsize := (tail_depth hqpath htail).2.1
  have hsiz := (step_depth path hstep).1
  have hpast := scanNextToken_progress s q hstep
  have hle := tail_offset_le htail
  exact completed_gap_refuted hrpath hs hrpark hrdang hkey (by omega) hrmark (by omega) hgap

end L4YAML.Tests.Guards.FlowGapRefutation
