module
public import L4YAML.Proofs.GrammarEquivalence.RootHeadDepth
public import L4YAML.Proofs.GrammarEquivalence.AliasDispatchColon

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.RootAtomNext
open L4YAML.Tests.Guards.RootAtomTransition
open L4YAML.Tests.Guards.AliasColonContinuation
namespace L4YAML.Tests.Guards.RootAliasDepth

/-- A scanner suffix can only raise the block count at an already
emitted cut, because the only retroactive edits fill reservations. -/
lemma successful_suffix_depth {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) {fuel : Nat} (h : scanLoop s fuel = .ok raw)
    (i : Nat) (hi : i ≤ s.tokens.size) : df s.tokens 0 i ≤ df raw 0 i := by
  induction fuel generalizing s with
  | zero => simp [scanLoop] at h
  | succ n ih =>
    cases he : scanNextToken s with
    | error e => simp [scanLoop,he] at h
    | ok o =>
      cases o with
      | none =>
        -- The EOF arm appends only real closing markers.
        simp only [scanLoop,he] at h
        repeat' split at h
        all_goals try (simp at h; done)
        all_goals try simp only [Except.ok.injEq] at h
        all_goals subst raw
        obtain ⟨E,htk,_⟩ := unwind_toks s (-1)
        apply prefix_block_depth_monotone (prefix_slots ?_) i hi
        refine ⟨E ++ [⟨(unwindIndents s (-1)).currentPos,.streamEnd,(unwindIndents s (-1)).currentPos⟩],?_⟩
        simp [ScannerState.emit,htk]
      | some q =>
        have hq : scanLoop q n = .ok raw := by simpa [scanLoop,he] using h
        have hs := step_slots path he
        have hqi : i ≤ q.tokens.size := by have := hs.1; omega
        exact Int.le_trans (prefix_block_depth_monotone hs i hi) (ih (.step path he) hq hqi)

/-- A completed root atom with an outstanding colon is not a final root
atom in the successfully scanned array: its own cut must gain a level. -/
lemma colon_raises_final_cut {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw)
    (hb : s.indents.size ≤ 1) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hindent : s.needIndentCheck = false)
    (hc : (skipTrailingSpaces s (s.inputEnd - s.offset + 1)).peek? = some ':') :
    0 < df raw 0 s.tokens.size := by
  obtain ⟨fuel,hs⟩ := actual_scan_suffix path hraw
  cases fuel with
  | zero => simp [scanLoop] at hs
  | succ n =>
    cases he : scanNextToken s with
    | error e => simp [scanLoop,he] at hs
    | ok o =>
      cases o with
      | none => exact (colon_no_eof hindent hc he).elim
      | some q =>
        have hq : scanLoop q n = .ok raw := by simpa [scanLoop,he] using hs
        have hpre := colon_preprocess hindent hc
        rcases root_atom_step_marker_or_depth path hpre he hb hf hn with hmark | hdepth
        · rcases root_atom_next path hpre he hb hf hn with hstr | ⟨_,hv⟩
          · exact (colon_not_structural
              (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre) hstr).elim
          · -- The same actual colon dispatch gives the strict depth increase.
            -- The marker alternative is impossible by its final real token.
            obtain ⟨E,t,ht,_,hm,_⟩ := hmark
            have hval := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hv
            have hlast : q.tokens.toList.getLast? = some t := by rw [ht]; simp
            rw [hval] at hlast
            simp [ScannerState.emit] at hlast
            subst t
            rcases hm with h | h <;> cases h
        · have hm := successful_suffix_depth (.step path he) hq s.tokens.size (step_slots path he).1
          omega

end L4YAML.Tests.Guards.RootAliasDepth
