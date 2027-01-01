module
public import L4YAML.Proofs.GrammarEquivalence.FrozenBlockPrefix
public import L4YAML.Proofs.GrammarEquivalence.KeyProducerOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.KeyProducerOrigin
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.FlowPropertyTransport
namespace L4YAML.Tests.Guards.FrozenKeyPrefix

/-- An explicit block key, like a completed block value, freezes all
earlier raw token slots. No suspended flow reservation survives at depth zero. -/
lemma block_key_frozen {p q : ScannerState}
    (h : scanKey p = .ok q) (hstack : p.simpleKeyStack = #[]) :
    Frozen q q.tokens.size := by
  have hk := scanKey_clears_simpleKey _ _ h
  have hs := scanKey_preserves_simpleKeyStack _ _ h
  refine ⟨Nat.le_refl _,?_⟩
  intro k hm
  obtain ⟨he,hposs⟩ := mem_live.mp hm
  rcases he with rfl | he
  · rw [hk] at hposs; cases hposs
  · rw [hs,hstack] at he
    simp at he

lemma key_receipt_frozen {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanKey (adOf p) = .ok q) :
    Frozen q q.tokens.size := by
  have hF := (L4YAML.Proofs.IndentReplay.repInv_of_prefix path).2
  have hF' := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre hF
  have hs := L4YAML.Proofs.BlockBalance.stack_empty hF' hf
  exact block_key_frozen h (by unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero hs)


/-- Filtering reservations cannot change the replayed indentation stack. -/
lemma replay_filter_from (L : List PT) (st : List (Int × Bool)) :
    (L.filter keep).foldl act st = L.foldl act st := by
  induction L generalizing st with
  | nil => rfl
  | cons t L ih =>
    by_cases hk : keep t = true
    · simp [hk,ih]
    · have hv : t.val = .placeholder := by
        simpa [keep] using hk
      have ha : act st t = st := by simp [act,hv]
      simp [hk,ha,ih]

lemma replay_filter (L : List PT) :
    replayL (L.filter keep) = replayL L :=
  replay_filter_from L []



/-- The owning mapping column of every depth-zero raw key is its own
source column, even after arbitrary successful subsequent scanner steps. -/
lemma raw_key_owner {input : String} {end_ : ScannerState}
    (path : ScanPrefix input end_) {j : Nat} {v : PT}
    (hv : end_.tokens[j]? = some v) (ht : v.val = .key)
    (hz : flowNesting end_.tokens j = 0) :
    (replayL (end_.tokens.toList.take (j+1))).getLast? =
      some ((v.pos.col : Int),false) := by
  obtain ⟨s,p,q,c,hs,hstep,hpre,hqv,htail,hf,hcase⟩ := block_key_origin path hv ht hz
  have hqpath : ScanPrefix input q := .step hs hstep
  have hqbound : j < q.tokens.size := by
    by_cases hb : j < q.tokens.size
    · exact hb
    · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ j)] at hqv
      cases hqv
  have hfr : Frozen q q.tokens.size := by
    rcases hcase with ⟨_,hk,_,_⟩ | ⟨_,hval,_,_,_⟩
    · exact key_receipt_frozen hs hpre hf hk
    · exact value_receipt_frozen hs hpre hf hval
  obtain ⟨_,_,hkeep⟩ := frozen_tail hqpath htail hfr
  have hprefix : q.tokens.toList <+: end_.tokens.toList := by
    apply List.prefix_iff_getElem?.mpr
    intro k hk
    have hk' : k < q.tokens.size := by simpa using hk
    rw [Array.getElem?_toList,hkeep k hk',Array.getElem?_eq_getElem hk']
    rfl
  obtain ⟨rest,he⟩ := hprefix
  rw [←he,List.take_append_of_le_length (by simp; omega)]
  rcases hcase with ⟨_,hk,hj,hpos⟩ | ⟨_,hval,hposs,hj,hpos⟩
  · rw [hj,←Array.length_toList,List.take_length,←replay_eq,hpos]
    exact explicit_key_owner_replay hs hstep hpre hf hk
  · rw [hj,show p.simpleKey.tokenIndex+1+1 = p.simpleKey.tokenIndex+2 by omega,hpos]
    exact resolved_key_value_replay hs hstep hpre hf hval hposs

/-- At the exact filtered key cut, the replayed mapping owner is the
source key column. The EOF suffix cannot create a key. -/
lemma filtered_key_owner {input : String} {ts : Array PT}
    (h : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hk : ts[i].val = .key) (hz : flowNesting ts i = 0) :
    (replayL (ts.toList.take (i+1))).getLast? = some ((ts[i].pos.col : Int),false) := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hraw
    cases h
    obtain ⟨j,hj⟩ := filter_site raw i hi
    have hjr := hj.1
    have hval : raw[j].val = .key := by
      have he := hj.2.1
      rw [getElem!_pos (raw.filter keep) i hi,getElem!_pos raw j hjr] at he
      rw [←he]; exact hk
    have hzero : flowNesting raw j = 0 := hj.2.2.2.2.symm.trans hz
    change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok raw at hraw
    obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) hraw
    have hp : s.tokens.toList <+: raw.toList := ⟨E,he.symm⟩
    have hjS : j < s.tokens.size := by
      by_cases hb : j < s.tokens.size
      · exact hb
      · exfalso
        have hget : raw.toList[j]? = some raw[j] := by simp [Array.getElem?_toList,Array.getElem?_eq_getElem hj.1]
        rw [he,List.getElem?_append_right (by simpa using Nat.le_of_not_lt hb)] at hget
        rcases hE _ (List.mem_of_getElem? hget) with hB | hB <;> rw [hval] at hB <;> cases hB
    have hget : s.tokens[j]? = some raw[j] := by
      have h' : raw.toList[j]? = some raw[j] := by simp [Array.getElem?_toList,Array.getElem?_eq_getElem hj.1]
      rw [he,List.getElem?_append_left (by simpa using hjS),Array.getElem?_toList] at h'
      exact h'
    have hzs : flowNesting s.tokens j = 0 := by
      rw [←depth_kept (prefix_depth hp) j (by omega)]; exact hzero
    have ho := raw_key_owner path hget hval hzs
    have hrawcut : raw.toList.take (j+1) = s.tokens.toList.take (j+1) := by
      rw [he,List.take_append_of_le_length (by simp; omega)]
    have hp' : raw.toList.take (j+1) <+: raw.toList := List.take_prefix _ _
    obtain ⟨rest,hr⟩ := hp'.filter keep
    have hkeep : keep raw.toList[j] = true := by simp [keep,hval]
    have hc := count_succ_true raw.toList keep j (by simpa using hj.1) hkeep
    have hlen : ((raw.toList.take (j+1)).filter keep).length = i+1 := by
      change countBefore raw.toList keep (j+1) = i+1
      rw [hc,←hj.2.2.2.1]
    change (replayL ((raw.filter keep).toList.take (i+1))).getLast? = some (((raw.filter keep)[i].pos.col : Int),false)
    rw [Array.toList_filter,←hr,←hlen,List.take_left,replay_filter,hrawcut,ho]
    have he' := hj.2.1
    rw [getElem!_pos (raw.filter keep) i hi,getElem!_pos raw j hjr] at he'
    rw [he']
  · cases h

end L4YAML.Tests.Guards.FrozenKeyPrefix
