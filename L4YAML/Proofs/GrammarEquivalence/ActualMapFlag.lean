module
public import L4YAML.Proofs.GrammarEquivalence.ActualMappingKey

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.AllBlockTop
open L4YAML.Tests.Guards.ValueOwnerReceipt
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.LiveRootReservation
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.ActualIndentlessReceipt
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.BlockOwnerSpan
namespace L4YAML.Tests.Guards.ActualMapFlag

lemma saved_ready_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    SavedKey.Inv s ∧ FlowSync s := by
  induction path with
  | seed => exact SavedKey.initial input _ rfl
  | step _ h ih => exact ⟨ih.1.step ih.2 h, FlowSync_scanNextToken _ _ ih.2 h⟩

/-- The actual colon producer closes the indentationless sequence flag
at its owning mapping column. Reuses the upstream SavedKey walk law. -/
lemma value_closes_owner_walk {input : String} {s p q : ScannerState}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,':')))
    (hstep : scanNextToken s = .ok (some q)) (hf : p.inFlow = false)
    (hv : scanValue (adOf p) = .ok q) :
    ∃ col : Nat, q.indents.back? = some ⟨(col : Int),false⟩ ∧
      sameIndentSequenceOpen q.tokens (col : Int) = false := by
  have hr := (saved_ready_prefix path).1.preprocess hpre
  have hra : SavedKey.Ready (adOf p) := by unfold adOf; split <;> exact hr
  have hpa := (fn_inv_of_prefix path).2.2
  have hpp := preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hpa
  have hph : SimpleKeyPlaceholderInv (adOf p) := by unfold adOf; split <;> exact hpp.1
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hw := scanValue_walk hv hadf hra hph
  by_cases hk : (scanValueClearKey (adOf p)).simpleKey.possible = true
  · refine ⟨p.simpleKey.pos.col,resolved_owner_at_preprocess path hpre hf hv hk,?_⟩
    have hclear := scanValueClearKey_keeps (adOf p) hk
    rw [hw,hclear]
    have hadk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    rw [hclear,hadk] at hk
    simp [hadk,hk]
  · have hpf : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
    have hp := base_prepared (live_base_of_prefix path) hpre (actual_colon_pending_free hpre hstep hf) hpf
    have hadp : (adOf p).simpleKey.possible = true := by unfold adOf; split <;> exact hp
    cases he : (adOf p).explicitKeyLine with
    | none =>
      have hclear := scanValueClearKey_id_of_ek_none he
      exact (hk (by rw [hclear]; exact hadp)).elim
    | some l =>
      have hmark : (scanValueClearKey (adOf p)).explicitKeyLine = some l :=
        (L4YAML.Proofs.ExplicitKeyCoupling.scanValueClearKey_preserves_explicitKeyLine _).trans he
      exact ⟨(adOf p).col,(explicit_value_owner hv hadf (by simpa using hk) hmark).1,by rw [hw]; simp⟩

/-- The retained filtered prefix is the exact prefix that produced the
value, so its mapping walk has the same closed flag. -/
lemma filtered_value_flag_closed {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val = .value) (hf : flowNesting ts i = 0) :
    ∃ col : Nat, (R ts i).getLast? = some ((col : Int),false) ∧
      ((ts.toList.take (i+1)).foldl (seqOpenStep (col : Int)) false) = false := by
  obtain ⟨raw,j,v,s,p,q,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,rfl,hscan,hf',hjlast,hqv,htail,hprefix,hcut⟩ :=
    value_owner_cut hs hi hv hf
  have hqpath : ScanPrefix input q := .step hpath hstep
  obtain ⟨col,howner,hwalk⟩ := value_closes_owner_walk hpath hpre hstep hf' hscan
  have hfr := value_receipt_frozen hpath hpre hf' hscan
  obtain ⟨_,_,hkeep⟩ := frozen_tail hqpath htail hfr
  have hqp : q.tokens.toList <+: end_.tokens.toList := by
    apply List.prefix_iff_getElem?.mpr
    intro k hk
    have hk' : k < q.tokens.size := by simpa using hk
    rw [Array.getElem?_toList,hkeep k hk',Array.getElem?_eq_getElem hk']; rfl
  obtain ⟨rest,hr⟩ := hqp.trans hprefix
  have he : raw.toList.take (j+1) = q.tokens.toList := by
    rw [←hr,hjlast,←Array.length_toList,List.take_left]
  obtain ⟨rem,hrem⟩ := (List.take_prefix (j+1) raw.toList).filter keep
  have hjr := hj.1
  have hkr : keep raw.toList[j] = true := by
    have hk := hj.2.2.1
    rw [getElem!_pos raw j hjr] at hk
    exact hk
  have hlen : ((raw.toList.take (j+1)).filter keep).length = i+1 := by
    change countBefore raw.toList keep (j+1) = i+1
    rw [count_succ_true raw.toList keep j (by simpa using hjr) hkr,←hj.2.2.2.1]
  have hprefix' : ts.toList.take (i+1) = (q.tokens.filter keep).toList := by
    rw [hts,Array.toList_filter,←hrem,←hlen,List.take_left,he,←Array.toList_filter]
  exact ⟨col,by rw [hcut]; exact map_top_replay hqpath howner,by rw [hprefix',←same_indent_filter]; exact hwalk⟩

lemma filtered_key_flag_closed {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hk : ts[i].val = .key) (hf : flowNesting ts i = 0) :
    ∃ col : Nat, (R ts i).getLast? = some ((col : Int),false) ∧
      ((ts.toList.take (i+1)).foldl (seqOpenStep (col : Int)) false) = false := by
  refine ⟨ts[i].pos.col,key_owner_at_cut hs hi hk hf,?_⟩
  rw [List.take_succ_eq_append_getElem (by simpa using hi),List.foldl_append]
  simp [seqOpenStep,hk]

end L4YAML.Tests.Guards.ActualMapFlag
