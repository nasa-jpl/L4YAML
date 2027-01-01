module
public import L4YAML.Proofs.GrammarEquivalence.RootEntryDepth

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.TopKeyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RawRootBlockFollower
open L4YAML.Tests.Guards.FilteredRootBlockFollower
open L4YAML.Tests.Guards.RootIndicatorExclusion
namespace L4YAML.Tests.Guards.RootSavedGap

lemma positive_then_zero {s : ScannerState} (hbal : BalInv s) {i n : Nat}
    (hin : i < n) (hn : n ≤ s.tokens.size)
    (hip : 0 < df s.tokens 0 i) (hnz : df s.tokens 0 n = 0) :
    ∃ j, ∃ hj : j < s.tokens.size, i ≤ j ∧ j < n ∧
      df s.tokens 0 (j+1) = 0 ∧ s.tokens[j].val = .blockEnd := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hni : n < s.tokens.size := by omega
    by_cases he : 0 < df s.tokens 0 n
    · have hval : s.tokens[n].val = .blockEnd := by
        have hstep := df_step_token s.tokens n hni
        rw [hnz] at hstep
        cases hv : s.tokens[n].val <;> simp only [hv,L4YAML.Proofs.StreamShape.wt] at hstep <;> first | rfl | omega
      exact ⟨n,hni,by omega,by omega,hnz,hval⟩
    · have hnn := balanced_prefix_nonneg hbal n
      have hz : df s.tokens 0 n = 0 := by omega
      have hin' : i < n := by
        by_cases h : i < n
        · exact h
        have h' : i=n := by omega
        rw [h',hz] at hip; omega
      obtain ⟨j,hj,h1,h2,h3,h4⟩ := ih hin' (by omega) hz
      exact ⟨j,hj,h1,by omega,h3,h4⟩

/-- A saved root key cannot sit behind the root-closing blockEnd of a
previous collection: that end mandates a document marker, which the
live reservation invariant prohibits anywhere at or after its slot. -/
lemma root_live_key_depth_zero {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (hbase : s.indents.size ≤ 1)
    (hd : s.directivesPresent = false) (hpossible : s.simpleKey.possible = true)
    (i : Nat) (hi : s.simpleKey.tokenIndex ≤ i) (hb : i ≤ s.tokens.size) :
    df s.tokens 0 i = 0 := by
  have hbal := balance_of_prefix path
  have hnn := balanced_prefix_nonneg hbal i
  have hfull := actual_cut_depth path
  have hsz : s.indents.size = 1 := by have := hbal.size_pos; omega
  rw [hsz] at hfull
  have hfull' : df s.tokens 0 s.tokens.size = 0 := by omega
  by_cases hz : df s.tokens 0 i = 0
  · exact hz
  have hp : 0 < df s.tokens 0 i := by omega
  have hlt : i < s.tokens.size := by
    by_cases hh : i < s.tokens.size
    · exact hh
    have he : i = s.tokens.size := by omega
    rw [he,hfull'] at hp; omega
  obtain ⟨j,hj,h1,h2,hclose,hval⟩ := positive_then_zero hbal hlt (Nat.le_refl _) hp hfull'
  obtain ⟨k,hk,hjk,hm,_,_⟩ := root_exit_of_prefix path j hj hval hclose
  rcases (hbal.key hpossible) with h | h
  · have hget : (vals s)[k]? = some s.tokens[k].val := by
      unfold vals toks
      simp [Array.getElem?_eq_getElem hk]
    have hn := h.2.1 k _ (by omega) hget
    rcases hm with hh | hh <;> rw [hh] at hn <;> cases hn
  · rw [hd] at h; cases h

lemma prefix_delta_mono {a b : Array PT} (hs : SlotTransport a b)
    (i n : Nat) (hi : i ≤ n) (hn : n ≤ a.size) :
    df b 0 i - df a 0 i ≤ df b 0 n - df a 0 n := by
  induction n with
  | zero =>
    have he : i = 0 := by omega
    rw [he]; omega
  | succ n ih =>
    by_cases he : i=n+1
    · rw [he]; omega
    have ha : n < a.size := by omega
    have hb : n < b.size := by have := hs.1; omega
    have hprior := ih (by omega) (by omega)
    have hwt : L4YAML.Proofs.StreamShape.wt (some a[n].val) ≤ L4YAML.Proofs.StreamShape.wt (some b[n].val) := by
      rcases hs.2 n ha with he | ⟨hph,he | he⟩
      · rw [he]; omega
      · rw [hph,he]; decide
      · rw [hph,he]; decide
    rw [df_step_token _ _ ha,df_step_token _ _ hb]
    omega

lemma root_saved_gap_final {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw)
    (hbase : s.indents.size ≤ 1) (hf : s.flowLevel = 0)
    (hd : s.directivesPresent = false) (hk : s.simpleKey.possible = true)
    (hs : SlotTransport s.tokens raw) (hz : df raw 0 s.tokens.size = 0)
    (hdepth : DepthKept s.tokens raw) :
    raw[s.simpleKey.tokenIndex+1]!.val = .placeholder := by
  let k := s.simpleKey.tokenIndex+1
  have hak := (fn_inv_of_prefix path).2.2
  have hbound : k < s.tokens.size := (hak.1 hk).2.1
  have hkr : k < raw.size := by have := hs.1; omega
  have hph : s.tokens[k].val = .placeholder := (hak.1 hk).2.2.2 hbound
  have hzero := root_live_key_depth_zero path hbase hd hk k (by dsimp [k]; omega) (by omega)
  have hfull := actual_cut_depth path
  have hsz : s.indents.size = 1 := by have := (balance_of_prefix path).size_pos; omega
  rw [hsz] at hfull
  have hmo := prefix_delta_mono hs k s.tokens.size (by omega) (Nat.le_refl _)
  have hnn := prefix_block_depth_monotone hs k (by omega)
  have hzeroRaw : df raw 0 k = 0 := by omega
  have hmo1 := prefix_delta_mono hs (k+1) s.tokens.size (by omega) (Nat.le_refl _)
  have hnn1 := prefix_block_depth_monotone hs (k+1) (by omega)
  have hzero1 : df s.tokens 0 (k+1) = 0 := by rw [df_step_token _ _ hbound,hzero,hph]; rfl
  have hzeroRaw1 : df raw 0 (k+1) = 0 := by omega
  rw [getElem!_pos raw k hkr]
  rcases hs.2 k hbound with he | ⟨_,he | he⟩
  · rwa [he]
  · exfalso
    -- A key cannot be inserted into the zero-depth root cut.
    have htop := (top_of_prefix path).1.active hf hk
    have hidx : s.simpleKey.tokenIndex < s.tokens.size := by dsimp [k] at hbound; omega
    have hfirst : s.tokens[s.simpleKey.tokenIndex].val = .placeholder := (hak.1 hk).2.2.1 hidx
    have hfk : flowNesting s.tokens k = 0 := by
      dsimp [k]
      rw [flowNesting_non_flow_step s.tokens _ hidx (by rw [hfirst]; decide) (by rw [hfirst]; decide) (by rw [hfirst]; decide) (by rw [hfirst]; decide),htop.2]
    have hfr : flowNesting raw k = 0 := (depth_kept hdepth k (by omega)).trans hfk
    have hkeep : keep raw[k] = true := by simp [keep,he]
    obtain ⟨hi,hget⟩ := array_filter_getElem_correspondence raw keep k hkr hkeep
    let i := countBefore raw.toList keep k
    have hi' : i < (raw.filter keep).size := hi
    change (raw.filter keep)[i] = raw[k] at hget
    have hval : (raw.filter keep)[i].val = .key := by rw [hget]; exact he
    have hfiltered : scanFiltered input = .ok (raw.filter keep) := by simp [scanFiltered,hraw]; rfl
    have hb := df_filter_count raw k (by omega)
    rw [hzeroRaw] at hb
    have hbf : df (raw.filter keep) 0 i = 0 := hb.symm
    have hff : flowNesting (raw.filter keep) i = 0 := by
      unfold flowNesting at *
      have he := flowNesting_go_filter_equiv raw k (by omega) 0
      exact he.symm.trans hfr
    exact zero_depth_not_key hfiltered i hi' hbf hff hval
  · have hstep := df_step_token raw k hkr
    rw [hzeroRaw1,hzeroRaw,he] at hstep
    simp [L4YAML.Proofs.StreamShape.wt] at hstep

end L4YAML.Tests.Guards.RootSavedGap
