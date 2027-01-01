module
public import L4YAML.Proofs.GrammarEquivalence.RootSavedGap

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.PropertyReservation
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RootSavedGap
open L4YAML.Tests.Guards.LiveRootReservation
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.FilteredRootBlockFollower
open L4YAML.Tests.Guards.RootAtomicParser
open L4YAML.Proofs.ParserWellBehaved
namespace L4YAML.Tests.Guards.RootPropertyRun

lemma sentinel_no_mark {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (hbase : s.indents.size ≤ 1) (l : Nat) : NoMarkAt s l := by
  intro i e hm
  have hB := scanBundle_of_prefix path
  have h : i < s.indents.size := by
    by_cases hh : i < s.indents.size
    · exact hh
    have hn := hm.2.1
    rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
  have hi0 : i = 0 := by omega
  subst i
  obtain ⟨c,hc,hge⟩ := hB.sound.slots.2 0 l hm.2.2
  have hh : s.indentColumns[0]? = some (-1) := by
    unfold ScannerState.indentColumns
    rw [Array.getElem?_map,show s.indents[0]? = some {column := -1,isSequence:=false} from hB.base]
    rfl
  rw [hh] at hc
  have he := Option.some.inj hc
  omega

lemma exact_gap_placeholder {a b : Array PT} (h : ExactSlots a b)
    {i j : Nat} (hgap : Gap b i j) (hj : j ≤ a.size) :
    ∀ l, i < l → l < j → a[l]!.val = .placeholder := by
  intro l ha hb
  have hl : l < a.size := by omega
  have hsz := h.1
  have hph := hgap.2 l ha hb
  rw [getElem!_pos b l (by omega)] at hph
  rw [getElem!_pos a l hl]
  rcases h.2 l hl with he | ⟨hph',_⟩
  · rw [←he]; exact hph
  · exact hph'

/-- Three consecutive properties at the document root are impossible,
even if their lines differ and the immediate guard defers the decision.
A live reservation cannot resolve as a key in the root cut. -/
lemma raw_root_no_triple {input : String} {raw : Array PT}
    (hraw : scan input = .ok raw) {j l k : Nat}
    (hj : j < raw.size) (hl : l < raw.size) (hk : k < raw.size)
    (hjl : Gap raw j l) (hlk : Gap raw l k)
    (hpj : raw[j].val.isNodeProperty = true)
    (hpl : raw[l].val.isNodeProperty = true)
    (hpk : raw[k].val.isNodeProperty = true)
    (hf : flowNesting raw k = 0) (hb : df raw 0 (k+1) = 0) : False := by
  obtain ⟨s,p,q,c,end_,path,step,hpre,hc,hdis,hsize,hget,hpos,hps,hpf,htail,hpref⟩ :=
    block_property_origin hraw hk hpk hf
  have hqpath : ScanPrefix input q := .step path step
  have hslots := slots_trans (tail_slots hqpath htail).2 (prefix_slots hpref)
  have hdepth := depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref)
  have hqroot : df raw 0 q.tokens.size = 0 := by rwa [←hsize]
  have hbase : q.indents.size ≤ 1 := by
    have hm := prefix_block_depth_monotone hslots q.tokens.size (Nat.le_refl _)
    rw [hqroot,actual_cut_depth hqpath] at hm
    omega
  have hpark := property_park_actual path step hpre hpf hc hdis
  have hpslots := exact_slots_at_property path step hpre htail hpref
  have hjp : j < p.tokens.size := by have := hjl.1; have := hlk.1; omega
  have hlp : l < p.tokens.size := by have := hlk.1; omega
  have hej := property_exact_back hpslots hjp hj hpj
  have hel := property_exact_back hpslots hlp hl hpl
  have hpropJ : p.tokens[j]!.val.isNodeProperty = true := by rw [getElem!_pos p.tokens _ hjp,hej]; exact hpj
  have hpropL : p.tokens[l]!.val.isNodeProperty = true := by rw [getElem!_pos p.tokens _ hlp,hel]; exact hpl
  have hpPrev : prevRealIdx? p.tokens p.tokens.size = some l := by
    apply prevReal_of_gap hlp (by intro he; rw [he] at hpropL; cases hpropL)
    intro r h1 h2
    exact exact_gap_placeholder hpslots hlk (by omega) r h1 (by omega)
  have hlPrev : prevRealIdx? p.tokens l = some j := by
    apply prevReal_of_gap hjl.1 (by intro he; rw [he] at hpropJ; cases hpropJ)
    exact exact_gap_placeholder hpslots hjl (by omega)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hpropJa : (adOf p).tokens[j]!.val.isNodeProperty = true := by rwa [hadtok]
  have hpropLa : (adOf p).tokens[l]!.val.isNodeProperty = true := by rwa [hadtok]
  have hpPreva : prevRealIdx? (adOf p).tokens (adOf p).tokens.size = some l := by rwa [hadtok]
  have hlPreva : prevRealIdx? (adOf p).tokens l = some j := by rwa [hadtok]
  obtain ⟨t,ht,hpush⟩ := dispatchContent_tokens_push_prop hdis hc
  have hrun := trailingNodeRun?_dispatch_prop_onProp hdis hc hpPreva hpropLa
  have hst : q.tokens[l]!.val.isNodeProperty = true := by
    rw [hpush,push_getElem!_below _ (prevRealIdx?_lt hpPreva)]
    exact hpropLa
  have hx : crossedPropsExcessPos? q.tokens ≠ none := by
    rw [hpush]
    exact crossedPropsExcessPos?_push_prop_three ht hpPreva hpropLa hlPreva hpropJa
  have hdang := danglingNodePos?_ne_none_of_crossed hpark.1 hrun hst hx
  have had : q.allowDirectives = false := by
    rw [dispatchContent_preserves_allowDirectives _ _ _ hdis]
    unfold adOf; split
    · rfl
    · rename_i h; simpa using h
  have hdp : q.directivesPresent = false := by
    have hh := (dirInv_of_prefix hqpath).2.dpAD
    cases he : q.directivesPresent
    · rfl
    · rw [had] at hh; cases hh he
  have hfl : q.flowLevel = 0 := by simpa [ScannerState.inFlow] using hpark.1
  have hkey : q.simpleKey.possible = true := by
    rcases (live_base_of_prefix hqpath hdp).1 hfl with h | h
    · rw [hpark.2.2.2.1] at h; cases h
    · exact h
  have hbound := ((fn_inv_of_prefix hqpath).2.2.1 hkey).2.1
  have hoff := (scanBundle_of_prefix hqpath).kbc.1 hkey
  have hg := root_saved_gap_final hqpath hraw hbase hfl hdp hkey hslots hqroot hdepth
  obtain ⟨fuel,hs⟩ := actual_scan_suffix hqpath hraw
  exact property_park_gap_refuted hqpath hpark hdang hkey hoff
    (sentinel_no_mark hqpath hbase _) hbound hg hraw fuel hs

lemma prop_weightless {t : YamlToken} (hp : t.isNodeProperty = true) :
    wt (some t) = 0 := by cases t <;> simp_all [YamlToken.isNodeProperty,wt]

lemma prop_preserves_flow {ts : Array PT} {i : Nat} (hi : i < ts.size)
    (hp : ts[i].val.isNodeProperty = true) :
    flowNesting ts (i+1) = flowNesting ts i := by
  apply flowNesting_non_flow_step ts i hi
  all_goals intro h; rw [h] at hp; cases hp

lemma root_no_three_properties {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i+2 < ts.size)
    (hb : df ts 0 i = 0) (hf : flowNesting ts i = 0)
    (h1 : (ts[i]'(by omega)).val.isNodeProperty = true)
    (h2 : (ts[i+1]'(by omega)).val.isNodeProperty = true)
    (h3 : ts[i+2].val.isNodeProperty = true) : False := by
  have hi1 : i < ts.size := by omega
  have hi2 : i+1 < ts.size := by omega
  have hf3 : flowNesting ts (i+2) = 0 := by
    rw [show i+2=i+1+1 by omega,prop_preserves_flow hi2 h2,prop_preserves_flow hi1 h1,hf]
  have hb3 : df ts 0 (i+3) = 0 := by
    have he := flat_span (a:=ts) (i:=i) (j:=i+3) (by omega) (by omega)
      (fun k hk ha hbb => by
        rcases (show k=i ∨ k=i+1 ∨ k=i+2 by omega) with rfl | rfl | rfl
        · exact prop_weightless h1
        · exact prop_weightless h2
        · exact prop_weightless h3)
    rwa [hb] at he
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i < (raw.filter keep).size at hi1
    change i+1 < (raw.filter keep).size at hi2
    change i+2 < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val.isNodeProperty = true at h1
    change (raw.filter keep)[i+1].val.isNodeProperty = true at h2
    change (raw.filter keep)[i+2].val.isNodeProperty = true at h3
    change flowNesting (raw.filter keep) (i+2) = 0 at hf3
    change df (raw.filter keep) 0 (i+3) = 0 at hb3
    obtain ⟨j,hj⟩ := filter_site raw i hi1
    obtain ⟨l,hl⟩ := filter_site raw (i+1) hi2
    obtain ⟨k,hk⟩ := filter_site raw (i+2) hi
    have hjl := filter_gap hj hl
    have hlk := filter_gap hl hk
    have hpropJ : (raw[j]'hj.1).val.isNodeProperty = true := by
      have he := hj.2.1
      rw [getElem!_pos (raw.filter keep) _ hi1,getElem!_pos raw _ hj.1] at he
      rwa [he] at h1
    have hpropL : (raw[l]'hl.1).val.isNodeProperty = true := by
      have he := hl.2.1
      rw [getElem!_pos (raw.filter keep) _ hi2,getElem!_pos raw _ hl.1] at he
      rwa [he] at h2
    have hpropK : (raw[k]'hk.1).val.isNodeProperty = true := by
      have he := hk.2.1
      rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hk.1] at he
      rwa [he] at h3
    have hfraw := hk.2.2.2.2.symm.trans hf3
    have hkeep : keep (raw.toList[k]'(by simpa using hk.1)) = true := by
      have he := hk.2.2.1
      rw [getElem!_pos raw k hk.1] at he; exact he
    have hc := count_succ_true raw.toList keep k (by simpa using hk.1) hkeep
    have hz := df_filter_count raw (k+1) (by have := hk.1; omega)
    rw [hc,←hk.2.2.2.1,show i+2+1=i+3 by omega,hb3] at hz
    exact raw_root_no_triple hraw hj.1 hl.1 hk.1 hjl hlk hpropJ hpropL hpropK hfraw hz
  · cases hs

end L4YAML.Tests.Guards.RootPropertyRun
