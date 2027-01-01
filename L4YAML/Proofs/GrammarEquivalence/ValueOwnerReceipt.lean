module
public import L4YAML.Proofs.GrammarEquivalence.BlockOwnerSpan

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.KeySiteCoordinateReduction
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.TrailingFrontier
namespace L4YAML.Tests.Guards.ValueOwnerReceipt

/-- The actual colon producer's complete stack is visible at precisely
the corresponding final filtered token cut. -/
lemma value_owner_cut {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val = .value) (hz : flowNesting ts i = 0) :
    ∃ raw j v s p q c end_,
      scan input = .ok raw ∧ ts = raw.filter keep ∧
      FilterSite raw i j ∧ raw[j]? = some v ∧ v.val = .value ∧
      ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧ c = ':' ∧
      scanValue (adOf p) = .ok q ∧ p.inFlow = false ∧
      j+1 = q.tokens.size ∧ q.tokens[j]? = some v ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList ∧
      R ts i = replay q.tokens := by
  obtain ⟨raw,j,v,s,p,q,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,hc,hscan,hf,hjlast,hqv,htail,hprefix,_⟩ :=
    block_value_origin hs hi hv hz
  have hqpath : ScanPrefix input q := .step hpath hstep
  have hfr := value_receipt_frozen hpath hpre hf hscan
  obtain ⟨_,_,hkeep⟩ := frozen_tail hqpath htail hfr
  have hqp : q.tokens.toList <+: end_.tokens.toList := by
    apply List.prefix_iff_getElem?.mpr
    intro k hk
    have hk' : k < q.tokens.size := by simpa using hk
    rw [Array.getElem?_toList,hkeep k hk',Array.getElem?_eq_getElem hk']; rfl
  have hqpRaw := hqp.trans hprefix
  obtain ⟨rest,hr⟩ := hqpRaw
  have he : raw.toList.take (j+1) = q.tokens.toList := by
    rw [←hr,hjlast,←Array.length_toList,List.take_left]
  have hp' : raw.toList.take (j+1) <+: raw.toList := List.take_prefix _ _
  obtain ⟨rem,hrem⟩ := hp'.filter keep
  have hjr := hj.1
  have hkr : keep raw.toList[j] = true := by
    have hk := hj.2.2.1
    rw [getElem!_pos raw j hjr] at hk
    exact hk
  have hlen : ((raw.toList.take (j+1)).filter keep).length = i+1 := by
    change countBefore raw.toList keep (j+1) = i+1
    rw [count_succ_true raw.toList keep j (by simpa using hjr) hkr,←hj.2.2.2.1]
  have hcut : R ts (i+1) = replay q.tokens := by
    rw [R,hts,Array.toList_filter,←hrem,←hlen,List.take_left,replay_filter,he,←replay_eq]
  have hn : R ts (i+1) = R ts i := by
    rw [R_succ hi]; simp [act,hv]
  refine ⟨raw,j,v,s,p,q,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,hc,hscan,hf,hjlast,hqv,htail,hprefix,?_⟩
  rwa [hn] at hcut

/-- At the actual value-producing scanner step, the mapping belonging
to the parsed key is still live and bounds the scanner's active indent. -/
lemma key_col_le_value_indent {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (hk : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value) :
    ∃ raw j v s pre out c end_,
      scan input = .ok raw ∧ ts = raw.filter keep ∧
      FilterSite raw q.pos j ∧ raw[j]? = some v ∧ v.val = .value ∧
      ScanPrefix input s ∧ scanNextToken s = .ok (some out) ∧
      scanNextToken_preprocess s = .ok (some (pre,c)) ∧ c = ':' ∧
      scanValue (adOf pre) = .ok out ∧ pre.inFlow = false ∧
      j+1 = out.tokens.size ∧ out.tokens[j]? = some v ∧
      Tail out end_ ∧ end_.tokens.toList <+: raw.toList ∧
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col ≤ out.currentIndent ∧
      ∃ e ∈ out.indents, e.column = ((p.peekPos?.getD {offset:=0,line:=0,col:=0}).col : Int) ∧ e.column ≥ 0 := by
  obtain ⟨hqt,_,hzq⟩ := key_span ht hp hz hk
  have hqi := pos_lt_of_peek hv
  have hqi' : q.pos < ts.size := by rwa [←hqt]
  have hqv : ts[q.pos].val = .value := by
    simpa [←hqt] using L4YAML.Tests.Guards.ParserFloor.peek_val hv
  obtain ⟨raw,j,v,s,pre,out,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,hc,hscan,hf,hjlast,hqvget,htail,hprefix,hcut⟩ :=
    value_owner_cut hs hqi' hqv hzq
  obtain ⟨hown,hps⟩ := key_owner_survives hs ht hp hz hk hv
  let col := (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col
  have hm : ((col : Int),false) ∈ R ts (p.pos+1) := by
    obtain ⟨L,hL⟩ := List.getLast?_eq_some_iff.mp hown
    rw [hL]; simp [col]
  have hm' : ((col : Int),false) ∈ replay out.tokens := by
    rw [←hcut]
    exact hps.subset hm
  have hpathOut : ScanPrefix input out := .step hpath hstep
  have hrep := (indentReplay_of_prefix hpathOut).2
  unfold IndentCols at hrep
  rw [←hrep] at hm'
  obtain ⟨e,he,hee⟩ := List.mem_map.mp hm'
  have hcol : e.column = (col : Int) := congrArg Prod.fst hee
  have hmem : e ∈ out.indents := by
    simpa using (List.mem_of_mem_drop he)
  have hbound := (scanBundle_of_prefix hpathOut).mono.le_currentIndent e hmem
  rw [hcol] at hbound
  exact ⟨raw,j,v,s,pre,out,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,hc,hscan,hf,hjlast,hqvget,htail,hprefix,hbound,e,hmem,hcol,by rw [hcol]; omega⟩

end L4YAML.Tests.Guards.ValueOwnerReceipt
