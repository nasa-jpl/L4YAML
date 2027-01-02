module
public import L4YAML.Proofs.GrammarEquivalence.ScannerOrder

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ScannerOrder
namespace L4YAML.Tests.Guards.PropertyIndentFloor

/-- A final property at depth zero originates at a depth-zero ready state.
The emitted slot is its position, not the post-dispatch cursor. -/
lemma block_property_origin {input : String} {raw : Array PT} (hraw : scan input = .ok raw)
    {k : Nat} (hk : k < raw.size) (hprop : raw[k].val.isNodeProperty = true)
    (hz : flowNesting raw k = 0) :
    ∃ s p q c end_, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧
      (c = '&' ∨ c = '!') ∧ scanNextToken_dispatchContent (adOf p) c = .ok q ∧
      k+1 = q.tokens.size ∧ q.tokens[k]? = some raw[k] ∧ raw[k].pos = p.currentPos ∧
      p.tokens.size = k ∧ p.inFlow = false ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList := by
  obtain ⟨end_,hprod,_,hpref,_⟩ := PropertyProducerOrigin.raw_property_origin hraw (j:=k) (v:=raw[k])
    (by simp [Array.getElem?_eq_getElem hk]) hprop
  obtain ⟨s,p,q,c,path,step,hpre,hc,hdis,hsize,hget,hpos,htail⟩ := hprod
  have hqpath : ScanPrefix input q := .step path step
  have hqk : k < q.tokens.size := by omega
  have hqprop : q.tokens[k].val.isNodeProperty = true := by
    rw [Array.getElem?_eq_getElem hqk] at hget
    rw [Option.some.inj hget]; exact hprop
  have hdep := depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref)
  have hqz : flowNesting q.tokens k = 0 := by rwa [←depth_kept hdep k (by omega)]
  have hn := L4YAML.Proofs.ParserWellBehaved.flowNesting_non_flow_step q.tokens k hqk
    (by intro he; rw [he] at hqprop; cases hqprop)
    (by intro he; rw [he] at hqprop; cases hqprop)
    (by intro he; rw [he] at hqprop; cases hqprop)
    (by intro he; rw [he] at hqprop; cases hqprop)
  have hfn := (fn_inv_of_prefix hqpath).2.1
  have hlev : q.flowLevel = 0 := by rw [←hfn,←hsize,hn,hqz]
  have he := dispatchContent_preserves_flowLevel _ _ _ hdis
  have hadlev : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hf : p.inFlow = false := by unfold ScannerState.inFlow; rw [←hadlev,←he,hlev]; rfl
  obtain ⟨t,ht,_⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hdis
  have hcount := congrArg List.length ht
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  simp [vals,toks,hadtok] at hcount
  exact ⟨s,p,q,c,end_,path,step,hpre,hc,hdis,hsize,hget,hpos,by omega,hf,htail,hpref⟩

/-- A property following a block-value cut through weightless raw slots
cannot be below any indent still open at the producing colon. -/
lemma raw_property_floor {input : String} {raw : Array PT} (hraw : scan input = .ok raw)
    {j k : Nat} {a : ScannerState}
    (ha : ScanPrefix input a) (hfreeze : Frozen a a.tokens.size)
    (hcut : j+1 = a.tokens.size) (hjk : j < k) (hk : k < raw.size)
    (hprop : raw[k].val.isNodeProperty = true) (hz : flowNesting raw k = 0)
    (hgap : ∀ l (hl : l < raw.size), j < l → l < k → w raw[l] = 0)
    (col : Int)
    (hmem : ∃ e ∈ a.indents, e.column = col ∧ e.column ≥ 0) :
    col ≤ (raw[k].pos.col : Int) ∧
    ∃ s p q c end_, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧
      (c = '&' ∨ c = '!') ∧ scanNextToken_dispatchContent (adOf p) c = .ok q ∧
      k+1 = q.tokens.size ∧ q.tokens[k]? = some raw[k] ∧ raw[k].pos = p.currentPos ∧
      p.tokens.size = k ∧ p.inFlow = false ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList ∧
      ∃ e ∈ p.indents, e.column = col := by
  obtain ⟨s,p,q,c,end_,hpath,hstep,hpre,hc,hdis,hsize,hget,hpos,hpSize,hf,htail,hpref⟩ :=
    block_property_origin hraw hk hprop hz
  have hat : Tail a s := producer_before ha hpath hstep (by omega)
  obtain ⟨_,_,hkeep⟩ := frozen_tail ha hat hfreeze
  have ⟨pp,cc,n,hpre',hP,hD⟩ := actual_halves hpath hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have has : a.tokens.size ≤ s.tokens.size := (tail_depth ha hat).2.1
  have hpa : a.tokens.toList <+: p.tokens.toList := by
    apply List.prefix_iff_getElem?.mpr
    intro l hl
    have hl' : l < a.tokens.size := by simpa using hl
    rw [Array.getElem?_toList,hP.old l (by omega),hkeep l hl',Array.getElem?_eq_getElem hl']
    rfl
  have hqpath : ScanPrefix input q := .step hpath hstep
  obtain ⟨_,_,hka⟩ := fn_inv_of_prefix hpath
  have hslt := slots_trans (disp_slots hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hka))
    (slots_trans (tail_slots hqpath htail).2 (prefix_slots hpref))
  obtain ⟨hSr,hslt⟩ := hslt
  obtain ⟨rest,hr⟩ := hpa
  have hflat : ∀ t ∈ rest, w t = 0 := by
    intro t hm
    obtain ⟨l,hl,he⟩ := List.getElem_of_mem hm
    let r := a.tokens.size+l
    have hrp : r < p.tokens.size := by
      have hlen := congrArg List.length hr
      simp at hlen
      dsimp [r]; omega
    have ht : p.tokens[r] = t := by
      have eq : p.tokens.toList[r]? = some t := by
        rw [←hr,List.getElem?_append_right (by simp [r])]
        rw [show r-a.tokens.toList.length=l by simp [r],List.getElem?_eq_getElem hl,he]
      have eq' : p.tokens[r]? = some t := by simpa only [Array.getElem?_toList] using eq
      rw [Array.getElem?_eq_getElem hrp] at eq'
      exact Option.some.inj eq'
    have hrr : r < raw.size := by omega
    have hz' := hgap r hrr (by dsimp [r]; omega) (by omega)
    rcases hslt r hrp with hsame | ⟨hph,_⟩
    · rw [←ht]; unfold w at hz' ⊢; rwa [←hsame]
    · rw [←ht]; simp [w,hph,L4YAML.Proofs.BlockBalance.wt]
  have hrep : replay p.tokens = replay a.tokens := by
    rw [replay_eq,replay_eq,←hr,replayL_flat _ _ hflat]
  obtain ⟨e,hem,hecol,henn⟩ := hmem
  have hrepA := (indentReplay_of_prefix ha).2
  unfold IndentCols at hrepA
  have hem' : e ∈ a.indents.toList.drop 1 := by
    have heTop : e ∈ a.indents.toList := by simpa using hem
    have hbase := (indentReplay_of_prefix ha).1.1
    cases hL : a.indents.toList with
    | nil => rw [hL] at heTop; cases heTop
    | cons hd tl =>
      rw [hL] at hbase heTop
      simp only [List.drop_succ_cons,List.drop_zero] at ⊢
      have hb : hd.column = -1 := by simp at hbase; exact hbase.1
      have hm : e = hd ∨ e ∈ tl := List.mem_cons.mp heTop
      rcases hm with he | he
      · rw [he,hb] at henn; omega
      · exact he
  have hm : (e.column,e.isSequence) ∈ replay p.tokens := by
    rw [hrep,←hrepA]
    exact List.mem_map.mpr ⟨e,hem',rfl⟩
  have hri := repInv_of_prefix hpath
  have hpreRep := (RepInv_preprocess _ _ _ hpre (dirInv_of_prefix hpath).2 hri.2 hri.1).1.rep.2
  unfold IndentCols at hpreRep
  rw [←hpreRep] at hm
  obtain ⟨e',he',hee⟩ := List.mem_map.mp hm
  have hecol' : e'.column = col := (congrArg Prod.fst hee).trans hecol
  have hepm : e' ∈ p.indents := by simpa using List.mem_of_mem_drop he'
  have hS := scanBundle_of_prefix hpath
  have hmono := L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hS.mono
  have hle := hmono.le_currentIndent e' hepm
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor hS.cf hS.base p c hpre hf
  rw [hecol'] at hle
  refine ⟨?_,s,p,q,c,end_,hpath,hstep,hpre,hc,hdis,hsize,hget,hpos,hpSize,hf,htail,hpref,e',hepm,hecol'⟩
  rw [hpos]
  exact Int.le_trans hle hfloor

end L4YAML.Tests.Guards.PropertyIndentFloor
