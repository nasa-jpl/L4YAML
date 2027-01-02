module
public import L4YAML.Proofs.GrammarEquivalence.AtLevelPropertyGuard

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.CursorReplay
open L4YAML.Proofs.KeySlot
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.TokenLines
namespace L4YAML.Tests.Guards.PropertyOrder

lemma ready_at {input : String} {s p : ScannerState} {c : Char}
    (hpath : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) : At input p := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix hpath
  obtain ⟨sp',hcorr'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  exact at_of_corr (preprocess_cur hpre (cursorInv_of_prefix hpath).1) hcorr'
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (cursorInv_of_prefix hpath).2)

lemma property_offset {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : c = '&' ∨ c = '!')
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) :
    p.offset < q.offset := by
  have hm := preprocess_hasMore s p c hpre
  have hpo : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  have hpe : (adOf p).inputEnd = p.inputEnd := by unfold adOf; split <;> rfl
  have hpk := preprocess_peek_eq s p c hpre
  have hpk' : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpk
  have hzero : (adOf p).peekAt? 0 = some c := hpk'
  have hn : ((adOf p).col == 0 && atDocumentBoundary (adOf p)) = false := by
    rcases hc with rfl | rfl <;> simp [atDocumentBoundary,atDocumentStart,atDocumentEnd,hzero]
  have hg := dispatchContent_offset_gt (adOf p) q c (by rw [hpo,hpe]; exact hm) hpk' hn h
  simpa [hpo] using hg

lemma tail_offset_le {a b : ScannerState} (h : Tail a b) : a.offset ≤ b.offset := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ h ih => exact Nat.le_trans ih (Nat.le_of_lt (scanNextToken_progress _ _ h))

/-- Source order of distinct raw block properties is strict, including
same-line columns. This is a coordinate theorem, not just a token count. -/
lemma block_properties_strict {input : String} {raw : Array PT} (hraw : scan input = .ok raw)
    {j k : Nat} (hj : j < raw.size) (hk : k < raw.size) (hjk : j < k)
    (hjp : raw[j].val.isNodeProperty = true) (hkp : raw[k].val.isNodeProperty = true)
    (hjz : flowNesting raw j = 0) (hkz : flowNesting raw k = 0) :
    Past raw[j].pos raw[k].pos := by
  obtain ⟨s,p,q,c,end_,hpath,hstep,hpre,hc,hdis,hsize,hget,hpos,hps,hf,htail,hpref⟩ :=
    block_property_origin hraw hj hjp hjz
  obtain ⟨s',p',q',c',end',hpath',hstep',hpre',hc',hdis',hsize',hget',hpos',hps',hf',htail',hpref'⟩ :=
    block_property_origin hraw hk hkp hkz
  have htailq : Tail q s' := producer_before (.step hpath hstep) hpath' hstep' (by omega)
  have h1 := property_offset hpre hc hdis
  have h2 := tail_offset_le htailq
  have h3 := preprocess_offset_ge s' p' c' hpre'
  have hpast := At.past (ready_at hpath hpre) (ready_at hpath' hpre') (by omega)
  rwa [hpos,hpos']

/-- Strict order transfers from the exact raw property producers through
placeholder filtering. -/
lemma filtered_properties_strict {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {j k : Nat} (hj : j < ts.size) (hk : k < ts.size) (hjk : j < k)
    (hjp : ts[j].val.isNodeProperty = true) (hkp : ts[k].val.isNodeProperty = true)
    (hjz : flowNesting ts j = 0) (hkz : flowNesting ts k = 0) :
    Past ts[j].pos ts[k].pos := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    obtain ⟨u,hu⟩ := filter_site raw j hj
    obtain ⟨v,hv⟩ := filter_site raw k hk
    have hur := hu.1
    have hvr := hv.1
    have huval := hu.2.1
    have hvval := hv.2.1
    rw [getElem!_pos (raw.filter keep) j hj,getElem!_pos raw u hur] at huval
    rw [getElem!_pos (raw.filter keep) k hk,getElem!_pos raw v hvr] at hvval
    have huv : u < v := by
      by_cases hh : u < v
      · exact hh
      · have hc := count_mono raw.toList keep (show v ≤ u by omega)
        have hcu := hu.2.2.2.1
        have hcv := hv.2.2.2.1
        omega
    have hz1 : flowNesting raw u = 0 := hu.2.2.2.2.symm.trans hjz
    have hz2 : flowNesting raw v = 0 := hv.2.2.2.2.symm.trans hkz
    have hpr1 : raw[u].val.isNodeProperty = true := by rw [←huval]; exact hjp
    have hpr2 : raw[v].val.isNodeProperty = true := by rw [←hvval]; exact hkp
    change Past (raw.filter keep)[j].pos (raw.filter keep)[k].pos
    rw [huval,hvval]
    exact block_properties_strict hraw hur hvr huv hpr1 hpr2 hz1 hz2
  · cases hs

end L4YAML.Tests.Guards.PropertyOrder
