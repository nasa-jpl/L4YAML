module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLineStamp
public import L4YAML.Proofs.GrammarEquivalence.PropertyProducerOrigin

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarEntryLineHistory L4YAML.Tests.Guards.GrammarEntryTab
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.PropertyProducerOrigin L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.GrammarPropertyHistory

lemma last_real_slot {ts : Array PT} {v : PT}
    (h : lastRealToken? ts=some v) : ∃ j : Nat, ts[j]?=some v := by
  unfold lastRealToken? at h
  split at h
  · rename_i hp
    dsimp only at h
    split at h
    · rename_i h1
      have h1' : ts.size-1>0 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at h1; exact h1.2
      try dsimp only at h
      split at h
      · rename_i h2
        have h2' : ts.size-1>1 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at h2; exact h2.2
        refine ⟨ts.size-1-2,?_⟩
        rw [Array.getElem?_eq_getElem (by omega),← getElem!_pos _ _ (by omega),Option.some.inj h]
      · refine ⟨ts.size-1-1,?_⟩
        rw [Array.getElem?_eq_getElem (by omega),← getElem!_pos _ _ (by omega),Option.some.inj h]
    · refine ⟨ts.size-1,?_⟩
      rw [Array.getElem?_eq_getElem (by omega),← getElem!_pos _ _ (by omega),Option.some.inj h]
  · contradiction

/-- The reader cannot step past a real intervening token. -/
lemma last_real_slot_with_gap {ts : Array PT} {v : PT}
    (h : lastRealToken? ts=some v) :
    ∃ j : Nat, ts[j]?=some v ∧ ∀ k : Nat, j<k → k<ts.size → ts[k]!.val=.placeholder := by
  unfold lastRealToken? at h
  split at h
  · rename_i hp
    dsimp only at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h1
      try dsimp only at h
      split at h
      · rename_i h2
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h2
        refine ⟨ts.size-1-2,?_,?_⟩
        · rw [Array.getElem?_eq_getElem (by omega),← getElem!_pos _ _ (by omega),Option.some.inj h]
        · intro k hk hkt
          have he : k=ts.size-1 ∨ k=ts.size-1-1 := by omega
          rcases he with rfl|rfl
          · exact h1.1
          · exact h2.1
      · refine ⟨ts.size-1-1,?_,?_⟩
        · rw [Array.getElem?_eq_getElem (by omega),← getElem!_pos _ _ (by omega),Option.some.inj h]
        · intro k hk hkt
          have : k=ts.size-1 := by omega
          subst k
          exact h1.1
    · refine ⟨ts.size-1,?_,?_⟩
      · rw [Array.getElem?_eq_getElem (by omega),← getElem!_pos _ _ (by omega),Option.some.inj h]
      · intro k hk hkt; omega
  · contradiction

/-- A real non-property final token remains a barrier to all older
properties through any successful preprocessing. -/
lemma prepared_nonproperty_barrier {i : String} {s p : ScannerState} {c : Char} {t : PT}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : s.tokens.back?=some t) (hnp : t.val.isNodeProperty=false) (hnt : t.val≠.placeholder) :
    lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line=false := by
  cases hh : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line
  · rfl
  · exfalso
    unfold lastTokenIsNodePropertyOnLine at hh
    split at hh
    · rename_i v hv
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      obtain ⟨j,hj,hgap⟩ := last_real_slot_with_gap hv
      have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
      rw [had] at hj hgap
      obtain ⟨n,hP⟩ := pre_of hp (fun t ht hprop => prop_last path ht hprop)
      have hjp : j<p.tokens.size := by
        by_cases h : j<p.tokens.size
        · exact h
        · rw [Array.getElem?_eq_none (by omega)] at hj
          contradiction
      have hjs : j<s.tokens.size := by
        by_cases h : j<s.tokens.size
        · exact h
        · obtain ⟨u,hu,hv,_⟩ := hP.mid (by omega) hjp
          have he := Option.some.inj (hu.symm.trans hj)
          have hprop := hh.1
          rw [←he] at hprop
          rcases hv with he|he <;> rw [he] at hprop <;> cases hprop
      have hsz : s.tokens.size>0 := by omega
      have hback : s.tokens[s.tokens.size-1]?=some t := by
        simpa [Array.back?] using hs
      have hbackP := (hP.old (s.tokens.size-1) (by omega)).trans hback
      by_cases he : j=s.tokens.size-1
      · rw [he,hbackP] at hj
        have hve := Option.some.inj hj
        have hprop := hh.1
        rw [←hve,hnp] at hprop
        contradiction
      · have hlast := hgap (s.tokens.size-1) (by omega) (by have := hP.size_le; omega)
        rw [Array.getElem?_eq_getElem (by have := hP.size_le; omega)] at hbackP
        rw [getElem!_pos _ _ (by have := hP.size_le; omega),Option.some.inj hbackP] at hlast
        exact hnt hlast
    · contradiction

/-- Preprocessing may add block ends and reservation slots but cannot
manufacture a property or change its exact position. -/
lemma prepared_property_origin {i : String} {s p : ScannerState} {c : Char} {j : Nat} {v : PT}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hv : (adOf p).tokens[j]?=some v) (ht : v.val.isNodeProperty=true) :
    Produced i s j v := by
  have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
  rw [had] at hv
  obtain ⟨n,hP⟩ := pre_of hp (fun t ht hprop => prop_last path ht hprop)
  have hj : j<p.tokens.size := by
    by_cases h : j<p.tokens.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at hv
      contradiction
  by_cases h : j<s.tokens.size
  · exact origins_of_prefix path j v ((hP.old j h).symm.trans hv) ht
  · obtain ⟨t,hget,hval,_⟩ := hP.mid (by omega) hj
    have he := Option.some.inj (hget.symm.trans hv)
    rw [←he] at ht
    rcases hval with he | he <;> rw [he] at ht <;> cases ht

lemma tail_landing_le {i : String} {s t : ScannerState}
    (path : ScanPrefix i s) (ht : Tail s t) :
    ScanPrefix i t ∧ (skipSep (surf i t)).chars.length≤(skipSep (surf i s)).chars.length := by
  induction ht with
  | refl => exact ⟨path,Nat.le_refl _⟩
  | step ht hs ih =>
    exact ⟨.step ih.1 hs, Nat.le_trans (Nat.le_of_lt (native_success_advance ih.1 hs).2) ih.2⟩

lemma line_entry_no_property {i : String} {s p : ScannerState} {A : Warrant}
    {a q : SurfPos} {n : Nat} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hsrc : a.chars<:+i.toList) (hline : AtLine a) (hind : SIndent n a q)
    (hq : q.chars≠[]) : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line=false := by
  cases hh : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line
  · rfl
  · exfalso
    unfold lastTokenIsNodePropertyOnLine at hh
    split at hh
    · rename_i v hv
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      have hprop : v.val.isNodeProperty=true := hh.1
      have hvl : v.pos.line=(adOf p).line := hh.2
      obtain ⟨j,hj⟩ := last_real_slot hv
      obtain ⟨u,w,t,d,hu,hs,hw,hd,_,_,_,hpos,htail⟩ := prepared_property_origin path hp hj hprop
      obtain ⟨x,hcx⟩ := corr_of_prefix hu
      obtain ⟨y,hcy,hy⟩ := land_skip hcx hw
      have hhead : y.chars.head?=some d := (peek_eq_head_of_corr hcy).symm.trans (preprocess_peek_eq u w d hw)
      have hyStop : SepStop y := by
        obtain ⟨cs,col⟩ := y
        cases cs with
        | nil => simp at hhead
        | cons e tl => simp at hhead; subst e; rcases hd with rfl|rfl <;> simp [SepStop]
      have hlen := Nat.lt_of_le_of_lt (tail_landing_le (.step hu hs) htail).2 (native_success_advance hu hs).2
      have hyLen : q.chars.length<y.chars.length := by
        rw [←hb.aligned,skipSep_stop hstop,surf_of_corr (prefix_input hu) hcx,hy,skipSep_stop hyStop] at hlen
        exact hlen
      have hwi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hw).trans (prefix_input hu)
      have hpi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
      have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
      rw [hpos,hpl] at hvl
      exact line_entry_no_earlier_content hcy hc hwi hpi hvl.symm hsrc hline hind hyLen hq hhead
        (by rcases hd with rfl|rfl <;> decide) (by rcases hd with rfl|rfl <;> decide)
    · contradiction

open L4YAML.Tests.Guards.GrammarLineStamp
open L4YAML.Proofs.DirectiveRuns

lemma compact_owner_token {i : String} {s : ScannerState} {o : Owner}
    (hr : OwnerReceipt i s o) (ho : CompactOwner o) :
    ∃ t, s.tokens.back?=some t ∧ t.val.isNodeProperty=false ∧ t.val≠.placeholder := by
  cases hr with
  | root => cases ho
  | sequence _ _ _ _ _ hd =>
    rw [scanBlockEntry_tokens _ _ hd]
    simp only [ScannerState.emit,Array.back?_push]
    exact ⟨_,rfl,rfl,by intro h; cases h⟩
  | explicitKey _ _ _ _ _ hd =>
    rw [scanKey_tokens _ _ hd]
    simp only [ScannerState.emit,Array.back?_push]
    exact ⟨_,rfl,rfl,by intro h; cases h⟩
  | explicitValue _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hd]
    simp only [ScannerState.emit,Array.back?_push]
    exact ⟨_,rfl,rfl,by intro h; cases h⟩
  | implicitValue => cases ho
  | emptyValue => cases ho

lemma compact_entry_no_property {i : String} {s p : ScannerState} {A : Warrant}
    {o : Owner} {a q : SurfPos} {n : Nat} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (ha : A o) (hstart : OwnerStart o a) (hi : SIndent n a q)
    (ho : CompactOwner o) :
    lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line=false := by
  obtain ⟨t,ht,hnp,hnt⟩ := compact_owner_token (compact_entry_receipt hb ha hstart hi) ho
  exact prepared_nonproperty_barrier path hp ht hnp hnt

/-- The grammar entry origin alone settles both the document-marker
and property-history guards, irrespective of which compact marker it uses. -/
lemma entry_property_marker_clear {i : String} {s p : ScannerState} {A : Warrant}
    {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hor : EntryOriginIn i A q) (hq : q.chars≠[]) :
    lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line=false ∧
    (adOf p).markerOnLine=false := by
  obtain ⟨a,hor,hsrc,_⟩ := hor
  have h : (adOf p).docStartLine≠some (adOf p).line ∧
      lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line=false := by
    cases hor with
    | line hl hi => exact ⟨line_entry_no_doc_marker path hp hc hb hstop hsrc hl hi hq,
        line_entry_no_property path hp hc hb hstop hsrc hl hi hq⟩
    | compact ha hstart ho hi => exact ⟨compact_entry_no_doc_marker hp hc hb ha hstart hi ho,
        compact_entry_no_property path hp hb ha hstart hi ho⟩
  exact ⟨h.2,by unfold ScannerState.markerOnLine; exact beq_eq_false_iff_ne.mpr h.1⟩

end L4YAML.Tests.Guards.GrammarPropertyHistory
