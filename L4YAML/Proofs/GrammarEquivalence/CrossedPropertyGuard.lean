module
public import L4YAML.Proofs.GrammarEquivalence.PropertyOrder

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.KeySlot
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.KeySiteCoordinateReduction
open L4YAML.Tests.Guards.PropertySiteFloor
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.ValueOwnerReceipt
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
namespace L4YAML.Tests.Guards.CrossedPropertyGuard

/-- Real positioned slots never change. The sole mutable slots are the
two reserved placeholders of a key; even these can only become the
corresponding key and mapping opener. -/
def ExactSlots (a b : Array PT) : Prop :=
  ∃ h : a.size ≤ b.size, ∀ j (hj : j < a.size),
    (b[j]'(by omega)) = a[j] ∨
      (a[j].val = .placeholder ∧ ((b[j]'(by omega)).val = .key ∨ (b[j]'(by omega)).val = .blockMappingStart))

lemma exact_trans {a b c : Array PT} (h1 : ExactSlots a b) (h2 : ExactSlots b c) :
    ExactSlots a c := by
  obtain ⟨hab,h1⟩ := h1
  obtain ⟨hbc,h2⟩ := h2
  refine ⟨by omega,fun j hj => ?_⟩
  rcases h1 j hj with he | ⟨hp,hb⟩
  · rcases h2 j (by omega) with he' | ⟨hp',hc⟩
    · exact .inl (he'.trans he)
    · exact .inr ⟨he ▸ hp',hc⟩
  · rcases h2 j (by omega) with he' | ⟨hp',hc⟩
    · exact .inr ⟨hp,he' ▸ hb⟩
    · rcases hb with hk | hk <;> rw [hk] at hp' <;> cases hp'

lemma pre_exact {s p : ScannerState} {n : Nat} (h : Pre s p n) : ExactSlots s.tokens p.tokens := by
  refine ⟨h.size_le,fun i hi => .inl ?_⟩
  have e := h.old i hi
  rw [Array.getElem?_eq_getElem (by have := h.size_le; omega),Array.getElem?_eq_getElem hi] at e
  exact Option.some.inj e

lemma disp_exact {p q : ScannerState} (h : Disp p q) (hk : AllKeysPlaceholderInv p) :
    ExactSlots p.tokens q.tokens := by
  refine ⟨h.size,fun j hj => ?_⟩
  rcases h.old j hj with e | ⟨hp,v,hq,hv⟩
  · rw [Array.getElem?_eq_getElem (by have := h.size; omega),Array.getElem?_eq_getElem hj] at e
    exact .inl (Option.some.inj e)
  · rw [Array.getElem?_eq_getElem (by have := h.size; omega)] at hq
    have e := Option.some.inj hq
    rw [e]
    rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_,_⟩
    · exact .inr ⟨(hk.1 hp).2.2.2 hj,.inl rfl⟩
    · exact .inr ⟨(hk.1 hp).2.2.1 hj,.inr rfl⟩

lemma step_exact {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q)) : ExactSlots s.tokens q.tokens := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  obtain ⟨_,_,hk⟩ := fn_inv_of_prefix path
  exact exact_trans (pre_exact hP) (disp_exact hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hk))

lemma tail_exact {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (tail : Tail s q) : ScanPrefix input q ∧ ExactSlots s.tokens q.tokens := by
  induction tail with
  | refl => exact ⟨path,⟨Nat.le_refl _,fun _ _ => .inl rfl⟩⟩
  | step _ h ih => exact ⟨.step ih.1 h,exact_trans ih.2 (step_exact ih.1 h)⟩

lemma prefix_exact {a b : Array PT} (h : a.toList <+: b.toList) : ExactSlots a b := by
  have hsz : a.size ≤ b.size := by simpa using h.length_le
  refine ⟨hsz,fun j hj => .inl ?_⟩
  have he := List.prefix_iff_getElem?.mp h j (by simpa using hj)
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem (by omega : j < b.size)] at he
  exact Option.some.inj he

lemma exact_slots_at_property {input : String} {s p q end_ : ScannerState} {c : Char} {raw : Array PT}
    (hpath : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (htail : Tail q end_) (hpref : end_.tokens.toList <+: raw.toList) :
    ExactSlots p.tokens raw := by
  obtain ⟨pp,cc,n,hpre',hP,hD⟩ := actual_halves hpath hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  obtain ⟨_,_,hka⟩ := fn_inv_of_prefix hpath
  exact exact_trans (disp_exact hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hka))
    (exact_trans (tail_exact (.step hpath hstep) htail).2 (prefix_exact hpref))

lemma property_exact_back {a b : Array PT} (he : ExactSlots a b)
    {j : Nat} (hj : j < a.size) (hb : j < b.size)
    (hp : b[j].val.isNodeProperty = true) : a[j] = b[j] := by
  rcases he.2 j hj with h | ⟨_,hh⟩
  · exact h.symm
  · rcases hh with hk | hk <;> rw [hk] at hp <;> cases hp

lemma prevReal_real {ts : Array PT} {n i : Nat}
    (h : prevRealIdx? ts n = some i) : (ts[i]!.val == .placeholder) = false := by
  induction n with
  | zero => cases h
  | succ n ih =>
    unfold prevRealIdx? at h
    split at h
    · exact ih h
    · obtain rfl := Option.some.inj h
      cases hp : ts[n]!.val == .placeholder
      · rfl
      · contradiction

/-- The run's first break reads exactly the second property's position
when the two properties have distinct lines and a value precedes them. -/
lemma two_property_cross {ts : Array PT} {l j k : Nat}
    (hprev : prevRealIdx? ts ts.size = some k)
    (hprev' : prevRealIdx? ts k = some j)
    (hprevV : prevRealIdx? ts j = some l)
    (hprop : ts[k]!.val.isNodeProperty = true)
    (hprop' : ts[j]!.val.isNodeProperty = true)
    (hv : ts[l]!.val = .value)
    (hl : ts[j]!.pos.line < ts[k]!.pos.line) :
    runLineCrossPos? ts = some ts[k]!.pos := by
  have hjk := prevRealIdx?_lt hprev'
  have hlj := prevRealIdx?_lt hprevV
  have hnoneV : propsBlockLineCrossLoop ts j = none := by
    rw [propsBlockLineCrossLoop_skip_gap j hlj (prevRealIdx?_gap hprevV),propsBlockLineCrossLoop_succ]
    simp [hv,YamlToken.isNodeProperty]
  have hnoneJ : propsBlockLineCrossLoop ts (j+1) = none := by
    have hn := prevReal_real hprev'
    rw [propsBlockLineCrossLoop_succ]
    simp [hn,hprop',hnoneV,hprevV,hv,YamlToken.isNodeProperty]
  have hnK : propsBlockLineCrossLoop ts k = none := by
    rw [propsBlockLineCrossLoop_skip_gap k hjk (prevRealIdx?_gap hprev'),hnoneJ]
  unfold runLineCrossPos?
  rw [hprev]
  simp only [hprop,↓reduceIte]
  rw [propsBlockLineCrossLoop_succ]
  simp [prevReal_real hprev,hprop,hnK,hprev',hprop',hl]

/-- In the actual two-property run, if its second property crosses a
line at the open key column, the scanner's crossed-run guard is active. -/
lemma raw_second_cross_dangling {input : String} {raw : Array PT}
    (hraw : scan input = .ok raw) {j l k : Nat} {a : ScannerState}
    (ha : ScanPrefix input a) (hfreeze : Frozen a a.tokens.size)
    (hcut : j+1 = a.tokens.size) (hjl : j < l) (hlk : l < k) (hk : k < raw.size)
    (hv : (raw[j]'(by omega)).val = .value)
    (hlp : (raw[l]'(by omega)).val.isNodeProperty = true)
    (hkp : raw[k].val.isNodeProperty = true) (hz : flowNesting raw k = 0)
    (hlines : (raw[l]'(by omega)).pos.line < raw[k].pos.line)
    (hgap : ∀ r (hr : r < raw.size), j < r → r < k → r ≠ l → raw[r].val = .placeholder)
    (hmem : ∃ e ∈ a.indents, e.column = (raw[k].pos.col : Int) ∧ e.column ≥ 0) :
    ∃ s p q c end_, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧
      scanNextToken_dispatchContent (adOf p) c = .ok q ∧
      k+1 = q.tokens.size ∧ q.tokens[k]? = some raw[k] ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList ∧ danglingNodePos? q ≠ none := by
  have hflat : ∀ r (hr : r < raw.size), j < r → r < k → w raw[r] = 0 := by
    intro r hr h1 h2
    by_cases he : r = l
    · subst r
      unfold w
      cases h : raw[l].val <;> simp_all [YamlToken.isNodeProperty,L4YAML.Proofs.BlockBalance.wt]
    · simp [w,hgap r hr h1 h2 he,L4YAML.Proofs.BlockBalance.wt]
  obtain ⟨_,s,p,q,c,end_,hpath,hstep,hpre,hc,hdis,hsize,hget,hpos,hps,hf,htail,hpref,e,hem,hecol⟩ :=
    raw_property_floor hraw ha hfreeze hcut (by omega) hk hkp hz hflat _ hmem
  have hqpath : ScanPrefix input q := .step hpath hstep
  have hslots := exact_trans (tail_exact hqpath htail).2 (prefix_exact hpref)
  have hjq : j < q.tokens.size := by omega
  have hlq : l < q.tokens.size := by omega
  have hkq : k < q.tokens.size := by omega
  have hjval : q.tokens[j].val = .value := by
    rcases hslots.2 j hjq with he | ⟨_,hbad⟩
    · rw [←he]; exact hv
    · rcases hbad with hb | hb <;> rw [hv] at hb <;> cases hb
  have hlpos := property_exact_back hslots hlq (by omega) hlp
  have hkpos : q.tokens[k] = raw[k] := by
    rw [Array.getElem?_eq_getElem hkq] at hget
    exact Option.some.inj hget
  have hlgap : ∀ r, j < r → r < l → q.tokens[r]!.val = .placeholder := by
    intro r h1 h2
    have hrq : r < q.tokens.size := by omega
    rw [getElem!_pos q.tokens r hrq]
    rcases hslots.2 r hrq with he | ⟨he,_⟩
    · rw [←he]; exact hgap r (by omega) h1 (by omega) (by omega)
    · exact he
  have hkgap : ∀ r, l < r → r < k → q.tokens[r]!.val = .placeholder := by
    intro r h1 h2
    have hrq : r < q.tokens.size := by omega
    rw [getElem!_pos q.tokens r hrq]
    rcases hslots.2 r hrq with he | ⟨he,_⟩
    · rw [←he]; exact hgap r (by omega) (by omega) h2 (by omega)
    · exact he
  have hjval' : q.tokens[j]!.val = .value := by rwa [getElem!_pos q.tokens j hjq]
  have hlval' : q.tokens[l]!.val.isNodeProperty = true := by rw [getElem!_pos q.tokens l hlq,hlpos]; exact hlp
  have hkval' : q.tokens[k]!.val.isNodeProperty = true := by rw [getElem!_pos q.tokens k hkq,hkpos]; exact hkp
  have hlpos' : q.tokens[l]!.pos = raw[l].pos := by rw [getElem!_pos q.tokens l hlq,hlpos]
  have hkpos' : q.tokens[k]!.pos = raw[k].pos := by rw [getElem!_pos q.tokens k hkq,hkpos]
  have hjprev := prevReal_of_gap hjl (by rw [hjval']; decide) hlgap
  have hlprev := prevReal_of_gap hlk (by intro he; rw [he] at hlval'; cases hlval') hkgap
  have hkprev : prevRealIdx? q.tokens q.tokens.size = some k := by
    apply prevReal_of_gap (by omega) (by intro he; rw [he] at hkval'; cases hkval')
    intro r h1 h2; omega
  have hcross := two_property_cross hkprev hlprev hjprev hkval' hlval' hjval' (by rwa [hlpos',hkpos'])
  have hrun : trailingNodeRun? q.tokens = some (l, some j) := by
    unfold trailingNodeRun?
    rw [hkprev]
    simp [hkval',hlprev,hlval',hjprev]
  have hind := L4YAML.Proofs.PreprocessIndentStable.dispatchContent_props_indents hc hdis
  have hadind : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  rw [hadind] at hind
  have hon : (q.indents.any fun x => x.column == (q.tokens[k]!.pos.col : Int)) = true := by
    rw [hind,hkpos']
    obtain ⟨i,hi,hget'⟩ := Array.mem_iff_getElem.mp hem
    rw [Array.any_eq_true]
    exact ⟨i,hi,by rw [hget']; simp [hecol]⟩
  have hf' : q.inFlow = false := by
    have hadlev : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    unfold ScannerState.inFlow at hf ⊢
    rwa [dispatchContent_preserves_flowLevel _ _ _ hdis,hadlev]
  exact ⟨s,p,q,c,end_,hpath,hstep,hpre,hdis,hsize,hget,htail,hpref,
    crossing_property_dangling hf' hrun hlval' hcross hon⟩


end L4YAML.Tests.Guards.CrossedPropertyGuard
