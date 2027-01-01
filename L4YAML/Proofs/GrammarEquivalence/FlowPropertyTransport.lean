module
public import L4YAML.Proofs.GrammarEquivalence.FlowPropertyLayout

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.FlowPropertyLayout
namespace L4YAML.Tests.Guards.FlowPropertyTransport

def PropAt (a : Array PT) (i : Nat) : Prop :=
  a[i]!.val.isNodeProperty = true

def AliasAt (a : Array PT) (i : Nat) : Prop :=
  ∃ n : String, a[i]!.val = .alias n

def Gap (a : Array PT) (i j : Nat) : Prop :=
  i < j ∧ ∀ k, i < k → k < j → a[k]!.val = .placeholder

/-- No real property directly before an alias, and no run of three properties,
at positive flow depth. Placeholders may lie between the real tokens. -/
def PropertyRaw (a : Array PT) : Prop :=
  (∀ i j, j < a.size → 0 < flowNesting a j → Gap a i j →
    PropAt a i → ¬ AliasAt a j) ∧
  (∀ i j k, k < a.size → 0 < flowNesting a k →
    Gap a i j → Gap a j k → PropAt a i → PropAt a j → ¬ PropAt a k)


lemma prop_old {a b : Array PT} (h : SlotTransport a b) {i : Nat} (hi : i < a.size)
    (hp : PropAt b i) : PropAt a i := by
  obtain ⟨hs,he⟩ := h
  unfold PropAt at *
  rw [getElem!_pos b i (by omega)] at hp
  rw [getElem!_pos a i hi]
  rcases he i hi with heq | ⟨_,heq | heq⟩
  · rwa [heq] at hp
  · rw [heq] at hp; cases hp
  · rw [heq] at hp; cases hp

lemma alias_old {a b : Array PT} (h : SlotTransport a b) {i : Nat} (hi : i < a.size)
    (hp : AliasAt b i) : AliasAt a i := by
  obtain ⟨hs,he⟩ := h
  obtain ⟨n,hp⟩ := hp
  rw [getElem!_pos b i (by omega)] at hp
  refine ⟨n,?_⟩
  rw [getElem!_pos a i hi]
  rcases he i hi with heq | ⟨_,heq | heq⟩
  · rwa [heq] at hp
  · rw [heq] at hp; cases hp
  · rw [heq] at hp; cases hp

lemma gap_old {a b : Array PT} (h : SlotTransport a b) {i j : Nat}
    (hj : j ≤ a.size) (hg : Gap b i j) : Gap a i j := by
  obtain ⟨hs,he⟩ := h
  refine ⟨hg.1,?_⟩
  intro k hk1 hk2
  have hka : k < a.size := by omega
  have hkb : k < b.size := by omega
  have hph := hg.2 k hk1 hk2
  rw [getElem!_pos b k hkb] at hph
  rw [getElem!_pos a k hka]
  rcases he k hka with heq | ⟨hp,_⟩
  · rwa [heq] at hph
  · exact hp

lemma old_pair {a b : Array PT} (h : SlotTransport a b) (hd : DepthKept a b)
    (ha : PropertyRaw a) {i j : Nat} (hj : j < a.size)
    (hf : 0 < flowNesting b j) (hg : Gap b i j)
    (hp : PropAt b i) (hb : AliasAt b j) : False := by
  have hh := depth_kept hd j (by omega)
  exact ha.1 i j hj (by omega) (gap_old h (by omega) hg)
    (prop_old h (by have := hg.1; omega) hp) (alias_old h hj hb)

lemma old_triple {a b : Array PT} (h : SlotTransport a b) (hd : DepthKept a b)
    (ha : PropertyRaw a) {i j k : Nat} (hk : k < a.size)
    (hf : 0 < flowNesting b k) (hg : Gap b i j) (hg' : Gap b j k)
    (hp : PropAt b i) (hp' : PropAt b j) (hb : PropAt b k) : False := by
  have hh := depth_kept hd k (by omega)
  have h1 := hg.1
  have h2 := hg'.1
  exact ha.2 i j k hk (by omega) (gap_old h (by omega) hg)
    (gap_old h (by omega) hg') (prop_old h (by omega) hp) (prop_old h (by omega) hp')
    (prop_old h hk hb)

/-- Converse to prevRealIdx?_gap, for an actually real preceding token. -/
lemma prev_of_gap {a : Array PT} {i j : Nat} (hg : Gap a i j)
    (hn : a[i]!.val ≠ .placeholder) : prevRealIdx? a j = some i := by
  induction j generalizing i with
  | zero => have := hg.1; omega
  | succ j ih =>
    have hij := hg.1
    by_cases he : i = j
    · subst i
      simp [prevRealIdx?,hn]
    · have hj : i < j := by omega
      have hph := hg.2 j hj (by omega)
      simp only [prevRealIdx?,hph,beq_self_eq_true,if_true]
      exact ih ⟨hj,fun k h1 h2 => hg.2 k h1 (by omega)⟩ hn

lemma prop_not_ph {a : Array PT} {i : Nat} (h : PropAt a i) :
    a[i]!.val ≠ .placeholder := by
  intro he
  unfold PropAt at h
  rw [he] at h
  cases h

lemma runFull_of_pair {p : ScannerState} {i j : Nat} (hf : p.inFlow = true)
    (h1 : Gap p.tokens i j) (h2 : Gap p.tokens j p.tokens.size)
    (hp : PropAt p.tokens i) (hp' : PropAt p.tokens j) :
    propertyRunFull p = true := by
  have hprev := prev_of_gap h1 (prop_not_ph hp)
  have hlast := prev_of_gap h2 (prop_not_ph hp')
  simp [propertyRunFull,hlast,hprev,hf,PropAt] at hp hp' ⊢
  exact ⟨hp',hp⟩

open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerAllowDirectives
lemma flow_push_mark {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q)) :
    ∃ t, vals q = vals p ++ [t] ∧ (isBracket t = true ∨ t = .flowEntry) := by
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · have hs := Option.some.inj (Except.ok.inj h)
    subst hs
    exact ⟨_,scanFlowSequenceStart_vals p,.inl rfl⟩
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hs := Option.some.inj (Except.ok.inj h)
            subst hs
            exact ⟨_,scanFlowSequenceEnd_vals p,.inl rfl⟩
    · split at h
      · have hs := Option.some.inj (Except.ok.inj h)
        subst hs
        exact ⟨_,scanFlowMappingStart_vals p,.inl rfl⟩
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hs := Option.some.inj (Except.ok.inj h)
                subst hs
                exact ⟨_,scanFlowMappingEnd_vals p,.inl rfl⟩
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i sfe hfe
                have hs := Option.some.inj (Except.ok.inj h)
                subst hs
                exact ⟨_,L4YAML.Proofs.BlockBalance.scanFlowEntry_vals p _ hfe,.inr rfl⟩
          · simp at h


lemma content_alias_char {p q : ScannerState} {c : Char} {n : String}
    (h : scanNextToken_dispatchContent p c = .ok q)
    (hval : (vals q).getLast? = some (.alias n)) : c = '*' := by
  by_cases ha : c = '&'
  · subst c
    obtain ⟨a,he⟩ := dispatchContent_anchor_tokens h
    simp [vals,toks,he] at hval
  by_cases hb : c = '!'
  · subst c
    obtain ⟨hd,sf,he⟩ := dispatchContent_tag_tokens h
    simp [vals,toks,he] at hval
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i he; exact (ha (by simpa using he)).elim
  split at h
  · rename_i he; simpa using he
  split at h
  · rename_i he; exact (hb (by simpa using he)).elim
  split at h
  · split at h
    · simp at h
    · generalize hs : scanBlockScalar p = r at h
      cases r with
      | error => simp at h
      | ok v =>
        obtain ⟨str,sty,he⟩ := scanBlockScalar_tokens_push hs
        have hv : q = v := (Except.ok.inj h).symm
        subst q
        simp [vals,toks,he] at hval
  split at h
  · generalize hs : scanDoubleQuoted p = r at h
    cases r with
    | error => simp at h
    | ok v =>
      obtain ⟨str,he⟩ := scanDoubleQuoted_tokens hs
      dsimp only [] at h
      have hv : q = (if v.simpleKey.possible then
          { v with simpleKey := { v.simpleKey with endLine := v.line } } else v) :=
        (Except.ok.inj h).symm
      subst q
      have htok : (if v.simpleKey.possible then
          { v with simpleKey := { v.simpleKey with endLine := v.line } } else v).tokens
          = v.tokens := by split <;> rfl
      unfold vals toks at hval
      rw [htok,he] at hval
      simp at hval
  split at h
  · generalize hs : scanSingleQuoted p = r at h
    cases r with
    | error => simp at h
    | ok v =>
      obtain ⟨str,he⟩ := scanSingleQuoted_tokens hs
      dsimp only [] at h
      have hv : q = (if v.simpleKey.possible then
          { v with simpleKey := { v.simpleKey with endLine := v.line } } else v) :=
        (Except.ok.inj h).symm
      subst q
      have htok : (if v.simpleKey.possible then
          { v with simpleKey := { v.simpleKey with endLine := v.line } } else v).tokens
          = v.tokens := by split <;> rfl
      unfold vals toks at hval
      rw [htok,he] at hval
      simp at hval
  split at h
  · generalize hs : scanPlainScalar p = r at h
    cases r with
    | error => simp at h
    | ok v =>
      obtain ⟨str,he⟩ := scanPlainScalar_tokens hs
      have hv : q = v := (Except.ok.inj h).symm
      subst q
      simp [vals,toks,he] at hval
  · simp at h

lemma content_prop_guard {p q : ScannerState} {c : Char} {t : YamlToken}
    (h : scanNextToken_dispatchContent p c = .ok q) (hp : p.peek? = some c)
    (hv : vals q = vals p ++ [t]) (hprop : t.isNodeProperty = true) :
    propertyRunFull p = false := by
  have hk : L4YAML.Proofs.PropsAdjacent.kind t ≠ 0 := by
    cases t <;> simp_all [YamlToken.isNodeProperty,L4YAML.Proofs.PropsAdjacent.kind]
  obtain ⟨_,_,_,_,_,hc,_⟩ := L4YAML.Proofs.PropsAdjacent.prop_step_facts h hp hv hk
  rcases hc with rfl | rfl
  · exact propertyRunFull_false_of_anchor_dispatch h
  · exact propertyRunFull_false_of_tag_dispatch h

/-- The actual scanner dispatch which emits a final property or alias passed
the corresponding guard in its preprocessed state. -/
lemma last_guards_of_step {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hpf : p.inFlow = true) :
    ∃ t, (vals q).getLast? = some t ∧
      (t.isNodeProperty = true → propertyRunFull p = false) ∧
      (∀ n, t = .alias n → lastTokenIsNodeProperty p = false) := by
  have hlevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hs : s.inFlow = true := by simpa [ScannerState.inFlow,hlevel] using hpf
  have ha := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hs)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have hadpeek : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hadfull : propertyRunFull (adOf p) = propertyRunFull p := by
    unfold propertyRunFull
    rw [hadtok,hadflow,hadline]
  have hadprop : lastTokenIsNodeProperty (adOf p) = lastTokenIsNodeProperty p := by
    unfold lastTokenIsNodeProperty lastTokenIsNodePropertyOnLine
    rw [hadtok,hadflow,hadline]
  obtain ⟨p',c',he,harms⟩ := step_arms hscan
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · exact (dispatchStructural_inFlow_no_success p q c hpf ha hstruct).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    refine ⟨t,by simp [ht],?_,?_⟩
    · intro hp
      rcases hm with hb | rfl
      · cases t <;> simp_all [isBracket,YamlToken.isNodeProperty]
      · cases hp
    · intro n hn; subst t; simp [isBracket] at hm
  · have hfa : (adOf p).inFlow = true := hadflow.trans hpf
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · unfold scanNextToken_dispatchBlockIndicators at hblock
      simp [hfa,pure,Except.pure] at hblock
    · have he := scanKey_inFlow_tokens hfa e
      exact ⟨.key,by simp [vals,toks,he],by simp [YamlToken.isNodeProperty],by simp⟩
    · exact ⟨.value,by simp [scanValue_vals _ _ e],by simp [YamlToken.isNodeProperty],by simp⟩
  · obtain ⟨t,ht,_⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    refine ⟨t,by simp [ht],?_,?_⟩
    · intro hp
      rw [←hadfull]
      exact content_prop_guard hcontent (hadpeek.trans (preprocess_peek_eq s p c hpre)) ht hp
    · intro n hn
      have hc := content_alias_char (n := n) hcontent (by simp [ht,hn])
      subst c
      rw [←hadprop]
      exact lastTokenIsNodeProperty_false_of_dispatch hcontent

lemma pre_new_plain {s p : ScannerState} {n : Nat} (h : Pre s p n)
    {i : Nat} (hlo : s.tokens.size ≤ i) (hi : i < p.tokens.size) :
    p.tokens[i]!.val = .placeholder ∨ p.tokens[i]!.val = .blockEnd := by
  obtain ⟨t,ht,hv,-⟩ := h.mid hlo hi
  rw [Array.getElem?_eq_getElem hi] at ht
  rw [getElem!_pos p.tokens i hi,Option.some.inj ht]
  exact hv.symm

lemma pre_property {s p : ScannerState} {n : Nat}
    (h : Pre s p n) (hs : PropertyRaw s.tokens) : PropertyRaw p.tokens := by
  constructor
  · intro i j hj hf hg hp hb
    by_cases hold : j < s.tokens.size
    · exact old_pair (pre_slots h) (pre_depth h) hs hold hf hg hp hb
    · obtain ⟨n,hn⟩ := hb
      rcases pre_new_plain h (by omega) hj with he | he <;> rw [he] at hn <;> cases hn
  · intro i j k hk hf hg hg' hp hp' hb
    by_cases hold : k < s.tokens.size
    · exact old_triple (pre_slots h) (pre_depth h) hs hold hf hg hg' hp hp' hb
    · rcases pre_new_plain h (by omega) hk with he | he <;> unfold PropAt at hb <;> rw [he] at hb <;> cases hb

open L4YAML.Tests.Guards.FlowFollowGate
open L4YAML.Proofs.FlowIndentStable

lemma preceding_property {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : s.directivesPresent = false)
    (hf : s.inFlow = true) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hslots : SlotTransport p.tokens q.tokens) (i : Nat) (hi : i < p.tokens.size)
    (hcomplete : (q.tokens[i]'(by obtain ⟨h,_⟩ := hslots; omega)).val.isNodeProperty = true)
    (hmid : ∀ k, i < k → k < p.tokens.size → (hk : k < q.tokens.size) → q.tokens[k].val = .placeholder) :
    ∃ t, lastRealTokenVal? s.tokens = some t ∧ t.isNodeProperty = true := by
  have hr := lastReal_of_prefix path hdp
  obtain ⟨hsize,hs⟩ := hslots
  have hqi : i < q.tokens.size := by omega
  have hpi : p.tokens[i].val.isNodeProperty = true := by
    rcases hs i hi with he | ⟨_,he | he⟩
    · rwa [he] at hcomplete
    · rw [he] at hcomplete; cases hcomplete
    · rw [he] at hcomplete; cases hcomplete
  have hpmid : ∀ k, i < k → (hk : k < p.tokens.size) → p.tokens[k].val = .placeholder := by
    intro k hk hpk
    have hn := hmid k hk hpk (by omega)
    rcases hs k hpk with he | ⟨ho,_⟩
    · rwa [he] at hn
    · exact ho
  rcases preprocess_tokens_of_inFlow hf hpre with he | ⟨t,ht,he⟩
  · have hreal : i = s.tokens.size - 1 := by
      have hil : i < s.tokens.size := by rwa [←he]
      by_cases hn : i = s.tokens.size-1
      · exact hn
      · have him : i < s.tokens.size-1 := by omega
        have hj : s.tokens.size-1 < p.tokens.size := by rw [he]; omega
        have hh := hpmid _ him hj
        have hval : p.tokens[s.tokens.size-1]!.val = .placeholder := by rwa [getElem!_pos p.tokens _ hj]
        rw [he] at hval
        exact (hr.2 hval).elim
    refine ⟨s.tokens[s.tokens.size-1]!.val,hr.lastRealTokenVal,?_⟩
    have hb : p.tokens[i]!.val.isNodeProperty = true := by rwa [getElem!_pos p.tokens i hi]
    rwa [he,hreal] at hb
  · have his : i < s.tokens.size := by
      by_cases hlt : i < s.tokens.size
      · exact hlt
      · have hsz : i < ((s.tokens.push t).push t).size := by rwa [←he]
        have hic : i = s.tokens.size ∨ i = s.tokens.size+1 := by simp only [Array.size_push] at hsz; omega
        have hph : p.tokens[i]!.val = .placeholder := by
          rw [he]
          rcases hic with rfl | rfl
          · rw [push_getElem!_below _ (by simp [Array.size_push]),push_getElem!_top]; exact ht
          · have e : s.tokens.size+1 = (s.tokens.push t).size := by simp
            rw [e,push_getElem!_top]; exact ht
        rw [getElem!_pos p.tokens i hi] at hph
        rw [hph] at hpi; cases hpi
    have hsiz : s.tokens.size < p.tokens.size := by rw [he]; simp [Array.size_push]; omega
    have hreal : i = s.tokens.size-1 := by
      by_cases hn : i = s.tokens.size-1
      · exact hn
      · have him : i < s.tokens.size-1 := by omega
        have hj : s.tokens.size-1 < p.tokens.size := by omega
        have hh := hpmid _ him hj
        have hval : p.tokens[s.tokens.size-1]!.val = .placeholder := by rwa [getElem!_pos p.tokens _ hj]
        rw [he,push_getElem!_below _ (by simp; omega),push_getElem!_below _ (by omega)] at hval
        exact (hr.2 hval).elim
    refine ⟨s.tokens[s.tokens.size-1]!.val,hr.lastRealTokenVal,?_⟩
    have hb : p.tokens[i]!.val.isNodeProperty = true := by rwa [getElem!_pos p.tokens i hi]
    rw [he,push_getElem!_below _ (by simp; omega),push_getElem!_below _ his,hreal] at hb
    exact hb


lemma disp_property {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (ha : PropertyRaw p.tokens) : PropertyRaw q.tokens := by
  have hslots := disp_slots hD hk
  have hdep := disp_depth hD hk
  have append (j : Nat) (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
      (hf : 0 < flowNesting q.tokens j) :
      j = p.tokens.size ∧ p.inFlow = true ∧ s.directivesPresent = false ∧
      (q.tokens[j].val.isNodeProperty = true → propertyRunFull p = false) ∧
      (∀ n, q.tokens[j].val = .alias n → lastTokenIsNodeProperty p = false) := by
    obtain ⟨hdp,hsize⟩ := actual_positive_append path hpre hscan hD hk hfn j hlo hj hf
    have hpf := flow_of_single_append hD hk hfn hsize j hlo hj hf
    obtain ⟨t,ht,hprop,halias⟩ := last_guards_of_step path hpre hscan hpf
    have hlast : (vals q).getLast? = some q.tokens[j].val := by
      unfold vals toks
      rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
        show q.tokens.size-1 = j by omega,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
      rfl
    rw [hlast] at ht
    have he := Option.some.inj ht
    rw [←he] at hprop halias
    exact ⟨by omega,hpf,hdp,hprop,halias⟩
  constructor
  · intro i j hj hf hg hp hb
    by_cases hold : j < p.tokens.size
    · exact old_pair hslots hdep ha hold hf hg hp hb
    · obtain ⟨hjp,hpf,hdp,_,hguard⟩ := append j (by omega) hj hf
      obtain ⟨n,hn⟩ := hb
      rw [getElem!_pos q.tokens j hj] at hn
      have hfalse := hguard n hn
      have hsf : s.inFlow = true := by
        have he := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
        simpa [ScannerState.inFlow,he] using hpf
      have hi : i < p.tokens.size := by have := hg.1; omega
      have hqi : i < q.tokens.size := by omega
      have hp' : q.tokens[i].val.isNodeProperty = true := by
        unfold PropAt at hp
        rwa [getElem!_pos q.tokens i hqi] at hp
      obtain ⟨t,ht,hpt⟩ := preceding_property path hdp hsf hpre hslots i hi hp'
        (fun k hk1 hk2 hq => by
          have hv := hg.2 k hk1 (by omega)
          rwa [getElem!_pos q.tokens k hq] at hv)
      have hind := preprocess_indents_of_inFlow hsf hpre
      have hreal := lastReal_of_prefix path hdp
      have hlast := preprocess_lastRealTokenVal_of_indents_eq hind hreal hpre
      unfold lastTokenIsNodeProperty at hfalse
      rw [hlast,ht,hpf] at hfalse
      simp [hpt] at hfalse
  · intro i j k hk hf hg hg' hp hp' hb
    by_cases hold : k < p.tokens.size
    · exact old_triple hslots hdep ha hold hf hg hg' hp hp' hb
    · obtain ⟨hkp,hpf,_,hguard,_⟩ := append k (by omega) hk hf
      have hb' : q.tokens[k].val.isNodeProperty = true := by
        unfold PropAt at hb
        rwa [getElem!_pos q.tokens k hk] at hb
      have hfalse := hguard hb'
      have h1 := hg.1
      have h2 := hg'.1
      have hfull := runFull_of_pair hpf (gap_old hslots (by omega) hg)
        (by rw [←hkp]; exact gap_old hslots (by omega) hg')
        (prop_old hslots (by omega) hp) (prop_old hslots (by omega) hp')
      rw [hfull] at hfalse
      cases hfalse

lemma property_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hf : PropertyRaw s.tokens)
    (h : scanNextToken s = .ok (some q)) : PropertyRaw q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  have hPfollow := pre_property hP hf
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have fin : Disp p q → PropertyRaw q.tokens := fun hD =>
    disp_property path hpre h hD hkaP hfnP hPfollow
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : L4YAML.Proofs.FlowSync.FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := L4YAML.Proofs.FlowSync.FlowSync_preprocess s p c hpre hsync
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  rcases harm with hstruct | hflow | hblock | ⟨hstruct,hcontent⟩
  · rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [L4YAML.Tests.Guards.TopKeyTransport.stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow, hfl] using hnf) hpre
      exact fin (disp_docStart (docStart_line hcp hat hnic) hst)
    · exact fin (disp_docEnd he)
    · exact fin (disp_directive hd)
  · exact fin (disp_ad (disp_flow hflow))
  · refine fin (disp_ad ?_)
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact fin (disp_ad (disp_content hcontent))


open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.TypedFlowClosure
lemma property_seed (input : String) : PropertyRaw (scanSeed input).tokens := by
  have hs : PropertyRaw ((ScannerState.mk' input).emit .streamStart).tokens := by
    constructor
    · intro i j hj hf hg
      have := hg.1
      simp [ScannerState.emit,ScannerState.mk'] at hj
      omega
    · intro i j k hk hf hg hg'
      have := hg.1
      have := hg'.1
      simp [ScannerState.emit,ScannerState.mk'] at hk
      omega
  unfold scanSeed
  split
  · rw [consumeBOM_preserves_tokens]
    exact hs
  · exact hs

lemma property_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    PropertyRaw s.tokens := by
  induction path with
  | seed => exact property_seed input
  | step prev h ih => exact property_step prev ih h

lemma property_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) :
    PropertyRaw ts := by
  have hmatch := scan_FlowBracketsMatched input ts h
  have hb := top_raw h
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hf := property_of_prefix path
  have hsz : s.tokens.size ≤ ts.size := by
    have hlen := congrArg List.length he
    simp at hlen
    omega
  have hpre : ∀ j (hj : j < s.tokens.size), (ts[j]'(by omega)).val = s.tokens[j].val := by
    intro j hj
    have e : ts.toList[j]'(by simpa using (show j < ts.size by omega)) = s.tokens.toList[j]'(by simpa using hj) := by
      grind only [List.getElem_append_left]
    exact congrArg Positioned.val e
  have hslots : SlotTransport s.tokens ts := ⟨hsz,fun j hj => .inl (hpre j hj)⟩
  have hdep : DepthKept s.tokens ts := ⟨hsz,fun j hj d => by rw [hpre j hj]⟩
  have hnew : ∀ j, s.tokens.size ≤ j → (hj : j < ts.size) → isBracket ts[j].val = false := by
    intro j hleft hj
    have hm : ts[j] ∈ E := by
      have hmem := List.getElem_mem (l := E) (n := j-s.tokens.size) (by
        have hlen := congrArg List.length he; simp at hlen; omega)
      have heq : ts[j] = E[j-s.tokens.size]'(by
        have hlen := congrArg List.length he; simp at hlen; omega) := by
        change ts.toList[j]'(by simpa using hj) = _
        have hleft' : s.tokens.toList.length ≤ j := by simpa using hleft
        have e : ts.toList[j]? = E[j-s.tokens.size]? := by
          rw [he,List.getElem?_append_right hleft']
          rfl
        have hj' : j < ts.toList.length := by simpa using hj
        have hr : j-s.tokens.size < E.length := by
          have hlen := congrArg List.length he; simp at hlen; omega
        rw [List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hr] at e
        exact Option.some.inj e
      rwa [heq]
    rcases hE _ hm with hh | hh <;> rw [hh] <;> rfl
  have noFlow (j : Nat) (hlo : s.tokens.size ≤ j) : flowNesting ts j = flowNesting s.tokens s.tokens.size := by
    apply extend_depth hdep j hlo
    intro k hk1 _ hk3
    have hk := hnew k hk1 hk3
    cases heq : ts[k].val <;> simp_all [isBracket]
  have hz : flowNesting s.tokens s.tokens.size = 0 := by
    rw [←noFlow ts.size hsz]
    exact hmatch
  constructor
  · intro i j hj hflow hg hp hb
    by_cases hold : j < s.tokens.size
    · exact old_pair hslots hdep hf hold hflow hg hp hb
    · have hzero := noFlow j (by omega)
      omega
  · intro i j k hk hflow hg hg' hp hp' hb
    by_cases hold : k < s.tokens.size
    · exact old_triple hslots hdep hf hold hflow hg hg' hp hp' hb
    · have hzero := noFlow k (by omega)
      omega


def keep (p : PT) : Bool := p.val != .placeholder

def FilterSite (raw : Array PT) (i j : Nat) : Prop :=
  j < raw.size ∧
  (raw.filter keep)[i]! = raw[j]! ∧
  keep (raw[j]!) = true ∧ i = countBefore raw.toList keep j ∧
  flowNesting (raw.filter keep) i = flowNesting raw j

lemma filter_site (raw : Array PT) (i : Nat) (hi : i < (raw.filter keep).size) :
    ∃ j, FilterSite raw i j := by
  have hil : i < (raw.toList.filter keep).length := by
    rwa [←Array.toList_filter,show (raw.filter keep).toList.length = (raw.filter keep).size from rfl]
  obtain ⟨j,hjl,he,hp,ct⟩ := list_filter_origIdx raw.toList keep i hil
  have hj : j < raw.size := by simpa using hjl
  have hval : (raw.filter keep)[i]! = raw[j]! := by
    rw [getElem!_pos (raw.filter keep) i hi,getElem!_pos raw j hj]
    change (raw.filter keep).toList[i]'(by rwa [Array.toList_filter]) = raw.toList[j]'hjl
    simp only [Array.toList_filter]; exact he
  have hkeep : keep (raw[j]!) = true := by rwa [getElem!_pos raw j hj]
  have hnest : flowNesting (raw.filter keep) i = flowNesting raw j := by
    unfold flowNesting
    rw [ct]
    exact (flowNesting_go_filter_equiv raw j (by omega) 0).symm
  exact ⟨j,hj,hval,hkeep,ct,hnest⟩

lemma filter_gap {raw : Array PT} {i j k : Nat}
    (h1 : FilterSite raw i j) (h2 : FilterSite raw (i+1) k) : Gap raw j k := by
  obtain ⟨hj,_,hp1,ct1,_⟩ := h1
  obtain ⟨hk,_,hp2,ct2,_⟩ := h2
  have hjl : j < raw.toList.length := by simpa using hj
  have hkl : k < raw.toList.length := by simpa using hk
  have hp1' : keep (raw.toList[j]) = true := by
    rw [getElem!_pos raw j hj] at hp1
    exact hp1
  have hjk : j < k := by
    by_cases hh : j < k
    · exact hh
    · have hm := count_mono raw.toList keep (show k ≤ j by omega)
      omega
  refine ⟨hjk,?_⟩
  intro r hr1 hr2
  have hrr : r < raw.size := by omega
  rw [getElem!_pos raw r hrr]
  by_cases he : raw[r].val = .placeholder
  · exact he
  · have hrl : r < raw.toList.length := by simpa using hrr
    have hpr : keep (raw.toList[r]) = true := by simp [keep,he]
    have hstep1 := count_succ_true raw.toList keep j hjl hp1'
    have hstep2 := count_succ_true raw.toList keep r hrl hpr
    have hm1 := count_mono raw.toList keep (show j+1 ≤ r by omega)
    have hm2 := count_mono raw.toList keep (show r+1 ≤ k by omega)
    omega

lemma filter_no_pair {raw : Array PT} (h : PropertyRaw raw) (i : Nat)
    (hi : i+1 < (raw.filter keep).size) (hf : 0 < flowNesting (raw.filter keep) (i+1))
    (hp : PropAt (raw.filter keep) i) (ha : AliasAt (raw.filter keep) (i+1)) : False := by
  obtain ⟨j,hj⟩ := filter_site raw i (by omega)
  obtain ⟨k,hk⟩ := filter_site raw (i+1) hi
  have hg := filter_gap hj hk
  have hdepth := hk.2.2.2.2
  unfold PropAt at hp
  rw [hj.2.1] at hp
  unfold AliasAt at ha
  rw [hk.2.1] at ha
  exact h.1 j k hk.1 (by omega) hg hp ha

lemma filter_no_triple {raw : Array PT} (h : PropertyRaw raw) (i : Nat)
    (hi : i+2 < (raw.filter keep).size) (hf : 0 < flowNesting (raw.filter keep) (i+2))
    (hp : PropAt (raw.filter keep) i) (hp' : PropAt (raw.filter keep) (i+1))
    (ha : PropAt (raw.filter keep) (i+2)) : False := by
  obtain ⟨j,hj⟩ := filter_site raw i (by omega)
  obtain ⟨k,hk⟩ := filter_site raw (i+1) (by omega)
  obtain ⟨m,hm⟩ := filter_site raw (i+2) hi
  have hg := filter_gap hj hk
  have hg' := filter_gap hk hm
  have hdepth := hm.2.2.2.2
  unfold PropAt at hp hp' ha
  rw [hj.2.1] at hp
  rw [hk.2.1] at hp'
  rw [hm.2.1] at ha
  exact h.2 j k m hm.1 (by omega) hg hg' hp hp' ha

lemma scan_no_pair {input : String} {ts : Array PT} (h : scanFiltered input = .ok ts) (i : Nat)
    (hi : i+1 < ts.size) (hf : 0 < flowNesting ts (i+1))
    (hp : PropAt ts i) (ha : AliasAt ts (i+1)) : False := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hr
    cases h
    exact filter_no_pair (property_raw hr) i hi hf hp ha
  · cases h

lemma scan_no_triple {input : String} {ts : Array PT} (h : scanFiltered input = .ok ts) (i : Nat)
    (hi : i+2 < ts.size) (hf : 0 < flowNesting ts (i+2))
    (hp : PropAt ts i) (hp' : PropAt ts (i+1)) (ha : PropAt ts (i+2)) : False := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hr
    cases h
    exact filter_no_triple (property_raw hr) i hi hf hp hp' ha
  · cases h

open L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.ParserFloor

lemma prop_of_peek {ts : Array PT} {p : ParseState} (ht : p.tokens = ts)
    (hp : isProp p.peek? = true) :
    p.pos < ts.size ∧ PropAt ts p.pos ∧
    flowNesting ts p.advance.pos = flowNesting ts p.pos := by
  cases hv : p.peek? with
  | none => simp [isProp,hv] at hp
  | some t =>
    have hi := pos_lt_of_peek hv
    have hi' : p.pos < ts.size := by rwa [←ht]
    have hprop : t.isNodeProperty = true := by simpa [isProp,hv] using hp
    have hn : neutral t = true := by cases t <;> simp_all [neutral,YamlToken.isNodeProperty]
    have hc := Span.advance_neutral hv hn
    have hval := peek_val hv
    refine ⟨hi',?_,?_⟩
    · unfold PropAt
      rw [←ht,getElem!_pos p.tokens p.pos hi,hval]
      exact hprop
    · have he := hc.2.2.1
      rwa [ht] at he

lemma property_safe {input : String} {ts : Array PT}
    (h : scanFiltered input = .ok ts) : PropertySafe ts := by
  intro p ht hf hp
  obtain ⟨hi,ha,hd⟩ := prop_of_peek ht hp
  have hpa : p.advance.tokens = ts := ht
  have hfa : 0 < flowNesting ts p.advance.pos := by rwa [hd]
  constructor
  · intro n hn
    have hi2 := pos_lt_of_peek hn
    have hi2' : p.pos+1 < ts.size := by
      rw [hpa] at hi2
      exact hi2
    have hfv : 0 < flowNesting ts (p.pos+1) := hfa
    have hb : AliasAt ts (p.pos+1) := by
      refine ⟨n,?_⟩
      rw [←hpa]
      change p.advance.tokens[p.advance.pos]!.val = .alias n
      rw [getElem!_pos p.advance.tokens p.advance.pos hi2]
      exact peek_val hn
    exact scan_no_pair h p.pos hi2' hfv ha hb
  · intro h2
    obtain ⟨hi2,hb,hd2⟩ := prop_of_peek hpa h2
    have hpa2 : p.advance.advance.tokens = ts := ht
    cases h3 : isProp p.advance.advance.peek? with
    | false => rfl
    | true =>
      obtain ⟨hi3,hc,_⟩ := prop_of_peek hpa2 h3
      have hfc : 0 < flowNesting ts (p.pos+2) := by
        change 0 < flowNesting ts p.advance.advance.pos
        rwa [hd2]
      exact (scan_no_triple h p.pos hi3 hfc ha hb hc).elim

/-- All successful actual flow-node parses return at a scanner delimiter. -/
lemma node_delimiter {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNode p fuel = .ok (val,q)) :
    ∃ t, q.peek? = some t ∧ Delim t :=
  node_delimiter_of_propertySafe hs (property_safe hs) ht hf h


end L4YAML.Tests.Guards.FlowPropertyTransport
