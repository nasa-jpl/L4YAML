module
public import L4YAML.Proofs.GrammarEquivalence.GrammarAlignedEntryPhase
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockKeyParkedStep

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.FlowSync L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.StreamShield

/-- Dual of StreamAccum.ParkSlot for an open strictly above the active indent.
No assumption on the preceding property run is needed. -/
structure ClearOpen (sc0 s : ScannerState) (d : Nat) : Prop extends ParkCore sc0 s d where
  openCol : sc0.indents.any
    (fun e => e.column == (s.tokens[sc0.tokens.size]!.pos.col : Int)) = false

lemma ClearOpen.pushOpen {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : ClearOpen sc0 s d) (htok : s'.tokens = s.tokens.push p)
    (hop : p.val.isFlowOpen = true) (hind : s'.indents = s.indents) :
    ClearOpen sc0 s' (d + 1) :=
  ⟨h.toParkCore.pushOpen htok hop hind, by
    rw [htok, push_getElem!_below _ h.toParkCore.size_lt]; exact h.openCol⟩

/-- A flow CLOSE pops one nest off it. -/
lemma ClearOpen.pushClose {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : ClearOpen sc0 s (d + 1)) (htok : s'.tokens = s.tokens.push p)
    (hcl : p.val.isFlowClose = true) (hind : s'.indents = s.indents) :
    ClearOpen sc0 s' d :=
  ⟨h.toParkCore.pushClose htok hcl hind, by
    rw [htok, push_getElem!_below _ h.toParkCore.size_lt]; exact h.openCol⟩
lemma ClearOpen.congr {sc0 s s' : ScannerState} {d : Nat} (h : ClearOpen sc0 s d)
    (htok : s'.tokens = s.tokens) (hind : s'.indents = s.indents) :
    ClearOpen sc0 s' d :=
  ⟨h.toParkCore.congr htok hind, by rw [htok]; exact h.openCol⟩

/-- A step that writes ONE token that is neither bracket carries it. -/
lemma ClearOpen.pushInert {sc0 s s' : ScannerState} {d : Nat} {p : Positioned YamlToken}
    (h : ClearOpen sc0 s d) (htok : s'.tokens = s.tokens.push p)
    (ho : p.val.isFlowOpen = false) (hc : p.val.isFlowClose = false)
    (hind : s'.indents = s.indents) : ClearOpen sc0 s' d :=
  ⟨h.toParkCore.pushInert htok ho hc hind, by
    rw [htok, push_getElem!_below _ h.toParkCore.size_lt]; exact h.openCol⟩

/-- **The REWRITE, for the carrier**: the resolved slot sits strictly above the
    base open, so the bracket the payload names reads back unchanged. -/
lemma ClearOpen.rewriteKey {sc0 s s' : ScannerState} {d : Nat} {v q : Positioned YamlToken}
    (h : ClearOpen sc0 s d) (hfl : KeyFloor s.tokens sc0.tokens.size s.simpleKey)
    (hposs : s.simpleKey.possible = true)
    (htok : s'.tokens = (s.tokens.setIfInBounds (s.simpleKey.tokenIndex + 1) v).push q)
    (hv : v.val.isFlowOpen = false) (hv' : v.val.isFlowClose = false)
    (hq : q.val.isFlowOpen = false) (hq' : q.val.isFlowClose = false)
    (hind : s'.indents = s.indents) : ClearOpen sc0 s' d :=
  ⟨h.toParkCore.rewriteKey hfl hposs htok hv hv' hq hq' hind, by
    obtain ⟨hlt, -, -, -⟩ := hfl hposs
    have hsz := h.toParkCore.size_lt
    rw [htok, push_getElem!_below _ (by simpa using hsz),
        setIfInBounds_getElem!_ne (by omega)]
    exact h.openCol⟩

def Shield (s : ScannerState) (d : Nat) : Prop := ∃ base, ClearOpen base s d ∧ ParkFloor base s d

lemma Shield.transport {s t : ScannerState} {d e : Nat} (h : Shield s d)
    (f : ∀ sc, ClearOpen sc s d → ParkFloor sc s d → ClearOpen sc t e ∧ ParkFloor sc t e) :
    Shield t e := by
  obtain ⟨b,hp,hf⟩ := h
  exact ⟨b,f b hp hf⟩

lemma Shield.congr {s s' : ScannerState} {d : Nat}
    (h : Shield s d) (htok : s'.tokens = s.tokens) (hind : s'.indents = s.indents)
    (hsk : s'.simpleKey = s.simpleKey) (hsks : s'.simpleKeyStack = s.simpleKeyStack) :
    Shield s' d :=
  h.transport (fun _ ha hf => ⟨ha.congr htok hind,
    hf.step (Nat.le_of_eq (by rw [htok])) (fun j _ h1 h2 => by rw [htok]; exact ⟨h1, h2⟩) hsks
      (Or.inl ⟨by rw [hsk], by rw [hsk]⟩)⟩)

lemma Shield.pushInert {s s' : ScannerState} {d : Nat}
    {p : Positioned YamlToken} (h : Shield s d)
    (htok : s'.tokens = s.tokens.push p)
    (ho : p.val.isFlowOpen = false) (hc : p.val.isFlowClose = false)
    (hind : s'.indents = s.indents)
    (hsks : s'.simpleKeyStack = s.simpleKeyStack)
    (hpend : (s'.simpleKey.possible = s.simpleKey.possible ∧
        s'.simpleKey.tokenIndex = s.simpleKey.tokenIndex) ∨ s'.simpleKey.possible = false) :
    Shield s' d :=
  h.transport (fun _ ha hf => ⟨ha.pushInert htok ho hc hind,
    hf.step (by rw [htok]; simp) (fun j hj h1 h2 => by
      rw [htok, push_getElem!_below j hj]; exact ⟨h1, h2⟩) hsks hpend⟩)

lemma Shield.pushOpen {s s' : ScannerState} {d : Nat}
    {p : Positioned YamlToken} (h : Shield s d)
    (htok : s'.tokens = s.tokens.push p) (hop : p.val.isFlowOpen = true)
    (hind : s'.indents = s.indents)
    (hsks : s'.simpleKeyStack = s.simpleKeyStack.push s.simpleKey)
    (hposs : s'.simpleKey.possible = false) :
    Shield s' (d + 1) :=
  h.transport (fun _ ha hf => ⟨ha.pushOpen htok hop hind, hf.pushOpen htok hsks hposs⟩)

lemma Shield.pushClose {s s' : ScannerState} {d : Nat}
    {p : Positioned YamlToken} (h : Shield s (d + 1))
    (htok : s'.tokens = s.tokens.push p) (hcl : p.val.isFlowClose = true)
    (hind : s'.indents = s.indents)
    (hsks : s'.simpleKeyStack = s.simpleKeyStack.pop)
    (hsk : s'.simpleKey = s.simpleKeyStack.back?.getD {}) :
    Shield s' d :=
  h.transport (fun _ ha hf => ⟨ha.pushClose htok hcl hind, hf.pushClose htok hsks hsk⟩)

lemma Shield.preprocess {sc s_prep : ScannerState}
    {c : Char} {d : Nat} (h : Shield sc d) (h_flow : sc.inFlow = true)
    (hpre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    Shield s_prep d := by
  have hfl : 0 < sc.flowLevel := by
    unfold ScannerState.inFlow at h_flow; simpa using h_flow
  have hind := FlowIndentStable.preprocess_indents_of_inFlow h_flow hpre
  have hsks := ScannerCorrectness.preprocess_preserves_simpleKeyStack sc s_prep c hpre
  rcases preprocess_floor_cases hfl hpre with ⟨htok, hsk⟩ | ⟨p, hph, htok, hidx⟩
  · exact h.congr htok hind hsk hsks
  · have ho : p.val.isFlowOpen = false := by rw [hph]; rfl
    have hc : p.val.isFlowClose = false := by rw [hph]; rfl
    refine h.transport (fun _ ha hf => ⟨?_, ?_⟩)
    · exact (ha.pushInert (s' := { sc with tokens := sc.tokens.push p }) rfl ho hc rfl).pushInert
        htok ho hc hind
    · exact hf.save ha.size_lt ho hc htok hsks hidx

lemma Shield.seqStart {s : ScannerState} {d : Nat}
    (h : Shield s d) : Shield (scanFlowSequenceStart s) (d + 1) :=
  h.pushOpen (scanFlowSequenceStart_tokens s) rfl
    (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents s)
    (ScannerCorrectness.scanFlowSequenceStart_stack_pushed s)
    (ScannerCorrectness.scanFlowSequenceStart_simpleKey_cleared s)

lemma Shield.mapStart {s : ScannerState} {d : Nat}
    (h : Shield s d) : Shield (scanFlowMappingStart s) (d + 1) :=
  h.pushOpen (scanFlowMappingStart_tokens s) rfl
    (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents s)
    (ScannerCorrectness.scanFlowMappingStart_stack_pushed s)
    (ScannerCorrectness.scanFlowMappingStart_simpleKey_cleared s)

lemma Shield.seqEnd {s : ScannerState} {d : Nat}
    (h : Shield s (d + 1)) : Shield (scanFlowSequenceEnd s) d :=
  h.pushClose (scanFlowSequenceEnd_tokens s) rfl
    (L4YAML.Proofs.EmitterScannability.scanFlowSequenceEnd_preserves_indents s)
    (ScannerCorrectness.scanFlowSequenceEnd_stack_popped s)
    (ScannerCorrectness.scanFlowSequenceEnd_simpleKey_restored s)

lemma Shield.mapEnd {s : ScannerState} {d : Nat}
    (h : Shield s (d + 1)) : Shield (scanFlowMappingEnd s) d :=
  h.pushClose (scanFlowMappingEnd_tokens s) rfl
    (L4YAML.Proofs.EmitterScannability.scanFlowMappingEnd_preserves_indents s)
    (ScannerCorrectness.scanFlowMappingEnd_stack_popped s)
    (ScannerCorrectness.scanFlowMappingEnd_simpleKey_restored s)

lemma Shield.content {s s' : ScannerState}
    {c : Char} {d : Nat} (h : Shield s d) (h_flow : s.inFlow = true)
    (hstep : scanNextToken_dispatchContent s c = .ok s') :
    Shield s' d := by
  obtain ⟨tk, htk, htok⟩ := dispatchContent_tokens_push_node hstep
  have hnb : tk.isFlowOpen = false ∧ tk.isFlowClose = false := by
    rcases htk with h1 | h1 <;> cases tk <;>
      simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty,
                YamlToken.isFlowOpen, YamlToken.isFlowClose]
  exact h.pushInert htok hnb.1 hnb.2
    (L4YAML.Proofs.FlowIndentStable.dispatchContent_preserves_indents h_flow hstep)
    (ScannerCorrectness.dispatchContent_preserves_simpleKeyStack s c s' hstep)
    (dispatchContent_pending_cases hstep)

lemma Shield.flowKey {s s' : ScannerState} {d : Nat}
    (h : Shield s d) (h_flow : s.inFlow = true) (hstep : scanKey s = .ok s') :
    Shield s' d :=
  h.pushInert (scanKey_inFlow_tokens h_flow hstep) rfl rfl
    (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow h_flow hstep)
    (ScannerCorrectness.scanKey_preserves_simpleKeyStack s s' hstep)
    (Or.inr (ScannerCorrectness.scanKey_clears_simpleKey s s' hstep))

lemma Shield.flowEntry {s s' : ScannerState} {d : Nat}
    (h : Shield s d) (hstep : scanFlowEntry s = .ok s') :
    Shield s' d :=
  h.pushInert (StreamAccum.scanFlowEntry_tokens hstep) rfl rfl
    (L4YAML.Proofs.FlowIndentStable.scanFlowEntry_preserves_indents hstep)
    (ScannerCorrectness.scanFlowEntry_preserves_simpleKeyStack s s' hstep)
    (Or.inr (ScannerCorrectness.scanFlowEntry_clears_simpleKey s s' hstep))

lemma Shield.flowValue {s s' : ScannerState} {d : Nat}
    (h : Shield s d) (h_flow : s.inFlow = true) (hstep : scanValue s = .ok s') :
    Shield s' d := by
  have hind := L4YAML.Proofs.FlowIndentStable.scanValue_indents_of_inFlow h_flow hstep
  have hsks := (scanValue_inFlow_facts h_flow hstep).2.2.2.2.1
  have hposs := (scanValue_inFlow_facts h_flow hstep).2.2.2.1
  rcases scanValue_inFlow_tokens_shape h_flow hstep with ⟨q, hq, htok⟩ | ⟨hp, v, q, hv, hq, htok⟩
  · exact h.pushInert htok (by rw [hq]; rfl) (by rw [hq]; rfl) hind hsks (Or.inr hposs)
  · refine h.transport (fun _ ha hf => ⟨?_, ?_⟩)
    · exact ha.rewriteKey hf.pending hp htok (by rw [hv]; rfl) (by rw [hv]; rfl)
        (by rw [hq]; rfl) (by rw [hq]; rfl) hind
    · exact hf.rewriteKey htok (by rw [hv]; rfl) (by rw [hv]; rfl) hsks hposs


lemma ClearOpen.closed {base s t : ScannerState} {p : Positioned YamlToken}
    (h : ClearOpen base s 0) (htok : t.tokens=s.tokens.push p)
    (hind : t.indents=s.indents) (hflow : t.inFlow=false)
    (hlast : prevRealIdx? t.tokens t.tokens.size=some s.tokens.size) :
    underIndentedFlowValuePos? t=none := by
  obtain ⟨S,hheld⟩ := h.held
  have pre : ∀ j, j<s.tokens.size → t.tokens[j]! = s.tokens[j]! := by
    intro j hj
    rw [htok,push_getElem!_below j hj]
  have hop : flowOpenIdx? t.tokens s.tokens.size=some base.tokens.size := hheld.flowOpenIdx? pre
  have hcol : t.indents.any (fun e => e.column == (t.tokens[base.tokens.size]!.pos.col : Int))=false := by
    rw [hind,h.ind,pre base.tokens.size h.toParkCore.size_lt]; exact h.openCol
  simp [underIndentedFlowValuePos?,hflow,hlast,hop,hcol]

open L4YAML.Tests.Guards.GrammarBlockKeyParkedStep L4YAML.Tests.Guards.GrammarAlignedEntryPhase
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe

abbrev Protected (s : ScannerState) := Shield s (s.flowLevel-1)

lemma protected_step {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (hf : s.inFlow=true) (ht : 0<t.flowLevel) (h : Protected s)
    (hs : scanNextToken s=.ok (some t)) : Protected t := by
  unfold Protected at *
  have prep : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
      Shield (adOf p) (s.flowLevel-1) ∧ (adOf p).inFlow=true ∧ (adOf p).flowLevel=s.flowLevel := by
    intro p c hp
    rw [adOf_flow_prep path hf hp]
    exact ⟨h.preprocess hf hp, by unfold ScannerState.inFlow; rwa [FlowSync.preprocess_preserves_flowLevel _ _ _ hp],
      FlowSync.preprocess_preserves_flowLevel _ _ _ hp⟩
  cases recipe_of_success hs with
  | structural hp hg hd =>
    rename_i p c
    have hv := (prep p c hp).2.1
    have had := adOf_flow_prep path hf hp
    rw [had] at hv
    have ha : p.allowDirectives=false := by
      cases he : p.allowDirectives
      · rfl
      · have hh := congrArg ScannerState.allowDirectives had
        simp [adOf,he] at hh
    simp only [scanNextToken_dispatchStructural,hv,Bool.true_and,bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | simp_all [scanDirective]
  | indicator hp _ _ _ _ hd =>
    obtain ⟨hh,hf',hl⟩ := prep _ _ hp
    rw [dispatchBlockIndicators_preserves_flowLevel _ _ _ hd,hl]
    simp only [scanNextToken_dispatchBlockIndicators,hf',Bool.not_true,Bool.and_false,
      Bool.false_and,Bool.false_eq_true,ite_false,bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals try contradiction
    all_goals simp only [Except.ok.injEq,Option.some.injEq] at hd; subst_vars
    all_goals first | contradiction | exact hh.flowKey hf' (by assumption) | exact hh.flowValue hf' (by assumption)
  | content hp _ _ _ _ _ _ hd =>
    obtain ⟨hh,hf',hl⟩ := prep _ _ hp
    rw [dispatchContent_preserves_flowLevel _ _ _ hd,hl]
    exact hh.content hf' hd
  | flow hp _ _ _ hd =>
    obtain ⟨hh,hf',hl⟩ := prep _ _ hp
    have hz : 0<s.flowLevel := by simpa [ScannerState.inFlow] using hf
    rcases native_flow_cases hd with rfl|rfl|rfl|rfl|hentry
    · rw [ScannerContracts.scanFlowSequenceStart_flowLevel,hl,show s.flowLevel+1-1=s.flowLevel-1+1 by omega]
      exact hh.seqStart
    · rw [ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos _ (by omega),hl] at ht ⊢
      rw [show s.flowLevel-1=s.flowLevel-1-1+1 by omega] at hh
      exact hh.seqEnd
    · rw [ScannerContracts.scanFlowMappingStart_flowLevel,hl,show s.flowLevel+1-1=s.flowLevel-1+1 by omega]
      exact hh.mapStart
    · rw [ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos _ (by omega),hl] at ht ⊢
      rw [show s.flowLevel-1=s.flowLevel-1-1+1 by omega] at hh
      exact hh.mapEnd
    · rw [scanFlowEntry_preserves_flowLevel _ _ hentry,hl]
      exact hh.flowEntry hentry

lemma protected_close {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (hf : 0<s.flowLevel) (hz : t.flowLevel=0) (h : Protected s)
    (hs : scanNextToken s=.ok (some t)) : underIndentedFlowValuePos? t=none := by
  obtain ⟨p,c,hp,h1,hend⟩ := actual_outer_close hs hf hz
  have hsfl : s.inFlow=true := by simp [ScannerState.inFlow,hf]
  have hpfl := FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have hf' : t.inFlow=false := by simp [ScannerState.inFlow,hz]
  unfold Protected at h
  rw [show s.flowLevel-1=0 by omega] at h
  obtain ⟨_,ha,_⟩ := h.preprocess hsfl hp
  rw [adOf_flow_prep path hsfl hp] at hend
  rcases hend with rfl|rfl
  · apply ha.closed (scanFlowSequenceEnd_tokens _) (EmitterScannability.scanFlowSequenceEnd_preserves_indents _) hf'
    rw [scanFlowSequenceEnd_tokens,Array.size_push,prevRealIdx?_push_top (by simp)]
  · apply ha.closed (scanFlowMappingEnd_tokens _) (EmitterScannability.scanFlowMappingEnd_preserves_indents _) hf'
    rw [scanFlowMappingEnd_tokens,Array.size_push,prevRealIdx?_push_top (by simp)]

lemma protect_open {s t : ScannerState} {p : Positioned YamlToken}
    (htok : t.tokens=s.tokens.push p) (ho : p.val.isFlowOpen=true)
    (hind : t.indents=s.indents) (hf : s.inFlow=false)
    (hcol : s.indents.any (fun e => e.column == (p.pos.col : Int))=false)
    (hk : t.simpleKey.possible=false) (hl : t.flowLevel=1) : Protected t := by
  unfold Protected
  rw [hl]
  refine ⟨s,⟨ParkCore.ofOpen htok ho hind hf,?_⟩,KeyFloor.cleared hk,?_⟩
  · rw [htok,push_getElem!_top]; exact hcol
  · intro j h1 h2; omega

lemma start {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hz : s.flowLevel=0)
    (hc : c='[' ∨ c='{') (hi : p.currentIndent < (p.col:Int)) : Protected t := by
  have hm := IndentStackMono.preprocess_mono hp (bundle_of_prefix path).mono
  have hcol := no_open_level_right_of_top hm hi
  have hz' : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hz]
  have hf : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hz']
  have ha : (adOf p).indents.any (fun e => e.column == ((adOf p).currentPos.col : Int))=false := by
    unfold adOf; split <;> exact hcol
  obtain ⟨_,_,_,hor⟩ := GrammarLicensedDispatch.actual_outer_open hp hs hz hc
  rcases hor with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact protect_open (scanFlowSequenceStart_tokens _) rfl
      (EmitterScannability.scanFlowSequenceStart_preserves_indents _) hf ha
      (scanFlowSequenceStart_simpleKey_cleared _) (by rw [ScannerContracts.scanFlowSequenceStart_flowLevel,hz'])
  · exact protect_open (scanFlowMappingStart_tokens _) rfl
      (EmitterScannability.scanFlowMappingStart_preserves_indents _) hf ha
      (scanFlowMappingStart_simpleKey_cleared _) (by rw [ScannerContracts.scanFlowMappingStart_flowLevel,hz'])

end L4YAML.Tests.Guards.StreamShield
