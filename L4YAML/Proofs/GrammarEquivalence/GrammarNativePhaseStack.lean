module
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeEntryMark

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarNativeEntryMark
namespace L4YAML.Tests.Guards.GrammarNativePhaseStack

/-- The native active entry bit and each nested suspended reservation have
exactly the same index as their grammar frame. The bottom bit is a sentinel;
a block key is not a flow entry. -/
structure Sync (s : ScannerState) (ps : List Bool) (mark : Bool) : Prop where
  length : ps.length = s.flowLevel+1
  base : ps[s.flowLevel]? = some false
  active : s.inFlow = true → ps.head? = some mark
  parked : ∀ j (hj : j < s.simpleKeyStack.size), 0 < j → j < s.flowLevel →
    ps[s.flowLevel-j]? = some (keyMark s.tokens (s.simpleKeyStack[j]?.getD {}))


lemma Sync.same {s t : ScannerState} {ps : List Bool} {a b : Bool}
    (h : Sync s ps a) (hl : t.flowLevel = s.flowLevel)
    (hs : t.simpleKeyStack = s.simpleKeyStack) (hm : a = b)
    (hk : ∀ key, keyMark t.tokens key = keyMark s.tokens key) : Sync t ps b := by
  refine ⟨by rw [hl]; exact h.length,by rw [hl]; exact h.base,?_,?_⟩
  · intro hf
    have hf' : s.inFlow = true := by simpa [ScannerState.inFlow,hl] using hf
    rw [←hm]
    exact h.active hf'
  · intro j hj hpos hlt
    simp only [hl] at hlt ⊢
    rw [hk]
    simpa [hs] using h.parked j (hs ▸ hj) hpos hlt

lemma Sync.reset {s t : ScannerState} {p : Bool} {ps : List Bool} {a b : Bool}
    (h : Sync s (p::ps) a) (hl : t.flowLevel = s.flowLevel) (hf : t.inFlow = true)
    (hs : t.simpleKeyStack = s.simpleKeyStack)
    (hk : ∀ j (hj : j < s.simpleKeyStack.size),
      keyMark t.tokens (s.simpleKeyStack[j]?.getD {}) = keyMark s.tokens (s.simpleKeyStack[j]?.getD {})) :
    Sync t (b::ps) b := by
  have hpos : 0 < t.flowLevel := by simpa [ScannerState.inFlow] using hf
  refine ⟨by simpa [hl] using h.length,?_,fun _ => rfl,?_⟩
  · rw [hl]
    have he : s.flowLevel = (s.flowLevel-1)+1 := by omega
    rw [he]
    have hb := h.base
    rw [he] at hb
    exact hb
  · intro j hj hpositive hlt
    have hslt : j < s.flowLevel := by omega
    have hj' : j < s.simpleKeyStack.size := by rwa [←hs]
    have he : t.flowLevel-j = (s.flowLevel-j-1)+1 := by omega
    rw [he,hs,hk j hj']
    have hp := h.parked j hj' hpositive hslt
    rw [show s.flowLevel-j = (s.flowLevel-j-1)+1 by omega] at hp
    exact hp

lemma Sync.push {s t : ScannerState} {ps : List Bool} {m : Bool}
    (h : Sync s ps m) (hl : t.flowLevel = s.flowLevel+1)
    (hs : t.simpleKeyStack = s.simpleKeyStack.push s.simpleKey)
    (hsize : s.simpleKeyStack.size = s.flowLevel)
    (hm : m = keyMark s.tokens s.simpleKey)
    (hk : ∀ key, keyMark t.tokens key = keyMark s.tokens key) :
    Sync t (false::ps) false := by
  refine ⟨by simp [hl,h.length],?_,fun _ => rfl,?_⟩
  · rw [hl]
    exact h.base
  · intro j hj hpos hlt
    have he : t.flowLevel-j = (s.flowLevel-j)+1 := by omega
    rw [he,hk]
    by_cases hj' : j < s.flowLevel
    · have hsj : j < s.simpleKeyStack.size := by omega
      have heq : (t.simpleKeyStack[j]?.getD {}) = (s.simpleKeyStack[j]?.getD {}) := by
        rw [hs]
        rw [Array.getElem?_push,ite_eq_right (by omega)]
      rw [heq]
      exact h.parked j hsj hpos hj'
    · have hjEq : j = s.flowLevel := by omega
      have heq : (t.simpleKeyStack[j]?.getD {}) = s.simpleKey := by
        rw [hs]
        rw [Array.getElem?_push,ite_eq_left (by omega)]; rfl
      rw [heq,hjEq,Nat.sub_self,←hm]
      simpa [List.head?_eq_getElem?] using h.active (by simpa [ScannerState.inFlow] using (show 0 < s.flowLevel by omega))

lemma Sync.pop {s t : ScannerState} {p : Bool} {ps : List Bool} {m : Bool}
    (h : Sync s (p::ps) m) (hpos : 0 < s.flowLevel)
    (hl : t.flowLevel = s.flowLevel-1)
    (hs : t.simpleKeyStack = s.simpleKeyStack.pop)
    (hsize : s.simpleKeyStack.size = s.flowLevel)
    (hm : t.simpleKey = s.simpleKeyStack.back?.getD {})
    (hk : ∀ key, keyMark t.tokens key = keyMark s.tokens key) :
    Sync t ps (keyMark t.tokens t.simpleKey) := by
  refine ⟨?_,?_,?_,?_⟩
  · have he := h.length
    simp at he
    omega
  · have he : s.flowLevel = t.flowLevel+1 := by omega
    have hb := h.base
    rw [he] at hb
    exact hb
  · intro hf
    have ht : 0 < t.flowLevel := by simpa [ScannerState.inFlow] using hf
    have hi : s.flowLevel-1 < s.simpleKeyStack.size := by omega
    have hp := h.parked (s.flowLevel-1) hi (by omega) (by omega)
    have he : s.flowLevel-(s.flowLevel-1) = 1 := by omega
    rw [he] at hp
    have heq : t.simpleKey = (s.simpleKeyStack[s.flowLevel-1]?.getD {}) := by
      rw [hm,Array.back?_eq_getElem?,hsize]
    rw [heq,hk]
    simpa [List.head?_eq_getElem?] using hp
  · intro j hj hpositive hlt
    have hj' : j < s.simpleKeyStack.size := by omega
    have heq : (t.simpleKeyStack[j]?.getD {}) = (s.simpleKeyStack[j]?.getD {}) := by
      rw [hs,Array.getElem?_pop,ite_eq_left (by omega)]
    rw [heq,hk]
    have hp := h.parked j hj' hpositive (by omega)
    have he : s.flowLevel-j = (t.flowLevel-j)+1 := by omega
    rw [he] at hp
    exact hp

end L4YAML.Tests.Guards.GrammarNativePhaseStack

namespace L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Proofs.FlowSync

lemma Sync.zero {s : ScannerState} {m : Bool} (h : s.flowLevel = 0) :
    Sync s [false] m := by
  refine ⟨by simp [h],by simp [h],?_,?_⟩
  · simp [ScannerState.inFlow,h]
  · intros; omega

lemma Sync.zero_list {s : ScannerState} {ps : List Bool} {m : Bool}
    (h : Sync s ps m) (hz : s.flowLevel = 0) : ps = [false] := by
  have hl := h.length
  cases ps with
  | nil => simp [hz] at hl
  | cons p ps =>
    have he : ps = [] := by simp [hz] at hl; exact hl
    subst ps
    have hb := h.base
    simpa [hz] using hb

lemma preprocess_keyMarks {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    ∀ k, keyMark p.tokens k = keyMark s.tokens k := by
  intro k
  have hpos : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hpos hp
  have hwt := skipToContent_preserves_tokens s w hw
  rcases saveSimpleKey_cases w with ⟨ht,_⟩ | ⟨ht,_,_,_⟩
  · rw [hp',ht,hwt]
  · rw [hp',ht,hwt]
    unfold keyMark
    rw [valueAt_append_placeholders rfl rfl]

lemma prep_sync {i : String} {s p : ScannerState} {c : Char} {ps : List Bool}
    (path : ScanPrefix i s) (h : Sync s ps (activeMark s))
    (hr : s.inFlow = true → L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    Sync p ps (keyMark p.tokens p.simpleKey) := by
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  by_cases hf : s.inFlow = true
  · exact h.same hl (preprocess_preserves_simpleKeyStack _ _ _ hp)
      (prepared_mark_of_active path hf (hr hf) hp).symm (preprocess_keyMarks hf hp)
  · have hz : s.flowLevel = 0 := by simp [ScannerState.inFlow] at hf; omega
    have he := h.zero_list hz
    rw [he]
    exact Sync.zero (hl.trans hz)

lemma marks_push_nonvalue (s : ScannerState) (t : Positioned YamlToken) (hn : t.val ≠ .value) :
    ∀ key, keyMark (s.tokens.push t) key = keyMark s.tokens key := by
  intro key
  simp only [keyMark]
  rw [valueAt_push_nonvalue hn]

lemma push_mark (s : ScannerState) (t : Positioned YamlToken) :
    valueAt (s.tokens.push t) ((s.tokens.push t).size-1) = (t.val == .value) := by
  unfold valueAt
  simp [Array.getElem?_push]

lemma seq_open_mark (s : ScannerState) : activeMark (scanFlowSequenceStart s) = false := by
  have h1 : (scanFlowSequenceStart s).simpleKeyAllowed = true := rfl
  have h2 : (scanFlowSequenceStart s).explicitKeyLine = none := rfl
  simp only [activeMark,h1,h2,Option.isSome_none,Bool.not_false,Bool.and_self,ite_true]
  rw [scanFlowSequenceStart_tokens,push_mark]
  rfl

lemma map_open_mark (s : ScannerState) : activeMark (scanFlowMappingStart s) = false := by
  have h1 : (scanFlowMappingStart s).simpleKeyAllowed = true := rfl
  have h2 : (scanFlowMappingStart s).explicitKeyLine = none := rfl
  simp only [activeMark,h1,h2,Option.isSome_none,Bool.not_false,Bool.and_self,ite_true]
  rw [scanFlowMappingStart_tokens,push_mark]
  rfl

lemma seq_open_sync {s : ScannerState} {ps : List Bool}
    (h : Sync s ps (keyMark s.tokens s.simpleKey)) (hsize : s.simpleKeyStack.size = s.flowLevel) :
    Sync (scanFlowSequenceStart s) (false::ps) (activeMark (scanFlowSequenceStart s)) := by
  rw [seq_open_mark]
  apply Sync.push h (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel s)
    (scanFlowSequenceStart_stack_pushed s) hsize rfl
  intro k
  rw [scanFlowSequenceStart_tokens]
  exact marks_push_nonvalue s _ (by simp) k

lemma map_open_sync {s : ScannerState} {ps : List Bool}
    (h : Sync s ps (keyMark s.tokens s.simpleKey)) (hsize : s.simpleKeyStack.size = s.flowLevel) :
    Sync (scanFlowMappingStart s) (false::ps) (activeMark (scanFlowMappingStart s)) := by
  rw [map_open_mark]
  apply Sync.push h (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel s)
    (scanFlowMappingStart_stack_pushed s) hsize rfl
  intro k
  rw [scanFlowMappingStart_tokens]
  exact marks_push_nonvalue s _ (by simp) k

lemma seq_close_sync {s : ScannerState} {p : Bool} {ps : List Bool}
    (h : Sync s (p::ps) (keyMark s.tokens s.simpleKey))
    (hpos : 0 < s.flowLevel) (hsize : s.simpleKeyStack.size = s.flowLevel) :
    Sync (scanFlowSequenceEnd s) ps (activeMark (scanFlowSequenceEnd s)) := by
  have he : activeMark (scanFlowSequenceEnd s) =
      keyMark (scanFlowSequenceEnd s).tokens (scanFlowSequenceEnd s).simpleKey := by
    have hh : (scanFlowSequenceEnd s).simpleKeyAllowed = false := rfl
    simp [activeMark,hh]
  rw [he]
  apply h.pop hpos (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos s hpos)
    (scanFlowSequenceEnd_stack_popped s) hsize (scanFlowSequenceEnd_simpleKey_restored s)
  intro k
  rw [scanFlowSequenceEnd_tokens]
  exact marks_push_nonvalue s _ (by simp) k

lemma map_close_sync {s : ScannerState} {p : Bool} {ps : List Bool}
    (h : Sync s (p::ps) (keyMark s.tokens s.simpleKey))
    (hpos : 0 < s.flowLevel) (hsize : s.simpleKeyStack.size = s.flowLevel) :
    Sync (scanFlowMappingEnd s) ps (activeMark (scanFlowMappingEnd s)) := by
  have he : activeMark (scanFlowMappingEnd s) =
      keyMark (scanFlowMappingEnd s).tokens (scanFlowMappingEnd s).simpleKey := by
    have hh : (scanFlowMappingEnd s).simpleKeyAllowed = false := rfl
    simp [activeMark,hh]
  rw [he]
  apply h.pop hpos (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos s hpos)
    (scanFlowMappingEnd_stack_popped s) hsize (scanFlowMappingEnd_simpleKey_restored s)
  intro k
  rw [scanFlowMappingEnd_tokens]
  exact marks_push_nonvalue s _ (by simp) k

lemma comma_mark {s t : ScannerState} (h : scanFlowEntry s = .ok t) :
    activeMark t = false := by
  have hfields : t.simpleKeyAllowed = true ∧ t.explicitKeyLine = none := by
    unfold scanFlowEntry at h
    simp only [bind,Except.bind] at h
    repeat' split at h
    all_goals first | contradiction | (cases h; exact ⟨rfl,rfl⟩)
  simp only [activeMark,hfields.1,hfields.2,Option.isSome_none,Bool.not_false,Bool.and_self,ite_true]
  rw [L4YAML.Proofs.StreamAccum.scanFlowEntry_tokens h,push_mark]
  rfl

lemma comma_sync {s t : ScannerState} {p : Bool} {ps : List Bool}
    (h : Sync s (p::ps) (keyMark s.tokens s.simpleKey)) (hf : s.inFlow = true)
    (hc : scanFlowEntry s = .ok t) :
    Sync t (false::ps) (activeMark t) := by
  rw [comma_mark hc]
  have hl := scanFlowEntry_preserves_flowLevel _ _ hc
  have hf' : t.inFlow = true := by simpa [ScannerState.inFlow,hl] using hf
  apply h.reset hl hf' (scanFlowEntry_preserves_simpleKeyStack _ _ hc)
  intro j _
  rw [L4YAML.Proofs.StreamAccum.scanFlowEntry_tokens hc]
  exact marks_push_nonvalue s _ (by simp) _

lemma flow_question_sync {s t : ScannerState} {ps : List Bool}
    (h : Sync s ps (keyMark s.tokens s.simpleKey)) (hf : s.inFlow = true)
    (hm : keyMark s.tokens s.simpleKey = false) (hc : scanKey s = .ok t) :
    Sync t ps (activeMark t) := by
  have hmark : activeMark t = false := by
    rw [scanKey_inFlow_eq hf hc]
    rfl
  rw [hmark]
  apply h.same (scanKey_preserves_flowLevel _ _ hc) (scanKey_preserves_simpleKeyStack _ _ hc) hm
  intro k
  rw [scanKey_inFlow_tokens hf hc]
  exact marks_push_nonvalue s _ (by simp) k

end L4YAML.Tests.Guards.GrammarNativePhaseStack

namespace L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.GrammarRoleIndicators

/-- Content changes only the payload/position and disables new reservation.
The old reservation's entry phase survives every actual flow content arm. -/
lemma flow_content_sync {s t : ScannerState} {c : Char} {ps : List Bool}
    (h : Sync s ps (keyMark s.tokens s.simpleKey)) (hf : s.inFlow = true)
    (hc : scanNextToken_dispatchContent s c = .ok t) :
    Sync t ps (activeMark t) := by
  obtain ⟨tk,htk,htoks⟩ := dispatchContent_tokens_push_node hc
  have hnon : tk ≠ .value := by intro he; subst tk; simp [YamlToken.isNodeBody,YamlToken.isNodeProperty] at htk
  have hm : ∀ k, keyMark t.tokens k = keyMark s.tokens k := by
    intro k
    rw [htoks]
    exact marks_push_nonvalue s _ hnon k
  have hk : t.simpleKey.possible = s.simpleKey.possible ∧
      t.simpleKey.tokenIndex = s.simpleKey.tokenIndex ∧ t.simpleKeyAllowed = false := by
    by_cases ha : c = '&'
    · subst c
      have hh := dispatchContent_anchor_simpleKey hc
      exact ⟨congrArg SimpleKeyState.possible hh.1,congrArg SimpleKeyState.tokenIndex hh.1,hh.2⟩
    by_cases hb : c = '!'
    · subst c
      have hh := dispatchContent_tag_simpleKey hc
      exact ⟨congrArg SimpleKeyState.possible hh.1,congrArg SimpleKeyState.tokenIndex hh.1,hh.2⟩
    have hnot : c ≠ '|' ∧ c ≠ '>' := by
      constructor <;> intro he <;> subst c <;> simp [scanNextToken_dispatchContent,hf,bind,Except.bind] at hc
    obtain ⟨⟨h1,h2,_⟩,h3⟩ := dispatchContent_value_key_facts hc ha hb hnot.1 hnot.2
    exact ⟨h1,h2,h3⟩
  have hmark : activeMark t = keyMark s.tokens s.simpleKey := by
    simp only [activeMark,hk.2.2,Bool.false_and,Bool.false_eq_true,ite_false,hm]
    simp [keyMark,hk.1,hk.2.1]
  rw [hmark]
  exact h.same (dispatchContent_preserves_flowLevel _ _ _ hc)
    (dispatchContent_preserves_simpleKeyStack _ _ _ hc) rfl hm

lemma valueAt_set_key {ts : Array (Positioned YamlToken)} {i j : Nat} {t : Positioned YamlToken}
    (hi : i < ts.size) (hold : ts[i].val = .placeholder) (hnew : t.val = .key) :
    valueAt (ts.setIfInBounds i t) j = valueAt ts j := by
  by_cases he : j = i
  · subst j
    unfold valueAt
    rw [Array.getElem?_setIfInBounds_self_of_lt hi,Array.getElem?_eq_getElem hi]
    simp [hold,hnew]; decide
  · unfold valueAt
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm he)]

lemma flow_prepare_marks {s : ScannerState} (hf : s.inFlow = true)
    (h : AllKeysPlaceholderInv s) :
    (scanValuePrepare s).tokens.size = s.tokens.size ∧
      ∀ j, valueAt (scanValuePrepare s).tokens j = valueAt s.tokens j := by
  unfold scanValuePrepare
  rw [show (!s.inFlow) = false from by rw [hf]; rfl]
  simp only [Bool.false_eq_true, ite_false]
  split
  · rename_i hp
    refine ⟨by simp,?_⟩
    intro j
    have hs := h.1 hp
    exact valueAt_set_key hs.2.1 (hs.2.2.2 hs.2.1) rfl
  · split <;> exact ⟨rfl,fun _ => rfl⟩

lemma flow_value_sync {s t : ScannerState} {p : Bool} {ps : List Bool}
    (h : Sync s (p::ps) (keyMark s.tokens s.simpleKey)) (hf : s.inFlow = true)
    (hclear : scanValueClearKey s = s) (hslots : AllKeysPlaceholderInv s)
    (hc : scanValue s = .ok t) :
    Sync t (true::ps) (activeMark t) := by
  obtain ⟨htoks, hallowed, hek, _, hstack, hl, _, _⟩ := scanValue_inFlow_facts hf hc
  have hphase : activeMark t = true := by
    simp only [activeMark,hallowed,hek,Option.isSome_none,Bool.not_false,Bool.and_self,ite_true]
    rw [htoks]
    unfold valueAt
    simp
  rw [hphase]
  have hf' : t.inFlow = true := by simpa [ScannerState.inFlow,hl] using hf
  apply h.reset hl hf' hstack
  intro j hj
  let k := s.simpleKeyStack[j]?.getD {}
  change keyMark t.tokens k = keyMark s.tokens k
  cases hposs : k.possible
  · simp [keyMark,hposs]
  · have hget : k = s.simpleKeyStack[j] := by simp [k,Array.getElem?_eq_getElem hj]
    have hbound := (hslots.2.1 j hj (by rwa [←hget])).1
    rw [←hget] at hbound
    have hprep := flow_prepare_marks hf hslots
    rw [htoks,hclear]
    simp only [keyMark,hposs,Bool.true_and]
    rw [valueAt_push_before (by rw [hprep.1]; omega),hprep.2]

/-- Both native flow key-validation gates are now explicitly separated.
The false phase of the actual scanner pays the predecessor gate; only
the one-line witness for a sequence's implicit key remains. -/
lemma prepared_value_iff_one_line {i : String} {s p : ScannerState} {r q : L4YAML.Surface.SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr p q)
    (hl : L4YAML.Surface.GLit ':' q r)
    (hfollow : L4YAML.Tests.Guards.GrammarRoleTape.OrdinaryColonFollow r.chars ∨
      (L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens ∧ L4YAML.Tests.Guards.GrammarRoleNative.nativeRole s = .json))
    (hr : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens) (hphase : activeMark s = false) :
    scanValueValidate (scanValueClearKey p) = .ok () ↔
      (p.simpleKey.possible = true → p.isInFlowSequence = true →
       p.explicitKeyLine = none → p.simpleKey.pos.line = p.line) := by
  rw [prepared_value_iff_entry_ready path hf hp hc hl hfollow]
  constructor
  · exact And.left
  · intro hline
    refine ⟨hline,?_⟩
    intro hk _ t ht
    exact prepared_predecessor_not_value path hf hr hp hphase hk t ht

end L4YAML.Tests.Guards.GrammarNativePhaseStack
