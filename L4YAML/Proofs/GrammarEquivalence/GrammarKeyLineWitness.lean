module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPhaseFlowAccept

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
namespace L4YAML.Tests.Guards.GrammarKeyLineWitness

/-- The exact physical line count is preserved through a grammar span
which contains neither spelling of a line break. -/
lemma lineBreaks_append_noBreak (pre mid : List Char)
    (h : mid.all (fun ch => !isLineBreakBool ch) = true) :
    lineBreaks (pre ++ mid) = lineBreaks pre := by
  induction mid using chars_snoc_induction with
  | h0 => simp
  | hs l a ih =>
    have h' := (List.all_eq_true.mp h)
    have hl : l.all (fun ch => !isLineBreakBool ch) = true :=
      List.all_eq_true.mpr (fun c hc => h' c (List.mem_append.mpr (Or.inl hc)))
    have ha := h' a (by simp)
    have hb : isLineBreakBool a = false := by simpa using ha
    have hne : a ≠ '\r' ∧ a ≠ '\n' := by
      constructor <;> intro he <;> subst a <;> cases hb
    rw [←List.append_assoc,lineBreaks_snoc,ih hl]
    simp [hne.1,hne.2]

/-- The grammar's KeyOneLine is precisely the native implicit-sequence
line guard when the reservation's source position is known and the colon
lands at its following source suffix. No assertion about other token lines. -/
lemma keyLine_of_oneLine {s : ScannerState} {keyStart landing : SurfPos}
    (hk : KeyAt s.input s.simpleKey keyStart)
    (hc : ScannerSurfCorr s landing)
    (hord : landing.chars.length ≤ keyStart.chars.length)
    (hline : KeyOneLine keyStart landing) : s.simpleKey.pos.line = s.line := by
  obtain ⟨pre,hpre,hkl,_⟩ := hk
  obtain ⟨pre_c,hpc,_⟩ := hc.input_prefix
  have hcl := (hc.line_col pre_c hpc).2.2.2.1
  rw [hpre] at hpc
  rcases List.append_eq_append_iff.mp hpc with ⟨mid,hm1,hm2⟩ | ⟨mid,hm1,hm2⟩
  · have ht : keyStart.chars.take (keyStart.chars.length-landing.chars.length) = mid := by
      rw [hm2]; simp
    unfold KeyOneLine at hline
    rw [ht] at hline
    have he := lineBreaks_append_noBreak pre mid hline
    rw [←hm1] at he
    omega
  · have hm : mid = [] := by
      have hlen := congrArg List.length hm2
      simp at hlen
      apply List.length_eq_zero_iff.mp
      omega
    subst mid
    simp at hm1
    rw [hm1] at hkl
    omega

/-- Preparing a fresh implicit entry actually saves its key at the landing
position. This is the forward origin producer; it does not assume a
successful content or colon dispatch. -/
lemma fresh_prepared_keyAt {s p : ScannerState} {c : Char} {landing : SurfPos}
    (hf : s.inFlow = true) (ha : s.simpleKeyAllowed = true)
    (he : s.explicitKeyLine = none)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p landing) :
    p.simpleKey.possible = true ∧ p.explicitKeyLine = none ∧ KeyAt p.input p.simpleKey landing := by
  have hpos : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hpos hp
  have hwa := (L4YAML.Proofs.EntryBoundaryLayout.skipToContent_preserves_simpleKeyAllowed_inFlow _ _ hpos hw).trans ha
  have hwe := (L4YAML.Proofs.ExplicitKeyCoupling.skipToContent_preserves_explicitKeyLine _ _ hw).trans he
  have hline : p.simpleKey.pos.line = p.line := by
    rw [hp']
    unfold saveSimpleKey
    rw [hwe,ite_eq_right (by simp),ite_eq_left hwa]
    rfl
  have hposs : p.simpleKey.possible = true := by
    rw [hp']
    unfold saveSimpleKey
    rw [hwe,ite_eq_right (by simp),ite_eq_left hwa]
  have hep : p.explicitKeyLine = none := by
    rw [hp',L4YAML.Proofs.ExplicitKeyCoupling.saveSimpleKey_preserves_explicitKeyLine,hwe]
  obtain ⟨pre,hpre,_⟩ := hc.input_prefix
  have hh := hc.line_col pre hpre
  exact ⟨hposs,hep,pre,hpre,hh.2.2.2.1.symm.trans hline.symm,hh.2.2.2.2.1⟩

/-- An empty implicit key's grammar origin is the colon itself; the native
fresh reservation therefore satisfies the line condition immediately. -/
lemma fresh_empty_key_line {s p : ScannerState} {landing : SurfPos}
    (hf : s.inFlow = true) (ha : s.simpleKeyAllowed = true)
    (he : s.explicitKeyLine = none)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : ScannerSurfCorr p landing) : p.simpleKey.pos.line = p.line := by
  have hk := (fresh_prepared_keyAt hf ha he hp hc).2.2
  exact keyLine_of_oneLine hk hc (Nat.le_refl _) (by simp [KeyOneLine])

end L4YAML.Tests.Guards.GrammarKeyLineWitness

namespace L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.ScannerCorrectness

/-- An origin is recorded only when an implicit sequence key is being
certified. While held, it is exactly the actual scanner key, not a
recomputed line guess. -/
def PreparedOrigin (s : ScannerState) (o : Option SurfPos) : Prop :=
  ∀ sp, o = some sp →
    s.simpleKey.possible = true ∧ s.explicitKeyLine = none ∧ KeyAt s.input s.simpleKey sp

def HeldOrigin (s : ScannerState) (o : Option SurfPos) : Prop :=
  ∀ sp, o = some sp → KeyLive s sp

lemma PreparedOrigin.none (s : ScannerState) : PreparedOrigin s none := by
  intro sp h; cases h

lemma HeldOrigin.none (s : ScannerState) : HeldOrigin s none := by
  intro sp h; cases h

lemma held_prepared_keyAt {s p : ScannerState} {c : Char} {sp : SurfPos}
    (hf : s.inFlow = true) (hk : KeyLive s sp)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    PreparedOrigin p (some sp) := by
  intro sp' he
  cases he
  obtain ⟨hek,hposs,ha,hat⟩ := hk
  have hpos : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hpos hp
  have hwa := (L4YAML.Proofs.EntryBoundaryLayout.skipToContent_preserves_simpleKeyAllowed_inFlow _ _ hpos hw).trans ha
  have hwk := skipToContent_preserves_simpleKey _ _ hw
  have hsave := L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed hwa
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hk' : p.simpleKey = s.simpleKey := by rw [hp',hsave,hwk]
  have hep := L4YAML.Proofs.ExplicitKeyCoupling.preprocess_explicitKeyLine_none _ _ _ hp hek
  exact ⟨by rwa [hk'],hep,by rwa [hin,hk']⟩

lemma fresh_prepared_origin {s p : ScannerState} {c : Char} {sp : SurfPos}
    (hf : s.inFlow = true) (ha : s.simpleKeyAllowed = true)
    (he : s.explicitKeyLine = none)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p sp) : PreparedOrigin p (some sp) := by
  intro sp' he'
  cases he'
  exact fresh_prepared_keyAt hf ha he hp hc

/-- Held origins ride all content arms (including both properties); the
two actual key fields which matter are preserved and new saves are disabled. -/
lemma content_origin {s t : ScannerState} {c : Char} {land : SurfPos} {o : Option SurfPos}
    (ho : PreparedOrigin s o) (hf : s.inFlow = true)
    (hc : ScannerSurfCorr s land)
    (hd : scanNextToken_dispatchContent s c = .ok t) :
    HeldOrigin t o := by
  intro sp hsp
  obtain ⟨hposs,hek,hat⟩ := ho sp hsp
  by_cases ha : c = '&'
  · subst c
    obtain ⟨hk,hal⟩ := dispatchContent_anchor_simpleKey hd
    exact ⟨(L4YAML.Proofs.ExplicitKeyCoupling.dispatchContent_preserves_explicitKeyLine _ _ _ hd).trans hek,
      hk ▸ hposs,hal,by rw [dispatchContent_input hc hd,hk]; exact hat⟩
  by_cases hb : c = '!'
  · subst c
    obtain ⟨hk,hal⟩ := dispatchContent_tag_simpleKey hd
    exact ⟨(L4YAML.Proofs.ExplicitKeyCoupling.dispatchContent_preserves_explicitKeyLine _ _ _ hd).trans hek,
      hk ▸ hposs,hal,by rw [dispatchContent_input hc hd,hk]; exact hat⟩
  have hnot : c ≠ '|' ∧ c ≠ '>' := by
    constructor <;> intro he <;> subst c <;> simp [scanNextToken_dispatchContent,hf,bind,Except.bind] at hd
  exact keyLive_of_dispatch hc ⟨hek,hposs,hat⟩ hd ha hb hnot.1 hnot.2

lemma park_origin_seq {s : ScannerState} {kp : Array (Option SurfPos)} {o : Option SurfPos}
    (h : KpSound s kp) (ho : PreparedOrigin s o) :
    KpSound (scanFlowSequenceStart s) (kp.push o) := by
  apply h.push (scanFlowSequenceStart_stack_pushed s) (scanFlowSequenceStart_ek_pushed s)
  · exact (by simp [scanFlowSequenceStart,advance_input,ScannerState.emit])
  · intro sp hp; exact ho sp hp

lemma park_origin_map {s : ScannerState} {kp : Array (Option SurfPos)} {o : Option SurfPos}
    (h : KpSound s kp) (ho : PreparedOrigin s o) :
    KpSound (scanFlowMappingStart s) (kp.push o) := by
  apply h.push (scanFlowMappingStart_stack_pushed s) (scanFlowMappingStart_ek_pushed s)
  · exact (by simp [scanFlowMappingStart,advance_input,ScannerState.emit])
  · intro sp hp; exact ho sp hp

lemma restore_origin_seq {s : ScannerState} {kp : Array (Option SurfPos)} {o : Option SurfPos}
    (h : KpSound s (kp.push o)) :
    KpSound (scanFlowSequenceEnd s) kp ∧ HeldOrigin (scanFlowSequenceEnd s) o := by
  apply h.pop (scanFlowSequenceEnd_stack_popped s) (scanFlowSequenceEnd_ekstack_popped s)
    ((by simp [scanFlowSequenceEnd,advance_input,ScannerState.emit])) (scanFlowSequenceEnd_simpleKey_restored s)
    (scanFlowSequenceEnd_ek_restored s) rfl

lemma restore_origin_map {s : ScannerState} {kp : Array (Option SurfPos)} {o : Option SurfPos}
    (h : KpSound s (kp.push o)) :
    KpSound (scanFlowMappingEnd s) kp ∧ HeldOrigin (scanFlowMappingEnd s) o := by
  apply h.pop (scanFlowMappingEnd_stack_popped s) (scanFlowMappingEnd_ekstack_popped s)
    ((by simp [scanFlowMappingEnd,advance_input,ScannerState.emit])) (scanFlowMappingEnd_simpleKey_restored s)
    (scanFlowMappingEnd_ek_restored s) rfl

end L4YAML.Tests.Guards.GrammarKeyLineWitness
