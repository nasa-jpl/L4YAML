module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowGlued

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.ExplicitKeyCoupling
open L4YAML.Proofs.ScannerEkStack
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarFlowGlued
namespace L4YAML.Tests.Guards.GrammarLiveFlowKey

def Owned (s : ScannerState) : Prop :=
  s.simpleKey.possible = true ∨ s.explicitKeyLine.isSome = true

def Available (s : ScannerState) : Prop :=
  s.simpleKeyAllowed = true ∨ Owned s

lemma save_owned {s : ScannerState} (h : Available s) : Owned (saveSimpleKey s) := by
  unfold saveSimpleKey
  split
  · rename_i h
    exact .inr (by simpa using (show s.inFlow = true ∧ s.explicitKeyLine.isSome = true from by simpa using h).2)
  · split
    · exact .inl rfl
    · rename_i hn
      exact h.resolve_left (by simpa using hn)

lemma prep_owned {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (h : Available s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) : Owned p := by
  have hf' : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨w,hw,rfl⟩ := preprocess_inFlow_elim hf' hp
  apply save_owned
  rcases h with h | h | h
  · exact .inl (L4YAML.Proofs.FlowSync.skipToContent_simpleKeyAllowed_mono _ _ h hw)
  · exact .inr (.inl (by rw [skipToContent_preserves_simpleKey _ _ hw]; exact h))
  · exact .inr (.inr (by rw [L4YAML.Proofs.ExplicitKeyCoupling.skipToContent_preserves_explicitKeyLine _ _ hw]; exact h))


lemma prepared_glued {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hr : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (hj : L4YAML.Tests.Guards.GrammarRoleNative.nativeRole s = .json)
    (ha : Available s)
    (hp : scanNextToken_preprocess s = .ok (some (p,':'))) :
    isValueCandidate (adOf p) = true :=
  glued_candidate_ad path hf hr hj hp (prep_owned hf ha hp)

lemma content_key_kept {s t : ScannerState} {c : Char}
    (hf : s.inFlow = true) (h : scanNextToken_dispatchContent s c = .ok t) :
    t.simpleKey.possible = s.simpleKey.possible := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst_vars)
    | skip
  all_goals first
    | (have h := scanAnchorOrAlias_preserves_simpleKey s true _ (by assumption); exact congrArg SimpleKeyState.possible h)
    | (have h := scanAnchorOrAlias_preserves_simpleKey s false _ (by assumption); exact congrArg SimpleKeyState.possible h)
    | (have h := scanTag_preserves_simpleKey s _ (by assumption); exact congrArg SimpleKeyState.possible h)
    | (have h := scanDoubleQuoted_preserves_simpleKey s _ (by assumption); exact congrArg SimpleKeyState.possible h)
    | (have h := scanSingleQuoted_preserves_simpleKey s _ (by assumption); exact congrArg SimpleKeyState.possible h)
    | (have h := scanPlainScalar_preserves_simpleKey s _ (by assumption); exact congrArg SimpleKeyState.possible h)
    | (have h := scanDoubleQuoted_preserves_simpleKey s _ (by assumption); change s.simpleKey.possible = _; rw [← h]; assumption)
    | (have h := scanSingleQuoted_preserves_simpleKey s _ (by assumption); change s.simpleKey.possible = _; rw [← h]; assumption)
    | (simp_all)
  all_goals first
    | (have he := scanDoubleQuoted_preserves_simpleKey s _ (by assumption); rw [← he]; assumption)
    | (have he := scanSingleQuoted_preserves_simpleKey s _ (by assumption); rw [← he]; assumption)

lemma content_owned {s t : ScannerState} {c : Char}
    (hf : s.inFlow = true) (h : scanNextToken_dispatchContent s c = .ok t)
    (ho : Owned s) : Owned t := by
  unfold Owned at *
  rw [content_key_kept hf h, dispatchContent_preserves_explicitKeyLine _ _ _ h]
  exact ho

/-- Active readiness plus the ownership receipt parked at every positive
flow depth. The base slot belongs to block structure and is not constrained. -/
structure Live (s : ScannerState) : Prop where
  active : s.inFlow = true → Available s
  simpleSize : s.simpleKeyStack.size = s.flowLevel
  explicitSize : s.explicitKeyStack.size = s.flowLevel
  parked : ∀ j, 0 < j → j < s.flowLevel →
    (s.simpleKeyStack[j]?.getD {}).possible = true ∨
      (s.explicitKeyStack[j]?.getD (none,-1)).1.isSome = true

lemma live_same {s t : ScannerState} (h : Live s)
    (hl : t.flowLevel = s.flowLevel)
    (hs : t.simpleKeyStack = s.simpleKeyStack)
    (he : t.explicitKeyStack = s.explicitKeyStack)
    (ha : t.inFlow = true → Available t) : Live t := by
  refine ⟨ha,?_,?_,?_⟩
  · rw [hs,hl]; exact h.simpleSize
  · rw [he,hl]; exact h.explicitSize
  · rw [hs,he,hl]; exact h.parked

lemma live_push {s t : ScannerState} (h : Live s)
    (ho : s.inFlow = true → Owned s)
    (hl : t.flowLevel = s.flowLevel+1)
    (hs : t.simpleKeyStack = s.simpleKeyStack.push s.simpleKey)
    (he : t.explicitKeyStack = s.explicitKeyStack.push (s.explicitKeyLine,s.explicitKeyCol))
    (ha : t.simpleKeyAllowed = true) : Live t := by
  refine ⟨fun _ => .inl ha,?_,?_,?_⟩
  · simp [hs,hl,h.simpleSize]
  · simp [he,hl,h.explicitSize]
  · intro j hj hlt
    rw [hl] at hlt
    by_cases hj' : j < s.flowLevel
    · rw [hs,he,Array.getElem?_push_lt (by rw [h.simpleSize]; exact hj'),
        Array.getElem?_push_lt (by rw [h.explicitSize]; exact hj')]
      have hp := h.parked j hj hj'
      rw [Array.getElem?_eq_getElem (by rwa [h.simpleSize]), Array.getElem?_eq_getElem (by rwa [h.explicitSize])] at hp
      simpa using hp
    · have heq : j = s.flowLevel := by omega
      subst j
      have hf : s.inFlow = true := by simpa [ScannerState.inFlow] using hj
      rw [hs,he,← h.simpleSize,Array.getElem?_push_size,
        h.simpleSize,← h.explicitSize,Array.getElem?_push_size]
      simpa [Owned] using ho hf

lemma live_pop {s t : ScannerState} (h : Live s)
    (hl : t.flowLevel = s.flowLevel-1)
    (hs : t.simpleKeyStack = s.simpleKeyStack.pop)
    (he : t.explicitKeyStack = s.explicitKeyStack.pop)
    (hk : t.simpleKey = s.simpleKeyStack.back?.getD {})
    (hx : t.explicitKeyLine = (s.explicitKeyStack.back?.getD (none,-1)).1) :
    Live t := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hf
    have ht : 0 < t.flowLevel := by simpa [ScannerState.inFlow] using hf
    have hsz : 1 < s.flowLevel := by omega
    apply Or.inr
    unfold Owned
    rw [hk,hx,Array.back?_eq_getElem?,Array.back?_eq_getElem?,h.simpleSize,h.explicitSize]
    exact h.parked _ (by omega) (by omega)
  · simp [hs,hl,h.simpleSize]
  · simp [he,hl,h.explicitSize]
  · intro j hj hjl
    rw [hl] at hjl
    rw [hs,he,Array.getElem?_pop,Array.getElem?_pop,h.simpleSize,h.explicitSize,
      ite_eq_left (by omega),ite_eq_left (by omega)]
    exact h.parked j hj (by omega)

lemma live_flow_dispatch {s t : ScannerState} {c : Char}
    (h : Live s) (ho : s.inFlow = true → Owned s)
    (hd : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) : Live t := by
  replace hd := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hd
  simp only [bind,Except.bind,pure,Except.pure] at hd
  split at hd
  · have he := Option.some.inj (Except.ok.inj hd)
    subst t
    exact live_push h ho (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel s) (scanFlowSequenceStart_stack_pushed s) (scanFlowSequenceStart_ek_pushed s) rfl
  · split at hd
    · split at hd <;> try contradiction
      split at hd <;> try contradiction
      split at hd <;> try contradiction
      have he := Option.some.inj (Except.ok.inj hd)
      subst t
      have hl : (scanFlowSequenceEnd s).flowLevel = s.flowLevel-1 := by
        apply L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos
        simp_all; omega
      exact live_pop h hl (scanFlowSequenceEnd_stack_popped s) (scanFlowSequenceEnd_ekstack_popped s) (scanFlowSequenceEnd_simpleKey_restored s) (scanFlowSequenceEnd_ek_restored s)
    · split at hd
      · have he := Option.some.inj (Except.ok.inj hd)
        subst t
        exact live_push h ho (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel s) (scanFlowMappingStart_stack_pushed s) (scanFlowMappingStart_ek_pushed s) rfl
      · split at hd
        · split at hd <;> try contradiction
          split at hd <;> try contradiction
          split at hd <;> try contradiction
          have he := Option.some.inj (Except.ok.inj hd)
          subst t
          have hl : (scanFlowMappingEnd s).flowLevel = s.flowLevel-1 := by
            apply L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos
            simp_all; omega
          exact live_pop h hl (scanFlowMappingEnd_stack_popped s) (scanFlowMappingEnd_ekstack_popped s) (scanFlowMappingEnd_simpleKey_restored s) (scanFlowMappingEnd_ek_restored s)
        · split at hd
          · split at hd <;> try contradiction
            split at hd <;> try contradiction
            rename_i u hu
            have he := Option.some.inj (Except.ok.inj hd)
            subst t
            refine live_same h (scanFlowEntry_preserves_flowLevel _ _ hu)
              (scanFlowEntry_preserves_simpleKeyStack _ _ hu)
              (scanFlowEntry_preserves_explicitKeyStack _ _ hu) ?_
            intro _
            apply Or.inl
            unfold scanFlowEntry at hu
            simp only [bind,Except.bind] at hu
            repeat' split at hu
            all_goals first | contradiction | (cases hu; rfl)
          · cases hd

lemma live_prep {s p : ScannerState} {c : Char}
    (h : Live s) (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    Live p ∧ (p.inFlow = true → Owned p) := by
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have ho : p.inFlow = true → Owned p := by
    intro hf
    have hf' : s.inFlow = true := by simpa [ScannerState.inFlow,hl] using hf
    exact prep_owned hf' (h.active hf') hp
  exact ⟨live_same h hl (preprocess_preserves_simpleKeyStack _ _ _ hp)
    (preprocess_preserves_explicitKeyStack _ _ _ hp) (fun hf => .inr (ho hf)),ho⟩

lemma live_ad {p : ScannerState} (h : Live p) (ho : p.inFlow = true → Owned p) :
    Live (adOf p) ∧ ((adOf p).inFlow = true → Owned (adOf p)) := by
  unfold adOf
  split <;> exact ⟨live_same h rfl rfl rfl h.active,ho⟩

lemma live_block_dispatch {s t : ScannerState} {c : Char}
    (h : Live s) (hd : scanNextToken_dispatchBlockIndicators s c = .ok (some t)) : Live t := by
  refine live_same h (dispatchBlockIndicators_preserves_flowLevel _ _ _ hd)
    (dispatchBlockIndicators_preserves_simpleKeyStack _ _ _ hd)
    (dispatchBlockIndicators_preserves_explicitKeyStack _ _ _ hd) ?_
  intro _
  apply Or.inl
  rcases L4YAML.Proofs.StreamAccum.dispatchBlockIndicators_indicator_of_some hd with rfl | rfl | rfl
  · exact L4YAML.Proofs.PreprocessIndentStable.dispatchBlockEntry_simpleKeyAllowed hd
  · exact L4YAML.Proofs.PreprocessIndentStable.dispatchBlockKey_simpleKeyAllowed hd
  · exact L4YAML.Proofs.PreprocessIndentStable.dispatchBlockValue_simpleKeyAllowed hd

lemma live_content_dispatch {s t : ScannerState} {c : Char}
    (h : Live s) (ho : s.inFlow = true → Owned s)
    (hd : scanNextToken_dispatchContent s c = .ok t) : Live t := by
  have hl := dispatchContent_preserves_flowLevel _ _ _ hd
  refine live_same h hl (dispatchContent_preserves_simpleKeyStack _ _ _ hd)
    (dispatchContent_preserves_explicitKeyStack _ _ _ hd) ?_
  intro hf
  have hf' : s.inFlow = true := by simpa [ScannerState.inFlow,hl] using hf
  exact .inr (content_owned hf' hd (ho hf'))

/-- Every actual scanner prefix has a live key, an explicit-key stamp, or
permission to reserve one. Nested flow closes restore the parked ownership.
This is independent of the grammar and includes all levels. -/
lemma live_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : Live s := by
  induction path with
  | seed =>
    have h0 := scanSeed_depth0 i
    unfold scanSeed
    split
    · refine ⟨?_,?_,?_,?_⟩
      · intro hf; simp [ScannerState.inFlow,consumeBOM_preserves_flowLevel,ScannerState.mk',ScannerState.emit] at hf
      · simp [consumeBOM_preserves_simpleKeyStack,consumeBOM_preserves_flowLevel,ScannerState.mk',ScannerState.emit]
      · unfold ScannerState.consumeBOM; dsimp only []; rw [L4YAML.Proofs.ScannerEkStack.advance_preserves_explicitKeyStack, advance_preserves_flowLevel]; rfl
      · intro j hj hl; simp [consumeBOM_preserves_flowLevel,ScannerState.mk',ScannerState.emit] at hl
    · exact ⟨by simp [ScannerState.inFlow,ScannerState.mk',ScannerState.emit],rfl,rfl,by simp [ScannerState.mk',ScannerState.emit]⟩
  | step prev hs ih =>
    rename_i a b
    obtain ⟨p,c,hp,harms⟩ := step_kind hs
    obtain ⟨hl,ho⟩ := live_prep ih hp
    obtain ⟨hla,hoa⟩ := live_ad hl ho
    rcases harms with ⟨hc,hcol,hg,hd⟩ | hm | ⟨_,hd⟩ | ⟨_,hd⟩ | ⟨_,_,hd⟩
    · have hlev := scanDirective_preserves_flowLevel _ _ hd
      have hst := scanDirective_preserves_simpleKeyStack _ _ hd
      have het := scanDirective_preserves_explicitKeyStack _ _ hd
      refine live_same hl hlev hst het ?_
      intro hf
      have hf' : p.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hf
      have hh : a.inFlow = true := by simpa [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] using hf'
      have ha := L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd
      rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp] at ha
      have hn := (L4YAML.Proofs.DirectiveReplay.inv_of_prefix prev).arm ha
      simp [hh] at hn
    · rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
      · exact live_same hl (scanDocumentStart_preserves_flowLevel _)
          (scanDocumentStart_preserves_simpleKeyStack _) (scanDocumentStart_preserves_explicitKeyStack _)
          (fun _ => .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed _))
      · exact live_same hl (scanDocumentEnd_preserves_flowLevel _ _ hd)
          (scanDocumentEnd_preserves_simpleKeyStack _ _ hd) (scanDocumentEnd_preserves_explicitKeyStack _ _ hd)
          (fun _ => .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed hd))
    · exact live_flow_dispatch hla hoa hd
    · exact live_block_dispatch hla hd.2
    · exact live_content_dispatch hla hoa hd.2.2

lemma prefix_glued {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hr : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (hj : L4YAML.Tests.Guards.GrammarRoleNative.nativeRole s = .json)
    (hp : scanNextToken_preprocess s = .ok (some (p,':'))) :
    isValueCandidate (adOf p) = true :=
  prepared_glued path hf hr hj ((live_prefix path).active hf) hp

end L4YAML.Tests.Guards.GrammarLiveFlowKey
