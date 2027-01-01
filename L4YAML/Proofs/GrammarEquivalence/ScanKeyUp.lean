module
public import L4YAML.Proofs.Serialization.TraceOf.Converse
public import L4YAML.Proofs.Scanner.PropsAdjacent

@[expose] public section

/-!
# A key is allowed or saved (item 836)

`KeyUp`: outside flow the scanner allows a simple key or holds a saved one; inside flow the bottom of
`simpleKeyStack`, the key the outermost open parked, is a saved one.  It holds at the seed and every
`scanNextToken` step keeps it (`keyUp_step`, with `FlowSync`).  Behind `scanNextToken_preprocess` it
gives `Saved`: outside flow the saved key is up.  `ScanRaised` reads `Saved` at the `:` dispatch, where
it contradicts the guard of `sameLineExplicitValue`.  No line and no column is read.
-/

namespace L4YAML.Tests.Guards.ScanKeyUp
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerFlowCollection
  L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.PropsAdjacent L4YAML.Proofs.PreprocessIndentStable
  L4YAML.Proofs.LineOpenGuard L4YAML.Proofs.ColFloor L4YAML.Proofs.FlowAdjacency
  L4YAML.Proofs.EntryBoundaryLayout

/-- Inside flow, the key parked by the outermost open is a saved one. -/
def Bottom (s : ScannerState) : Prop :=
  0 < s.flowLevel → ∃ k, s.simpleKeyStack[0]? = some k ∧ k.possible = true

/-- Between two steps: outside flow a key is allowed or saved. -/
def KeyUp (s : ScannerState) : Prop :=
  (s.flowLevel = 0 → s.simpleKeyAllowed = true ∨ s.simpleKey.possible = true) ∧ Bottom s

/-- Behind the preprocess: outside flow a key is saved. -/
def Saved (s : ScannerState) : Prop :=
  (s.flowLevel = 0 → s.simpleKey.possible = true) ∧ Bottom s

lemma Bottom.of_eq {s t : ScannerState} (hl : t.flowLevel = s.flowLevel)
    (hs : t.simpleKeyStack = s.simpleKeyStack) (h : Bottom s) : Bottom t := by
  unfold Bottom; rw [hl, hs]; exact h

lemma inFlow_false {s : ScannerState} (h : s.flowLevel = 0) : s.inFlow = false := by
  simp [ScannerState.inFlow, h]

lemma keyUp_seed (input : String) : KeyUp ((ScannerState.mk' input).emit .streamStart) :=
  ⟨fun _ => Or.inl rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩

lemma keyUp_seed_bom (input : String) : KeyUp ((ScannerState.mk' input).emit .streamStart).consumeBOM := by
  refine ⟨fun _ => Or.inl ?_, fun h => ?_⟩
  · exact (advance_preserves_simpleKeyAllowed _).trans rfl
  · rw [consumeBOM_preserves_flowLevel] at h; exact absurd h (Nat.lt_irrefl 0)

lemma save_up (s : ScannerState) (hf : s.flowLevel = 0)
    (h : s.simpleKeyAllowed = true ∨ s.simpleKey.possible = true) :
    (saveSimpleKey s).simpleKey.possible = true := by
  rcases saveSimpleKey_shape s with ⟨he, hn⟩ | ⟨toks, sk, hp, _, he⟩
  · rw [he]
    rcases h with h | h
    · rw [hn (inFlow_false hf)] at h; cases h
    · exact h
  · rw [he]; exact hp

lemma saved_preprocess {s s1 : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (s1, c))) (hK : KeyUp s) : Saved s1 := by
  refine ⟨fun hf => ?_, Bottom.of_eq (preprocess_preserves_flowLevel s s1 c h)
    (preprocess_preserves_simpleKeyStack s s1 c h) hK.2⟩
  have hf0 : s.flowLevel = 0 := by rw [← preprocess_preserves_flowLevel s s1 c h]; exact hf
  obtain ⟨s_u, s_skip, hsk, rfl, hu⟩ := preprocess_save_elim h
  have hfs : s_skip.flowLevel = 0 := by rw [skipToContent_preserves_flowLevel s s_skip hsk]; exact hf0
  have hks : s_skip.simpleKeyAllowed = true ∨ s_skip.simpleKey.possible = true := by
    rcases hK.1 hf0 with ha | hp
    · exact Or.inl (L4YAML.Proofs.FlowSync.skipToContent_simpleKeyAllowed_mono s s_skip ha hsk)
    · exact Or.inr (by rw [skipToContent_preserves_simpleKey s s_skip hsk]; exact hp)
  obtain ⟨pk, el, ec, he⟩ := closeStaleExplicitKey_shape (saveSimpleKey s_u)
  rw [he]
  show (saveSimpleKey s_u).simpleKey.possible = true
  rcases hu with rfl | rfl
  · exact save_up _ hfs hks
  · refine save_up _ ?_ ?_
    · show (unwindIndents s_skip s_skip.col).flowLevel = 0
      rw [unwindIndents_preserves_flowLevel]; exact hfs
    · show (unwindIndents s_skip s_skip.col).simpleKeyAllowed = true ∨
        (unwindIndents s_skip s_skip.col).simpleKey.possible = true
      rw [unwindIndents_preserves_simpleKeyAllowed, unwindIndents_preserves_simpleKey]; exact hks

lemma saved_allowDir {s : ScannerState} (h : Saved s) :
    Saved (if s.allowDirectives = true then
      { s with allowDirectives := false, documentEverStarted := true } else s) := by
  split
  · exact h
  · exact h

lemma keyUp_structural {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural s c = .ok (some s')) (hS : Saved s) : KeyUp s' := by
  refine ⟨fun hf => ?_, Bottom.of_eq (dispatchStructural_preserves_flowLevel s c s' h)
    (dispatchStructural_preserves_simpleKeyStack s c s' h) hS.2⟩
  have hp := hS.1 (by rw [← dispatchStructural_preserves_flowLevel s c s' h]; exact hf)
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at h)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact Or.inl (scanDocumentStart_simpleKeyAllowed _)
    | exact Or.inl (scanDocumentEnd_simpleKeyAllowed (by assumption))
    | exact Or.inr (by rw [scanDirective_preserves_simpleKey _ _ (by assumption)]; exact hp)

lemma keyUp_block {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) (hS : Saved s) : KeyUp s' := by
  refine ⟨fun _ => Or.inl ?_, Bottom.of_eq (dispatchBlockIndicators_preserves_flowLevel s c s' h)
    (dispatchBlockIndicators_preserves_simpleKeyStack s c s' h) hS.2⟩
  rcases dispatchBlock_elim h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact scanBlockEntry_simpleKeyAllowed h
  · exact scanKey_simpleKeyAllowed h
  · exact scanValue_simpleKeyAllowed h

/-- A content step leaves a key allowed (a block scalar) or leaves the saved key as it was. -/
lemma content_key {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok s') :
    s'.simpleKeyAllowed = true ∨ s'.simpleKey.possible = s.simpleKey.possible := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · split at h
    · simp at h
    generalize h_fn : scanAnchorOrAlias s true = result at h
    cases result with
    | error e => simp at h
    | ok s_a =>
      simp only [Except.ok.injEq] at h; subst h
      exact Or.inr (by rw [scanAnchorOrAlias_preserves_simpleKey s true s_a h_fn])
  · split at h
    · split at h
      · simp at h
      split at h
      · simp at h
      · exact Or.inr (by rw [scanAnchorOrAlias_preserves_simpleKey s false _ (aliasArm_scan_ok h)])
    · split at h
      · split at h
        · simp at h
        generalize h_fn : scanTag s = result at h
        cases result with
        | error e => simp at h
        | ok s_t =>
          simp only [Except.ok.injEq] at h; subst h
          exact Or.inr (by rw [scanTag_preserves_simpleKey s s_t h_fn])
      · repeat (any_goals (split at h))
        any_goals contradiction
        all_goals (try simp only [Except.ok.injEq] at *)
        all_goals (try contradiction)
        all_goals (try subst_vars)
        all_goals first
          | exact Or.inl (scanBlockScalar_simpleKeyAllowed (by assumption))
          | exact Or.inr (congrArg (·.possible) (scanPlainScalar_preserves_simpleKey _ _ (by assumption)))
          | (have hq := scanDoubleQuoted_preserves_simpleKey s _ ‹scanDoubleQuoted s = .ok _›
             exact Or.inr (congrArg (·.possible) hq))
          | (have hq := scanSingleQuoted_preserves_simpleKey s _ ‹scanSingleQuoted s = .ok _›
             exact Or.inr (congrArg (·.possible) hq))

lemma keyUp_content {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok s') (hS : Saved s) : KeyUp s' := by
  refine ⟨fun hf => ?_, Bottom.of_eq (dispatchContent_preserves_flowLevel s c s' h)
    (dispatchContent_preserves_simpleKeyStack s c s' h) hS.2⟩
  rcases content_key h with ha | hp
  · exact Or.inl ha
  · exact Or.inr (by rw [hp]; exact hS.1 (by rw [← dispatchContent_preserves_flowLevel s c s' h]; exact hf))

/-- An open parks the saved key: at the bottom if it is the outermost, above the bottom if not. -/
lemma keyUp_open {s t : ScannerState} (hS : Saved s) (hF : FlowSync s)
    (hl : t.flowLevel = s.flowLevel + 1) (hs : t.simpleKeyStack = s.simpleKeyStack.push s.simpleKey) :
    KeyUp t := by
  refine ⟨fun hf => by omega, fun _ => ?_⟩
  rw [hs]
  by_cases h0 : s.flowLevel = 0
  · have hsz : s.simpleKeyStack.size = 0 := by rw [hF.2, ← hF.1]; exact h0
    exact ⟨s.simpleKey, by simp [Array.getElem_push, hsz], hS.1 h0⟩
  · obtain ⟨k, hk, hp⟩ := hS.2 (Nat.pos_of_ne_zero h0)
    have hsz : 0 < s.simpleKeyStack.size := by rw [hF.2, ← hF.1]; exact Nat.pos_of_ne_zero h0
    exact ⟨k, by rw [Array.getElem?_push]; simp [Nat.ne_of_lt hsz, hk], hp⟩

/-- A close restores the parked key: the bottom one when it leaves flow. -/
lemma keyUp_close {s t : ScannerState} (hS : Saved s) (hF : FlowSync s) (hpos : 0 < s.flowLevel)
    (hl : t.flowLevel = s.flowLevel - 1) (hs : t.simpleKeyStack = s.simpleKeyStack.pop)
    (hk : t.simpleKey = s.simpleKeyStack.back?.getD {}) : KeyUp t := by
  obtain ⟨k, hk0, hp⟩ := hS.2 hpos
  have hsz : s.simpleKeyStack.size = s.flowLevel := by rw [hF.2, ← hF.1]
  refine ⟨fun hf => Or.inr ?_, fun ht => ?_⟩
  · have h1 : s.simpleKeyStack.size = 1 := by omega
    rw [hk, Array.back?_eq_getElem?, h1]
    simp [hk0, hp]
  · refine ⟨k, ?_, hp⟩
    rw [hs, Array.getElem?_pop]
    simp [hk0]; omega

lemma scanFlowEntry_allowed {s s' : ScannerState} (h : scanFlowEntry s = .ok s') :
    s'.simpleKeyAllowed = true := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h; rfl)

lemma keyUp_flow {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (hS : Saved s) (hF : FlowSync s) :
    KeyUp s' := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact keyUp_open hS hF (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel s) (scanFlowSequenceStart_stack_pushed s)
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hpos : 0 < s.flowLevel := Nat.pos_of_ne_zero (by simp_all)
            simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
            exact keyUp_close hS hF hpos (scanFlowSequenceEnd_flowLevel_pos s hpos)
              (scanFlowSequenceEnd_stack_popped s) (scanFlowSequenceEnd_simpleKey_restored s)
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact keyUp_open hS hF (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel s) (scanFlowMappingStart_stack_pushed s)
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hpos : 0 < s.flowLevel := Nat.pos_of_ne_zero (by simp_all)
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact keyUp_close hS hF hpos (scanFlowMappingEnd_flowLevel_pos s hpos)
                  (scanFlowMappingEnd_stack_popped s) (scanFlowMappingEnd_simpleKey_restored s)
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact ⟨fun _ => Or.inl (scanFlowEntry_allowed h_entry),
                  Bottom.of_eq
                    (L4YAML.Proofs.ScannerFlowCollection.scanFlowEntry_preserves_flowLevel s _ h_entry)
                    (scanFlowEntry_preserves_simpleKeyStack s _ h_entry) hS.2⟩
          · simp at h

/-- The states `scanNextToken` dispatches on, each `Saved`: the preprocessed one and its `allowDirectives` twin. -/
lemma saved_dispatch {s s2 : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (s2, c))) (hK : KeyUp s) :
    Saved s2 ∧ Saved (if s2.allowDirectives = true then
      { s2 with allowDirectives := false, documentEverStarted := true } else s2) :=
  ⟨saved_preprocess h hK, saved_allowDir (saved_preprocess h hK)⟩

/-- One scanner step keeps `KeyUp`. -/
lemma keyUp_step {s s' : ScannerState} (hF : FlowSync s) (hK : KeyUp s)
    (h : scanNextToken s = .ok (some s')) : KeyUp s' := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hF2 := FlowSync_preprocess s s2 c h_pre hF
  obtain ⟨hS2, hS3⟩ := saved_dispatch h_pre hK
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact keyUp_structural (by assumption) hS2
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have hF3 : FlowSync (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split <;> exact hF2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      exact keyUp_flow (by assumption) hS3 hF3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact keyUp_block (by assumption) hS3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact keyUp_content (by assumption) hS3

/-- `scanValueClearKey` is the identity, or takes the saved key off on a line that is not the `?`'s. -/
lemma clearKey_shape (s : ScannerState) :
    scanValueClearKey s = s ∨
      ∃ ek, s.explicitKeyLine = some ek ∧ s.line ≠ ek ∧
        scanValueClearKey s = { s with simpleKey := { possible := false } } := by
  unfold scanValueClearKey
  split
  · rename_i ekLine hl
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      exact Or.inr ⟨ekLine, hl, hc.1.2, rfl⟩
    · split
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact Or.inr ⟨ekLine, hl, hc.1.2, rfl⟩
      · exact Or.inl rfl
  · exact Or.inl rfl

/-- Behind `scanValueClearKey`, outside flow, a pending `?` with no saved key is on an earlier line:
    the clear takes the saved key off only on a line that is not the `?`'s. -/
lemma clearKey_line {s : ScannerState} (hS : Saved s) (ek : Nat)
    (hek : (scanValueClearKey s).explicitKeyLine = some ek)
    (hp : (scanValueClearKey s).simpleKey.possible = false)
    (hf : (scanValueClearKey s).inFlow = false) : (scanValueClearKey s).line ≠ ek := by
  rcases clearKey_shape s with he | ⟨ek', hl, hne, he⟩
  · rw [he] at hp hf
    have h0 : s.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
    rw [hS.1 h0] at hp; cases hp
  · rw [he] at hek ⊢
    have : ek' = ek := Option.some.inj (hl.symm.trans hek)
    exact this ▸ hne

end L4YAML.Tests.Guards.ScanKeyUp
