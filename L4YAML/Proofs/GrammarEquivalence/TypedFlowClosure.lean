module
public import L4YAML.Proofs.Scanner.FlowReplay
public import L4YAML.Proofs.Production.ScannerPlainScalarValid

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.FlowSync L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.ScannerCorrectness
  L4YAML.Proofs.ScannerCorrectness.ScanHelpers L4YAML.Proofs.ScannerFlowStack
  L4YAML.Proofs.ScannerFlowCollection L4YAML.Proofs.FlowAdjacency
  L4YAML.Proofs.ScannerDirectivesPresent L4YAML.Proofs.ScannerAllowDirectives
  L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackBase
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)
open L4YAML.Proofs.FlowReplay

namespace L4YAML.Tests.Guards.TypedFlowClosure

/-- A lossless word of flow bracket events. Unlike replayL this retains closes
and their type, so it can witness rejection of a mismatched or unmatched close.
Qualification for Section 7.7; no library/runtime edits. -/
def word (L : List YamlToken) : List YamlToken := L.filter isBracket
lemma word_append (L M : List YamlToken) (hM : ∀ t ∈ M, isBracket t = false) :
    word (L ++ M) = word L := by
  have h : M.filter isBracket = [] := List.filter_eq_nil_iff.mpr (fun t ht => by simp [hM t ht])
  simp [word,List.filter_append,h]
lemma word_set : ∀ (L : List YamlToken) (k : Nat) (y : YamlToken),
    (∀ x, L[k]? = some x → isBracket x = false) → isBracket y = false →
    word (L.set k y) = word L
  | [], _, _, _, _ => rfl
  | a :: L, 0, y, hx, hy => by
    simp [word, List.set_cons_zero, hy, hx a (by simp)]
  | a :: L, k+1, y, hx, hy => by
    simp only [List.set_cons_succ, word, List.filter_cons]
    have h := word_set L k y (fun x h => hx x (by simpa using h)) hy
    unfold word at h
    rw [h]

/-- The saved keys stay off the brackets and the replay of the tokens does not move. -/
def WordKeep (s s' : ScannerState) : Prop :=
  KeyInv s → KeyInv s' ∧ word (vals s') = word (vals s)

lemma WordKeep.refl (s : ScannerState) : WordKeep s s := fun hI => ⟨hI, rfl⟩

lemma WordKeep.trans {a b c : ScannerState} (h1 : WordKeep a b) (h2 : WordKeep b c) : WordKeep a c := fun hI =>
  ⟨(h2 (h1 hI).1).1, (h2 (h1 hI).1).2.trans (h1 hI).2⟩

/-- Plain tokens appended, the current key kept or dropped, the stack kept. -/
lemma WordKeep.same (s s2 : ScannerState) (M : List YamlToken) (hv : vals s2 = vals s ++ M)
    (hM : ∀ t ∈ M, isBracket t = false) (hk : KeyTrans s s2)
    (hst : s2.simpleKeyStack = s.simpleKeyStack) : WordKeep s s2 := fun hI =>
  ⟨KeyInv.append s s2 M hv (fun hp => Or.inl (Or.inl ⟨(hk hp).1, (hk hp).2.symm⟩))
      (by rw [hst]; exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩) hI,
    by rw [hv]; exact word_append _ _ hM⟩

lemma WordKeep.ofTokens (s s2 : ScannerState) (ht : s2.tokens = s.tokens) (hk : KeyTrans s s2)
    (hst : s2.simpleKeyStack = s.simpleKeyStack) : WordKeep s s2 :=
  WordKeep.same s s2 [] (by simp [vals, ht]) (by simp) hk hst

/-! ### Preprocessing -/

lemma WordKeep_unwindIndents (s : ScannerState) (col : Int) : WordKeep s (unwindIndents s col) := by
  obtain ⟨M, hv, hM⟩ := unwindIndents_vals s col
  exact WordKeep.same s _ M hv (fun t ht => by rw [hM t ht]; rfl)
    (keyEq_ok (unwindIndents_preserves_simpleKey s col))
    (unwindIndents_preserves_simpleKeyStack s col)

lemma WordKeep_saveSimpleKey (s : ScannerState) : WordKeep s (saveSimpleKey s) := by
  intro hI
  have key : ∀ s2 : ScannerState, vals s2 = vals s ++ [.placeholder, .placeholder] →
      s2.simpleKeyStack = s.simpleKeyStack → s2.simpleKey.tokenIndex = s.tokens.size →
      KeyInv s2 ∧ word (vals s2) = word (vals s) := fun s2 hv hst hix =>
    ⟨KeyInv.append s s2 _ hv (fun _ => Or.inr ⟨hix, rfl⟩)
        (by rw [hst]; exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩) hI,
      by rw [hv]; exact word_append _ _ (by intro t ht; simp at ht; subst ht; rfl)⟩
  unfold saveSimpleKey
  split
  · exact ⟨hI, rfl⟩
  · split
    · exact key _ (by simp [vals, toks]) rfl rfl
    · exact ⟨hI, rfl⟩

lemma WordKeep_closeStaleExplicitKey (s : ScannerState) : WordKeep s (closeStaleExplicitKey s) := by
  rcases closeStaleExplicitKey_cases s with h | ⟨c, _, h⟩
  · rw [h]; exact WordKeep.refl s
  · rw [h]; exact WordKeep.ofTokens s _ rfl (keyEq_ok rfl) rfl

lemma WordKeep_preprocess (s s1 : ScannerState) (c : Char)
    (h : scanNextToken_preprocess s = .ok (some (s1, c))) : WordKeep s s1 := by
  unfold scanNextToken_preprocess at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · contradiction
  · rename_i s_skip h_skip
    have h1 : WordKeep s s_skip := WordKeep.ofTokens s s_skip (skipToContent_preserves_tokens s s_skip h_skip)
      (keyEq_ok (skipToContent_preserves_simpleKey s s_skip h_skip))
      (skipToContent_preserves_simpleKeyStack s s_skip h_skip)
    split at h
    · simp at h
    · split at h
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            refine WordKeep.trans ?_ (WordKeep_closeStaleExplicitKey _)
            refine WordKeep.trans ?_ (WordKeep_saveSimpleKey _)
            exact WordKeep.trans (h1.trans (WordKeep_unwindIndents s_skip s_skip.col))
              (WordKeep.ofTokens _ _ rfl (keyEq_ok rfl) rfl)
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact (h1.trans (WordKeep_saveSimpleKey _)).trans (WordKeep_closeStaleExplicitKey _)

/-! ### Content: one plain token -/

lemma pushPlain_keep {s s' : ScannerState} (h : PushPlain s s') (hk : KeyTrans s s')
    (hst : s'.simpleKeyStack = s.simpleKeyStack) : WordKeep s s' := by
  obtain ⟨t, hv, ht⟩ := h
  exact WordKeep.same s s' [t] hv (by intro x hx; simp at hx; subst hx; cases x <;> simp_all [plainTok, isBracket]) hk hst

lemma WordKeep_dispatchContent (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') : WordKeep s s' :=
  pushPlain_keep (dispatchContent_pushPlain s c s' h) (dispatchContent_shape s c s' h).2
    (dispatchContent_preserves_simpleKeyStack s c s' h)

/-! ### Document markers and directives -/

lemma WordKeep_scanDocumentStart (s : ScannerState) : WordKeep s (scanDocumentStart s) := by
  obtain ⟨hv, _, _, hk, hst⟩ := scanDocumentStart_fields s
  exact (WordKeep_unwindIndents s (-1)).trans (WordKeep.same _ _ [.documentStart] hv (by simp [isBracket])
    (keyCleared_ok hk) (hst.trans (unwindIndents_preserves_simpleKeyStack s (-1)).symm))

lemma WordKeep_scanDocumentEnd (s s' : ScannerState) (h : scanDocumentEnd s = .ok s') : WordKeep s s' := by
  obtain ⟨hv, _, _, _, hk, hst⟩ := scanDocumentEnd_fields s s' h
  exact (WordKeep_unwindIndents s (-1)).trans (WordKeep.same _ _ [.documentEnd] hv (by simp [isBracket])
    (keyCleared_ok hk) (hst.trans (unwindIndents_preserves_simpleKeyStack s (-1)).symm))

lemma WordKeep_scanDirective (s s' : ScannerState) (h : scanDirective s = .ok s') : WordKeep s s' := by
  have hk := keyEq_ok (scanDirective_preserves_simpleKey s s' h)
  have hst := scanDirective_preserves_simpleKeyStack s s' h
  rcases (scanDirective_fields s s' h).1 with hv | ⟨d, hv, hd⟩
  · exact WordKeep.same s s' [] (by simpa using hv) (by simp) hk hst
  · exact WordKeep.same s s' [d] hv
      (by intro x hx; simp at hx; subst hx; cases x <;> simp_all [isDirTok, isBracket]) hk hst

lemma WordKeep_dispatchStructural (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchStructural s c = .ok (some s')) : WordKeep s s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at h)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact WordKeep_scanDirective _ _ (by assumption)
    | exact WordKeep_scanDocumentStart s
    | exact WordKeep_scanDocumentEnd _ _ (by assumption)

/-! ### Block indicators -/

lemma WordKeep_pushSequenceIndent (s : ScannerState) (col : Int) : WordKeep s (pushSequenceIndent s col) := by
  unfold pushSequenceIndent
  split
  · exact WordKeep.same s _ [.blockSequenceStart] (by simp [vals, toks, ScannerState.emit])
      (by simp [isBracket]) (keyEq_ok rfl) rfl
  · exact WordKeep.refl s

lemma WordKeep_pushMappingIndent (s : ScannerState) (col : Int) : WordKeep s (pushMappingIndent s col) := by
  unfold pushMappingIndent
  split
  · exact WordKeep.same s _ [.blockMappingStart] (by simp [vals, toks, ScannerState.emit])
      (by simp [isBracket]) (keyEq_ok rfl) rfl
  · exact WordKeep.refl s

lemma WordKeep_scanBlockEntry (s s' : ScannerState) (h : scanBlockEntry s = .ok s') : WordKeep s s' := by
  have hX : WordKeep s (if !s.inFlow then pushSequenceIndent s s.col else s) := by
    split
    · exact WordKeep_pushSequenceIndent s s.col
    · exact WordKeep.refl s
  have hXk : (if !s.inFlow then pushSequenceIndent s s.col else s).simpleKey = s.simpleKey := by
    split
    · exact pushSequenceIndent_preserves_simpleKey s _
    · rfl
  have hXs : (if !s.inFlow then pushSequenceIndent s s.col else s).simpleKeyStack
      = s.simpleKeyStack := by
    split
    · exact pushSequenceIndent_preserves_simpleKeyStack s _
    · rfl
  refine hX.trans (WordKeep.same _ s' [.blockEntry] ?_ (by simp [isBracket])
    (keyEq_ok ((scanBlockEntry_preserves_simpleKey s s' h).trans hXk.symm))
    ((scanBlockEntry_preserves_simpleKeyStack s s' h).trans hXs.symm))
  rw [← vals_emit]; simp [vals, scanBlockEntry_tokens s s' h]

lemma WordKeep_scanKey (s s' : ScannerState) (h : scanKey s = .ok s') : WordKeep s s' := by
  have hX : WordKeep s (if !s.inFlow then pushMappingIndent s s.col else s) := by
    split
    · exact WordKeep_pushMappingIndent s s.col
    · exact WordKeep.refl s
  have hXs : (if !s.inFlow then pushMappingIndent s s.col else s).simpleKeyStack
      = s.simpleKeyStack := by
    split
    · exact pushMappingIndent_preserves_simpleKeyStack s _
    · rfl
  refine hX.trans (WordKeep.same _ s' [.key] ?_ (by simp [isBracket])
    (keyCleared_ok (scanKey_clears_simpleKey s s' h))
    ((scanKey_preserves_simpleKeyStack s s' h).trans hXs.symm))
  rw [← vals_emit]; simp [vals, scanKey_tokens s s' h]

/-- The one place that writes over tokens: the saved key's two slots, which hold no bracket. -/
lemma WordKeep_scanValuePrepare (s : ScannerState) : WordKeep s (scanValuePrepare s) := by
  intro hI
  have h1 : ∀ s2 : ScannerState, s.simpleKey.possible = true →
      vals s2 = (vals s).set (s.simpleKey.tokenIndex + 1) .key →
      s2.simpleKey.possible = false → s2.simpleKeyStack = s.simpleKeyStack →
      KeyInv s2 ∧ word (vals s2) = word (vals s) := fun s2 hp hv hk hst =>
    ⟨KeyInv.cleared s s2 hk hst (fun k hK => hv ▸ KeyF_set hK rfl) hI,
      by rw [hv]; exact word_set _ _ _ (hI.key hp).2.2 rfl⟩
  have h2 : ∀ s2 : ScannerState, s.simpleKey.possible = true →
      vals s2 = ((vals s).set s.simpleKey.tokenIndex .blockMappingStart).set
        (s.simpleKey.tokenIndex + 1) .key →
      s2.simpleKey.possible = false → s2.simpleKeyStack = s.simpleKeyStack →
      KeyInv s2 ∧ word (vals s2) = word (vals s) := fun s2 hp hv hk hst =>
    ⟨KeyInv.cleared s s2 hk hst (fun k hK => hv ▸ KeyF_set (KeyF_set hK rfl) rfl) hI, by
      rw [hv]
      refine (word_set _ _ _ (fun x hx => ?_) rfl).trans (word_set _ _ _ (hI.key hp).2.1 rfl)
      exact (get_set hx).elim (fun e => e ▸ rfl) ((hI.key hp).2.2 x)⟩
  unfold scanValuePrepare
  split
  · rename_i hp
    split
    · split
      · exact h2 _ hp (by show toks ((s.tokens.setIfInBounds _ _).setIfInBounds _ _) = _
                          rw [toks_setIfInBounds, toks_setIfInBounds]; rfl) rfl rfl
      · exact h1 _ hp (by show toks (s.tokens.setIfInBounds _ _) = _
                          rw [toks_setIfInBounds]; rfl) rfl rfl
    · exact h1 _ hp (by show toks (s.tokens.setIfInBounds _ _) = _
                        rw [toks_setIfInBounds]; rfl) rfl rfl
  · split
    · exact WordKeep.ofTokens s _ rfl (keyCleared_ok rfl) rfl hI
    · split
      · exact WordKeep_pushMappingIndent s s.col hI
      · exact ⟨hI, rfl⟩

lemma WordKeep_scanValue (s s' : ScannerState) (h : scanValue s = .ok s') : WordKeep s s' := by
  have hst1 := scanValueClearKey_preserves_simpleKeyStack s
  have hK1 : WordKeep s (scanValueClearKey s) := by
    rcases scanValueClearKey_identity_or_clear s with hkc | ⟨hk, ht⟩
    · rw [hkc]; exact WordKeep.refl s
    · exact WordKeep.ofTokens s _ ht (keyCleared_ok hk) hst1
  exact (hK1.trans (WordKeep_scanValuePrepare _)).trans (WordKeep.same _ s' [.value] (scanValue_vals s s' h)
    (by simp [isBracket]) (keyCleared_ok (scanValue_clears_simpleKey s s' h))
    ((scanValue_preserves_simpleKeyStack s s' h).trans
      ((scanValuePrepare_preserves_simpleKeyStack _).trans hst1).symm))

lemma WordKeep_dispatchBlock (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : WordKeep s s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact WordKeep_scanBlockEntry s _ (by assumption)
    | exact WordKeep_scanKey s _ (by assumption)
    | exact WordKeep_scanValue s _ (by assumption)

/-! ### Flow indicators: the four arms that move the stack -/

def checkedStep (st : Option (List Bool)) (t : YamlToken) : Option (List Bool) := do
  let xs ← st
  match t with
  | .flowSequenceStart => some (xs ++ [true])
  | .flowMappingStart => some (xs ++ [false])
  | .flowSequenceEnd => if xs.getLast? == some true then some xs.dropLast else none
  | .flowMappingEnd => if xs.getLast? == some false then some xs.dropLast else none
  | _ => some xs

def checked (L : List YamlToken) : Option (List Bool) :=
  L.foldl checkedStep (some [])

lemma checked_plain (st : Option (List Bool)) (t : YamlToken)
    (h : isBracket t = false) : checkedStep st t = st := by
  cases st <;> cases t <;> simp_all [checkedStep,isBracket]

lemma fold_word (L : List YamlToken) (st : Option (List Bool)) :
    (word L).foldl checkedStep st = L.foldl checkedStep st := by
  induction L generalizing st with
  | nil => rfl
  | cons t L ih =>
    unfold word at *
    rw [List.filter_cons,List.foldl_cons]
    split
    · simp only [List.foldl_cons]; exact ih _
    · rw [checked_plain _ _ (by simpa using ‹¬isBracket t = true›)]; exact ih _

lemma checked_word (L : List YamlToken) : checked (word L) = checked L := fold_word _ _

lemma checked_snoc (L : List YamlToken) (t : YamlToken) :
    checked (L ++ [t]) = checkedStep (checked L) t := by simp [checked,List.foldl_append]

def Typed (s : ScannerState) : Prop := checked (vals s) = some s.flowStack.toList

lemma Typed.keep {s s' : ScannerState} (hK : WordKeep s s') (hkey : KeyInv s)
    (hfs : s'.flowStack = s.flowStack) (h : Typed s) : Typed s' := by
  unfold Typed at *
  rw [←checked_word, (hK hkey).2, checked_word,hfs]
  exact h

lemma typed_dispatchFlow (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (hkey : KeyInv s)
    (hT : Typed s) : Typed s' := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    unfold Typed at *
    rw [scanFlowSequenceStart_vals,checked_snoc,hT,scanFlowSequenceStart_pushes_true]
    simp [checkedStep]
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i htop
          split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
            unfold Typed at *
            rw [scanFlowSequenceEnd_vals,checked_snoc,hT,scanFlowSequenceEnd_pops]
            have ht : s.flowStack.back? = some true := by simpa using htop
            simp [checkedStep, ht]
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        unfold Typed at *
        rw [scanFlowMappingStart_vals,checked_snoc,hT,scanFlowMappingStart_pushes_false]
        simp [checkedStep]
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i htop
              split at h
              · simp at h
              · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                unfold Typed at *
                rw [scanFlowMappingEnd_vals,checked_snoc,hT,scanFlowMappingEnd_pops]
                have ht : s.flowStack.back? = some false := by simpa using htop
                simp [checkedStep, ht]
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact Typed.keep (WordKeep.same s _ [.flowEntry] (scanFlowEntry_vals s _ h_entry)
                  (by simp [isBracket]) (keyCleared_ok (scanFlowEntry_clears_simpleKey s _ h_entry))
                  (scanFlowEntry_preserves_simpleKeyStack s _ h_entry)) hkey
                  (L4YAML.Proofs.ScannerFlowStack.scanFlowEntry_preserves_flowStack s _ h_entry) hT
          · simp at h

lemma typed_step (s s' : ScannerState) (hkey : KeyInv s) (hT : Typed s)
    (h : scanNextToken s = .ok (some s')) : Typed s' := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hK := WordKeep_preprocess s s2 c h_pre
  have hkey2 := (hK hkey).1
  have hT2 := hT.keep hK hkey (preprocess_preserves_flowStack s s2 c h_pre)
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    rename_i hd
    exact Typed.keep (WordKeep_dispatchStructural s2 c _ hd) hkey2
      (dispatchStructural_preserves_flowStack s2 c _ hd) hT2
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have hT3 : Typed (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split <;> exact hT2
    have hkey3 : KeyInv (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split
      · exact ⟨fun hp => hkey2.key hp, fun j hj hp => hkey2.stack j hj hp⟩
      · exact hkey2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      exact typed_dispatchFlow _ c _ (by assumption) hkey3 hT3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        rename_i hd
        exact Typed.keep (WordKeep_dispatchBlock _ c _ hd) hkey3
          (dispatchBlockIndicators_preserves_flowStack _ c _ hd) hT3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        rename_i hd
        exact Typed.keep (WordKeep_dispatchContent _ c _ hd) hkey3
          (dispatchContent_preserves_flowStack _ c _ hd) hT3

lemma typed_seed (input : String) : Typed (scanSeed input) := by
  have h0 : Typed ((ScannerState.mk' input).emit .streamStart) := by
    simp [Typed,checked,checkedStep,vals,toks,ScannerState.emit,ScannerState.mk']
  unfold scanSeed
  split
  · unfold Typed at *
    rw [consumeBOM_preserves_flowStack]
    unfold vals
    rw [consumeBOM_preserves_tokens]
    exact h0
  · exact h0

lemma typed_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Typed s := by
  induction path with
  | seed => exact typed_seed input
  | step path h ih => exact typed_step _ _ (flowInv_of_prefix path).2.1 ih h

lemma typed_loop {input : String} (s : ScannerState) (fuel : Nat)
    (ts : Array (Positioned YamlToken)) (path : ScanPrefix input s)
    (h_ok : scanLoop s fuel = .ok ts) : checked (toks ts) = some [] := by
  induction fuel generalizing s with
  | zero => simp [scanLoop] at h_ok
  | succ k ih =>
    simp only [scanLoop] at h_ok
    split at h_ok
    · simp at h_ok
    · split at h_ok <;> try (simp at h_ok; done)
      split at h_ok <;> try (simp at h_ok; done)
      split at h_ok <;> try (simp at h_ok; done)
      split at h_ok <;> try (simp at h_ok; done)
      injection h_ok with h_eq; rw [←h_eq]
      have hkey := (flowInv_of_prefix path).2.1
      have hstack := (flowInv_of_prefix path).1.2
      have hsz : s.flowStack.size = 0 := by omega
      have hempty := Array.eq_empty_of_size_eq_zero hsz
      have ht := typed_of_prefix path
      have hw := (WordKeep_unwindIndents s (-1) hkey).2
      have hval := vals_emit (unwindIndents s (-1)) .streamEnd
      change checked (vals ((unwindIndents s (-1)).emit .streamEnd)) = _
      rw [hval,checked_snoc,←checked_word,hw,checked_word]
      unfold Typed at ht
      rw [ht,hempty]
      rfl
    · rename_i s' h_snt
      exact ih s' (.step path h_snt) h_ok

lemma typed_raw {input : String} {ts : Array (Positioned YamlToken)} (h : scan input = .ok ts) :
    checked (toks ts) = some [] :=
  typed_loop _ _ _ (.seed (input := input)) h

lemma word_filtered (L : List YamlToken) :
    word (L.filter (fun t => t != .placeholder)) = word L := by
  unfold word
  rw [List.filter_filter]
  congr 1
  funext t
  cases t <;> rfl

lemma typed_filtered {input : String} {ts : Array (Positioned YamlToken)}
    (h : scanFiltered input = .ok ts) : checked (toks ts) = some [] := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hr
    cases h
    rw [←checked_word]
    have hx : toks (raw.filter (fun t => t.val != YamlToken.placeholder)) =
        (toks raw).filter (fun t => t != YamlToken.placeholder) := by
      simp only [toks, Array.toList_filter,List.filter_map]
      rfl
    rw [hx,word_filtered,checked_word]
    exact typed_raw hr
  · cases h

/-- Once a check has failed, later tokens cannot erase the failure. -/
lemma fold_none (L : List YamlToken) : L.foldl checkedStep none = none := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [List.foldl_cons]; exact ih



end L4YAML.Tests.Guards.TypedFlowClosure
