/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Proofs.Scanner.BlockBalance
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

@[expose] public section Blanket

/-! # The flow stack is a replay of the token array

`FlowReplay s`: `s.flowStack` is the flow opens of `s.tokens` not yet closed, outermost first,
and `s.flowLevel` is its size.  It holds at every state of a scan (`flowReplay_of_prefix`).

The bare step `FlowReplay s → scanNextToken s = .ok (some s') → FlowReplay s'` is false off the
scan: `scanValuePrepare` writes over the two slots of the saved key, and a state whose saved key
points at a `[` loses that open (`P877.g2`).  The step is therefore proved on `FlowInv`, which adds
that no saved key's slot holds a flow bracket (`KeyInv`, a projection of `simpleKey`,
`simpleKeyStack` and `tokens`) and that the key stack is as deep as the flow stack.

Adversarial grid: `P877` in `Tests/AdversarialInstantiation.lean`. -/

namespace L4YAML.Proofs.FlowReplay

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.FlowSync L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.ScannerCorrectness
  L4YAML.Proofs.ScannerCorrectness.ScanHelpers L4YAML.Proofs.ScannerFlowStack
  L4YAML.Proofs.ScannerFlowCollection L4YAML.Proofs.FlowAdjacency
  L4YAML.Proofs.ScannerDirectivesPresent L4YAML.Proofs.ScannerAllowDirectives
  L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackBase
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)

/-! ### The statement -/

/-- One token's effect on the open flow collections, outermost first (`true` a sequence). -/
def flowStep (st : List Bool) : YamlToken → List Bool
  | .flowSequenceStart => st ++ [true]
  | .flowMappingStart => st ++ [false]
  | .flowSequenceEnd | .flowMappingEnd => st.dropLast
  | _ => st

/-- The flow stack a token array leaves open, outermost first (`true` a sequence). -/
def flowReplay (ts : Array (Positioned YamlToken)) : List Bool :=
  ts.foldl (fun st t => flowStep st t.val) []

/-- The flow stack is the flow opens not yet closed, and the flow level is its size. -/
def FlowReplay (s : ScannerState) : Prop :=
  s.flowStack.toList = flowReplay s.tokens ∧ s.flowLevel = s.flowStack.size

instance (s : ScannerState) : Decidable (FlowReplay s) := by unfold FlowReplay; infer_instance

/-! ### The replay on token values -/

/-- A token that moves the flow stack. -/
def isBracket : YamlToken → Bool
  | .flowSequenceStart | .flowMappingStart | .flowSequenceEnd | .flowMappingEnd => true
  | _ => false

/-- A token a content scanner pushes; none of them moves the flow stack. -/
def plainTok : YamlToken → Bool
  | .scalar .. | .anchor .. | .alias .. | .tag .. => true
  | _ => false

def replayL (L : List YamlToken) : List Bool := L.foldl flowStep []

lemma flowReplay_eq (s : ScannerState) : flowReplay s.tokens = replayL (vals s) := by
  simp [flowReplay, replayL, vals, toks, ← Array.foldl_toList, List.foldl_map]

lemma flowStep_plain {t : YamlToken} (st : List Bool) (h : isBracket t = false) :
    flowStep st t = st := by
  cases t <;> simp_all [isBracket, flowStep]

lemma foldl_plain : ∀ (M : List YamlToken) (st : List Bool), (∀ t ∈ M, isBracket t = false) →
    M.foldl flowStep st = st
  | [], _, _ => rfl
  | t :: M, st, h => by
    rw [List.foldl_cons, flowStep_plain st (h t (by simp))]
    exact foldl_plain M st (fun u hu => h u (by simp [hu]))

lemma replayL_append (L M : List YamlToken) (hM : ∀ t ∈ M, isBracket t = false) :
    replayL (L ++ M) = replayL L := by
  simp [replayL, List.foldl_append, foldl_plain M _ hM]

lemma replayL_snoc (L : List YamlToken) (t : YamlToken) :
    replayL (L ++ [t]) = flowStep (replayL L) t := by
  simp [replayL, List.foldl_append]

lemma foldl_set : ∀ (L : List YamlToken) (k : Nat) (st : List Bool) (y : YamlToken),
    (∀ x, L[k]? = some x → isBracket x = false) → isBracket y = false →
    (L.set k y).foldl flowStep st = L.foldl flowStep st
  | [], _, _, _, _, _ => rfl
  | a :: L, 0, st, y, hx, hy => by
    simp only [List.set_cons_zero, List.foldl_cons]
    rw [flowStep_plain st hy, flowStep_plain st (hx a (by simp))]
  | a :: L, k + 1, st, y, hx, hy => by
    simp only [List.set_cons_succ, List.foldl_cons]
    exact foldl_set L k _ y (fun x h => hx x (by simpa using h)) hy

lemma get_set {L : List YamlToken} {j k : Nat} {y x : YamlToken}
    (h : (L.set j y)[k]? = some x) : x = y ∨ L[k]? = some x := by
  by_cases hjk : j = k
  · subst hjk
    by_cases hlt : j < L.length
    · left; simpa [List.getElem?_set, hlt] using h.symm
    · right; rwa [List.set_eq_of_length_le (by omega)] at h
  · right; rwa [List.getElem?_set_ne hjk] at h

/-! ### Saved keys -/

/-- A saved key's two slots exist and hold no flow bracket. -/
def KeyF (L : List YamlToken) (k : Nat) : Prop :=
  k + 1 < L.length ∧ (∀ x, L[k]? = some x → isBracket x = false) ∧
    (∀ x, L[k + 1]? = some x → isBracket x = false)

lemma KeyF_append {L M : List YamlToken} {k : Nat} (h : KeyF L k) : KeyF (L ++ M) k :=
  ⟨by have := h.1; simp; omega,
    fun x hx => h.2.1 x (by rwa [List.getElem?_append_left (by have := h.1; omega)] at hx),
    fun x hx => h.2.2 x (by rwa [List.getElem?_append_left h.1] at hx)⟩

lemma KeyF_set {L : List YamlToken} {j k : Nat} {y : YamlToken} (h : KeyF L k)
    (hy : isBracket y = false) : KeyF (L.set j y) k :=
  ⟨by simpa using h.1,
    fun x hx => (get_set hx).elim (fun e => e ▸ hy) (h.2.1 x),
    fun x hx => (get_set hx).elim (fun e => e ▸ hy) (h.2.2 x)⟩

lemma KeyF_fresh (L : List YamlToken) : KeyF (L ++ [.placeholder, .placeholder]) L.length := by
  refine ⟨by simp, fun x hx => ?_, fun x hx => ?_⟩
  · simp at hx; subst hx; rfl
  · rw [List.getElem?_append_right (by omega)] at hx
    simp at hx; subst hx; rfl

/-- No saved key, current or stacked, has a flow bracket in its slots. -/
structure KeyInv (s : ScannerState) : Prop where
  key : s.simpleKey.possible = true → KeyF (vals s) s.simpleKey.tokenIndex
  stack : ∀ j (h : j < s.simpleKeyStack.size), s.simpleKeyStack[j].possible = true →
    KeyF (vals s) s.simpleKeyStack[j].tokenIndex

lemma KeyInv.src {s : ScannerState} {k : Nat} (hI : KeyInv s) (h : Src s k) : KeyF (vals s) k := by
  rcases h with ⟨hp, rfl⟩ | ⟨j, hj, hp, rfl⟩
  · exact hI.key hp
  · exact hI.stack j hj hp

/-- Tokens appended; every saved key an old saved key, or the fresh pair of placeholders. -/
lemma KeyInv.append (s s2 : ScannerState) (M : List YamlToken) (hv : vals s2 = vals s ++ M)
    (hkey : s2.simpleKey.possible = true → Src s s2.simpleKey.tokenIndex ∨
      (s2.simpleKey.tokenIndex = s.tokens.size ∧ M = [.placeholder, .placeholder]))
    (hstack : ∀ j (h : j < s2.simpleKeyStack.size), s2.simpleKeyStack[j].possible = true →
      Src s s2.simpleKeyStack[j].tokenIndex)
    (hI : KeyInv s) : KeyInv s2 := by
  refine ⟨fun hp => ?_, fun j hj hp => ?_⟩
  · rw [hv]
    rcases hkey hp with h | ⟨hk, rfl⟩
    · exact KeyF_append (hI.src h)
    · rw [hk, ← vals_length]; exact KeyF_fresh _
  · rw [hv]; exact KeyF_append (hI.src (hstack j hj hp))

/-- The current key dropped, the stack kept, every old key still good on the new tokens. -/
lemma KeyInv.cleared (s s2 : ScannerState) (hk : s2.simpleKey.possible = false)
    (hst : s2.simpleKeyStack = s.simpleKeyStack)
    (hL : ∀ k, KeyF (vals s) k → KeyF (vals s2) k) (hI : KeyInv s) : KeyInv s2 := by
  refine ⟨fun hp => by rw [hk] at hp; exact absurd hp (by simp), fun j hj hp => ?_⟩
  have hj' : j < s.simpleKeyStack.size := hst ▸ hj
  have he : s2.simpleKeyStack[j] = s.simpleKeyStack[j]'hj' := by simp [hst]
  rw [he] at hp ⊢
  exact hL _ (hI.stack j hj' hp)

/-! ### Steps that leave the replay alone -/

/-- The saved keys stay off the brackets and the replay of the tokens does not move. -/
def Keep (s s' : ScannerState) : Prop :=
  KeyInv s → KeyInv s' ∧ replayL (vals s') = replayL (vals s)

lemma Keep.refl (s : ScannerState) : Keep s s := fun hI => ⟨hI, rfl⟩

lemma Keep.trans {a b c : ScannerState} (h1 : Keep a b) (h2 : Keep b c) : Keep a c := fun hI =>
  ⟨(h2 (h1 hI).1).1, (h2 (h1 hI).1).2.trans (h1 hI).2⟩

/-- Plain tokens appended, the current key kept or dropped, the stack kept. -/
lemma Keep.same (s s2 : ScannerState) (M : List YamlToken) (hv : vals s2 = vals s ++ M)
    (hM : ∀ t ∈ M, isBracket t = false) (hk : KeyTrans s s2)
    (hst : s2.simpleKeyStack = s.simpleKeyStack) : Keep s s2 := fun hI =>
  ⟨KeyInv.append s s2 M hv (fun hp => Or.inl (Or.inl ⟨(hk hp).1, (hk hp).2.symm⟩))
      (by rw [hst]; exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩) hI,
    by rw [hv]; exact replayL_append _ _ hM⟩

lemma Keep.ofTokens (s s2 : ScannerState) (ht : s2.tokens = s.tokens) (hk : KeyTrans s s2)
    (hst : s2.simpleKeyStack = s.simpleKeyStack) : Keep s s2 :=
  Keep.same s s2 [] (by simp [vals, ht]) (by simp) hk hst

/-! ### Preprocessing -/

lemma Keep_unwindIndents (s : ScannerState) (col : Int) : Keep s (unwindIndents s col) := by
  obtain ⟨M, hv, hM⟩ := unwindIndents_vals s col
  exact Keep.same s _ M hv (fun t ht => by rw [hM t ht]; rfl)
    (keyEq_ok (unwindIndents_preserves_simpleKey s col))
    (unwindIndents_preserves_simpleKeyStack s col)

lemma Keep_saveSimpleKey (s : ScannerState) : Keep s (saveSimpleKey s) := by
  intro hI
  have key : ∀ s2 : ScannerState, vals s2 = vals s ++ [.placeholder, .placeholder] →
      s2.simpleKeyStack = s.simpleKeyStack → s2.simpleKey.tokenIndex = s.tokens.size →
      KeyInv s2 ∧ replayL (vals s2) = replayL (vals s) := fun s2 hv hst hix =>
    ⟨KeyInv.append s s2 _ hv (fun _ => Or.inr ⟨hix, rfl⟩)
        (by rw [hst]; exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩) hI,
      by rw [hv]; exact replayL_append _ _ (by intro t ht; simp at ht; subst ht; rfl)⟩
  unfold saveSimpleKey
  split
  · exact ⟨hI, rfl⟩
  · split
    · exact key _ (by simp [vals, toks]) rfl rfl
    · exact ⟨hI, rfl⟩

lemma Keep_closeStaleExplicitKey (s : ScannerState) : Keep s (closeStaleExplicitKey s) := by
  rcases closeStaleExplicitKey_cases s with h | ⟨c, _, h⟩
  · rw [h]; exact Keep.refl s
  · rw [h]; exact Keep.ofTokens s _ rfl (keyEq_ok rfl) rfl

lemma Keep_preprocess (s s1 : ScannerState) (c : Char)
    (h : scanNextToken_preprocess s = .ok (some (s1, c))) : Keep s s1 := by
  unfold scanNextToken_preprocess at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · contradiction
  · rename_i s_skip h_skip
    have h1 : Keep s s_skip := Keep.ofTokens s s_skip (skipToContent_preserves_tokens s s_skip h_skip)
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
            refine Keep.trans ?_ (Keep_closeStaleExplicitKey _)
            refine Keep.trans ?_ (Keep_saveSimpleKey _)
            exact Keep.trans (h1.trans (Keep_unwindIndents s_skip s_skip.col))
              (Keep.ofTokens _ _ rfl (keyEq_ok rfl) rfl)
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact (h1.trans (Keep_saveSimpleKey _)).trans (Keep_closeStaleExplicitKey _)

/-! ### Content: one plain token -/

/-- `s'` is `s` plus exactly one token that does not move the flow stack. -/
def PushPlain (s s' : ScannerState) : Prop :=
  ∃ t, vals s' = vals s ++ [t] ∧ plainTok t = true

lemma PushPlain.emitAt (s s0 : ScannerState) (p : YamlPos) (t : YamlToken)
    (h0 : s0.tokens = s.tokens) (ht : plainTok t = true) :
    PushPlain s (s0.emitAt p t) :=
  ⟨t, by rw [vals_emitAt]; simp [vals, h0], ht⟩

lemma PushPlain.ofEq {s s1 s' : ScannerState} (h : PushPlain s1 s') (h1 : s1.tokens = s.tokens) :
    PushPlain s s' := by
  obtain ⟨t, hv, ht⟩ := h
  exact ⟨t, by rw [hv]; simp [vals, h1], ht⟩

lemma PushPlain.congr {s s' s'' : ScannerState} (h : PushPlain s s') (h2 : s''.tokens = s'.tokens) :
    PushPlain s s'' := by
  obtain ⟨t, hv, ht⟩ := h
  exact ⟨t, by rw [← hv]; simp [vals, h2], ht⟩

lemma scanAnchorOrAlias_pushPlain (s : ScannerState) (isAnchor : Bool) (s' : ScannerState)
    (hok : scanAnchorOrAlias s isAnchor = .ok s') : PushPlain s s' := by
  unfold scanAnchorOrAlias at hok; dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · have h := Except.ok.inj hok; subst h; try dsimp only []
    have h_collect :=
      collectAnchorNameLoop_preserves_tokens s.advance "" (s.inputEnd - s.advance.offset)
    have h_adv := advance_preserves_tokens s
    apply PushPlain.emitAt _ _ _ _ (h_collect.trans h_adv)
    first | rfl | (cases isAnchor <;> rfl) | (cases isAnchor <;> simp [isDirTok])

lemma scanVerbatimTag_pushPlain (s : ScannerState) (pos : YamlPos) (s' : ScannerState)
    (hok : scanVerbatimTag s pos = .ok s') : PushPlain s s' := by
  unfold scanVerbatimTag at hok; dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · split at hok
    · exact absurd hok (by simp)
    · have h := Except.ok.inj hok; subst h
      exact PushPlain.emitAt _ _ _ _
        (by simp only [collectVerbatimTagLoop_preserves_tokens, advance_preserves_tokens]) rfl

lemma scanSecondaryTag_pushPlain (s : ScannerState) (pos : YamlPos) :
    PushPlain s (scanSecondaryTag s pos) := by
  unfold scanSecondaryTag
  exact PushPlain.emitAt _ _ _ _
    (by simp only [collectTagSuffixLoop_preserves_tokens, advance_preserves_tokens]) rfl

lemma scanNamedTag_pushPlain (s : ScannerState) (pos : YamlPos) (inputEnd : Nat) :
    PushPlain s (scanNamedTag s pos inputEnd) := by
  unfold scanNamedTag; simp only []
  have h_handle := collectTagHandleLoop_preserves_tokens s "" (inputEnd - s.offset)
  split
  · exact PushPlain.emitAt _ _ _ _ (by rw [collectTagSuffixLoop_preserves_tokens, h_handle]) rfl
  · exact PushPlain.emitAt _ _ _ _ (by rw [collectTagSuffixLoop_preserves_tokens, h_handle]) rfl

lemma scanTag_pushPlain (s s' : ScannerState) (hok : scanTag s = .ok s') : PushPlain s s' := by
  unfold scanTag at hok; dsimp only [] at hok
  split at hok
  · simp only [bind, Except.bind] at hok
    generalize hv : scanVerbatimTag s.advance s.currentPos = result at hok
    cases result with
    | error e => simp at hok
    | ok s_verb =>
      dsimp only [] at hok
      have h := Except.ok.inj hok; subst h; try dsimp only []
      exact (scanVerbatimTag_pushPlain _ _ _ hv).ofEq (advance_preserves_tokens s)
  · have h := Except.ok.inj hok; subst h; try dsimp only []
    exact (scanSecondaryTag_pushPlain _ _).ofEq (advance_preserves_tokens s)
  · have h := Except.ok.inj hok; subst h; try dsimp only []
    exact (scanNamedTag_pushPlain _ _ _).ofEq (advance_preserves_tokens s)

lemma scanBlockScalarBody_pushPlain (s_orig s_nl : ScannerState)
    (chomp : ChompStyle) (expl : Option Nat) (isLit : Bool) (startPos : YamlPos)
    (s' : ScannerState) (h_tok : s_nl.tokens = s_orig.tokens)
    (h : scanBlockScalarBody s_orig s_nl chomp expl isLit startPos = .ok s') :
    PushPlain s_orig s' := by
  unfold scanBlockScalarBody at h
  simp only [] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h; try dsimp only [])
  all_goals exact (PushPlain.emitAt _ _ _ _
    (by rw [collectBlockScalarLoop_preserves_tokens, h_tok]) rfl).congr rfl

lemma scanBlockScalar_pushPlain (s s' : ScannerState) (h : scanBlockScalar s = .ok s') :
    PushPlain s s' := by
  unfold scanBlockScalar at h
  simp only [] at h
  split at h
  · contradiction
  · exact scanBlockScalarBody_pushPlain s _ _ _ _ _ s'
      (by rw [scanBlockScalarConsumeNewline_preserves_tokens _ _ (by assumption),
              scanBlockScalarSkipComment_preserves_tokens,
              skipWhitespace_preserves_tokens,
              parseBlockHeaderLoop_preserves_tokens,
              advance_preserves_tokens]) h

lemma scanDoubleQuoted_pushPlain (s s' : ScannerState) (h : scanDoubleQuoted s = .ok s') :
    PushPlain s s' := by
  unfold scanDoubleQuoted at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i heq
  have h_collect := collectDoubleQuotedLoop_preserves_tokens s.advance "" _ _ _ _ _ _ heq
  have h_adv := advance_preserves_tokens s
  split at h
  · split at h <;> try contradiction
    injection h with h_eq; subst h_eq
    exact PushPlain.emitAt _ _ _ _ (h_collect.trans h_adv) rfl
  · injection h with h_eq; subst h_eq
    exact PushPlain.emitAt _ _ _ _ (h_collect.trans h_adv) rfl

lemma scanSingleQuoted_pushPlain (s s' : ScannerState) (h : scanSingleQuoted s = .ok s') :
    PushPlain s s' := by
  unfold scanSingleQuoted at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i heq
  have h_collect := collectSingleQuotedLoop_preserves_tokens s.advance "" _ _ _ _ _ _ heq
  have h_adv := advance_preserves_tokens s
  split at h
  · split at h <;> try contradiction
    injection h with h_eq; subst h_eq
    exact PushPlain.emitAt _ _ _ _ (h_collect.trans h_adv) rfl
  · injection h with h_eq; subst h_eq
    exact PushPlain.emitAt _ _ _ _ (h_collect.trans h_adv) rfl

lemma scanPlainScalar_pushPlain (s s' : ScannerState) (h : scanPlainScalar s = .ok s') :
    PushPlain s s' := by
  unfold scanPlainScalar at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i heq
  have h_collect := collectPlainScalarLoop_preserves_tokens s "" "" _ _ _ _ _ heq
  injection h with h_eq; subst h_eq
  exact PushPlain.emitAt _ _ _ _ h_collect rfl

lemma dispatchContent_pushPlain (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') : PushPlain s s' := by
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
      exact (scanAnchorOrAlias_pushPlain s true s_a h_fn).congr rfl
  · split at h
    · split at h
      · simp at h
      split at h
      · simp at h
      · exact scanAnchorOrAlias_pushPlain s false _ (aliasArm_scan_ok h)
    · split at h
      · split at h
        · simp at h
        generalize h_fn : scanTag s = result at h
        cases result with
        | error e => simp at h
        | ok s_t =>
          simp only [Except.ok.injEq] at h; subst h
          exact scanTag_pushPlain s s_t h_fn
      · repeat (any_goals (split at h))
        any_goals contradiction
        all_goals (try simp only [Except.ok.injEq] at *)
        all_goals (try contradiction)
        all_goals (try subst_vars)
        all_goals first
          | exact scanBlockScalar_pushPlain _ _ (by assumption)
          | exact scanPlainScalar_pushPlain _ _ (by assumption)
          | exact scanDoubleQuoted_pushPlain _ _ (by assumption)
          | exact scanSingleQuoted_pushPlain _ _ (by assumption)
          | exact (scanDoubleQuoted_pushPlain _ _ (by assumption)).congr (by rfl)
          | exact (scanSingleQuoted_pushPlain _ _ (by assumption)).congr (by rfl)
          | (simp_all; done)


lemma PushPlain.keep {s s' : ScannerState} (h : PushPlain s s') (hk : KeyTrans s s')
    (hst : s'.simpleKeyStack = s.simpleKeyStack) : Keep s s' := by
  obtain ⟨t, hv, ht⟩ := h
  exact Keep.same s s' [t] hv (by intro x hx; simp at hx; subst hx; cases x <;> simp_all [plainTok, isBracket]) hk hst

lemma Keep_dispatchContent (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent s c = .ok s') : Keep s s' :=
  (dispatchContent_pushPlain s c s' h).keep (dispatchContent_shape s c s' h).2
    (dispatchContent_preserves_simpleKeyStack s c s' h)

/-! ### Document markers and directives -/

lemma Keep_scanDocumentStart (s : ScannerState) : Keep s (scanDocumentStart s) := by
  obtain ⟨hv, _, _, hk, hst⟩ := scanDocumentStart_fields s
  exact (Keep_unwindIndents s (-1)).trans (Keep.same _ _ [.documentStart] hv (by simp [isBracket])
    (keyCleared_ok hk) (hst.trans (unwindIndents_preserves_simpleKeyStack s (-1)).symm))

lemma Keep_scanDocumentEnd (s s' : ScannerState) (h : scanDocumentEnd s = .ok s') : Keep s s' := by
  obtain ⟨hv, _, _, _, hk, hst⟩ := scanDocumentEnd_fields s s' h
  exact (Keep_unwindIndents s (-1)).trans (Keep.same _ _ [.documentEnd] hv (by simp [isBracket])
    (keyCleared_ok hk) (hst.trans (unwindIndents_preserves_simpleKeyStack s (-1)).symm))

lemma Keep_scanDirective (s s' : ScannerState) (h : scanDirective s = .ok s') : Keep s s' := by
  have hk := keyEq_ok (scanDirective_preserves_simpleKey s s' h)
  have hst := scanDirective_preserves_simpleKeyStack s s' h
  rcases (scanDirective_fields s s' h).1 with hv | ⟨d, hv, hd⟩
  · exact Keep.same s s' [] (by simpa using hv) (by simp) hk hst
  · exact Keep.same s s' [d] hv
      (by intro x hx; simp at hx; subst hx; cases x <;> simp_all [isDirTok, isBracket]) hk hst

lemma Keep_dispatchStructural (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchStructural s c = .ok (some s')) : Keep s s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at h)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact Keep_scanDirective _ _ (by assumption)
    | exact Keep_scanDocumentStart s
    | exact Keep_scanDocumentEnd _ _ (by assumption)

/-! ### Block indicators -/

lemma Keep_pushSequenceIndent (s : ScannerState) (col : Int) : Keep s (pushSequenceIndent s col) := by
  unfold pushSequenceIndent
  split
  · exact Keep.same s _ [.blockSequenceStart] (by simp [vals, toks, ScannerState.emit])
      (by simp [isBracket]) (keyEq_ok rfl) rfl
  · exact Keep.refl s

lemma Keep_pushMappingIndent (s : ScannerState) (col : Int) : Keep s (pushMappingIndent s col) := by
  unfold pushMappingIndent
  split
  · exact Keep.same s _ [.blockMappingStart] (by simp [vals, toks, ScannerState.emit])
      (by simp [isBracket]) (keyEq_ok rfl) rfl
  · exact Keep.refl s

lemma Keep_scanBlockEntry (s s' : ScannerState) (h : scanBlockEntry s = .ok s') : Keep s s' := by
  have hX : Keep s (if !s.inFlow then pushSequenceIndent s s.col else s) := by
    split
    · exact Keep_pushSequenceIndent s s.col
    · exact Keep.refl s
  have hXk : (if !s.inFlow then pushSequenceIndent s s.col else s).simpleKey = s.simpleKey := by
    split
    · exact pushSequenceIndent_preserves_simpleKey s _
    · rfl
  have hXs : (if !s.inFlow then pushSequenceIndent s s.col else s).simpleKeyStack
      = s.simpleKeyStack := by
    split
    · exact pushSequenceIndent_preserves_simpleKeyStack s _
    · rfl
  refine hX.trans (Keep.same _ s' [.blockEntry] ?_ (by simp [isBracket])
    (keyEq_ok ((scanBlockEntry_preserves_simpleKey s s' h).trans hXk.symm))
    ((scanBlockEntry_preserves_simpleKeyStack s s' h).trans hXs.symm))
  rw [← vals_emit]; simp [vals, scanBlockEntry_tokens s s' h]

lemma Keep_scanKey (s s' : ScannerState) (h : scanKey s = .ok s') : Keep s s' := by
  have hX : Keep s (if !s.inFlow then pushMappingIndent s s.col else s) := by
    split
    · exact Keep_pushMappingIndent s s.col
    · exact Keep.refl s
  have hXs : (if !s.inFlow then pushMappingIndent s s.col else s).simpleKeyStack
      = s.simpleKeyStack := by
    split
    · exact pushMappingIndent_preserves_simpleKeyStack s _
    · rfl
  refine hX.trans (Keep.same _ s' [.key] ?_ (by simp [isBracket])
    (keyCleared_ok (scanKey_clears_simpleKey s s' h))
    ((scanKey_preserves_simpleKeyStack s s' h).trans hXs.symm))
  rw [← vals_emit]; simp [vals, scanKey_tokens s s' h]

/-- The one place that writes over tokens: the saved key's two slots, which hold no bracket. -/
lemma Keep_scanValuePrepare (s : ScannerState) : Keep s (scanValuePrepare s) := by
  intro hI
  have h1 : ∀ s2 : ScannerState, s.simpleKey.possible = true →
      vals s2 = (vals s).set (s.simpleKey.tokenIndex + 1) .key →
      s2.simpleKey.possible = false → s2.simpleKeyStack = s.simpleKeyStack →
      KeyInv s2 ∧ replayL (vals s2) = replayL (vals s) := fun s2 hp hv hk hst =>
    ⟨KeyInv.cleared s s2 hk hst (fun k hK => hv ▸ KeyF_set hK rfl) hI,
      by rw [hv]; exact foldl_set _ _ _ _ (hI.key hp).2.2 rfl⟩
  have h2 : ∀ s2 : ScannerState, s.simpleKey.possible = true →
      vals s2 = ((vals s).set s.simpleKey.tokenIndex .blockMappingStart).set
        (s.simpleKey.tokenIndex + 1) .key →
      s2.simpleKey.possible = false → s2.simpleKeyStack = s.simpleKeyStack →
      KeyInv s2 ∧ replayL (vals s2) = replayL (vals s) := fun s2 hp hv hk hst =>
    ⟨KeyInv.cleared s s2 hk hst (fun k hK => hv ▸ KeyF_set (KeyF_set hK rfl) rfl) hI, by
      rw [hv]
      refine (foldl_set _ _ _ _ (fun x hx => ?_) rfl).trans (foldl_set _ _ _ _ (hI.key hp).2.1 rfl)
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
    · exact Keep.ofTokens s _ rfl (keyCleared_ok rfl) rfl hI
    · split
      · exact Keep_pushMappingIndent s s.col hI
      · exact ⟨hI, rfl⟩

lemma Keep_scanValue (s s' : ScannerState) (h : scanValue s = .ok s') : Keep s s' := by
  have hst1 := scanValueClearKey_preserves_simpleKeyStack s
  have hK1 : Keep s (scanValueClearKey s) := by
    rcases scanValueClearKey_identity_or_clear s with hkc | ⟨hk, ht⟩
    · rw [hkc]; exact Keep.refl s
    · exact Keep.ofTokens s _ ht (keyCleared_ok hk) hst1
  exact (hK1.trans (Keep_scanValuePrepare _)).trans (Keep.same _ s' [.value] (scanValue_vals s s' h)
    (by simp [isBracket]) (keyCleared_ok (scanValue_clears_simpleKey s s' h))
    ((scanValue_preserves_simpleKeyStack s s' h).trans
      ((scanValuePrepare_preserves_simpleKeyStack _).trans hst1).symm))

lemma Keep_dispatchBlock (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : Keep s s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact Keep_scanBlockEntry s _ (by assumption)
    | exact Keep_scanKey s _ (by assumption)
    | exact Keep_scanValue s _ (by assumption)

/-! ### Flow indicators: the four arms that move the stack -/

/-- The saved keys are off the brackets and the flow stack is the replay of the tokens. -/
def Good (s : ScannerState) : Prop := KeyInv s ∧ s.flowStack.toList = replayL (vals s)

lemma Good.keep {s s' : ScannerState} (hK : Keep s s') (hfs : s'.flowStack = s.flowStack)
    (hG : Good s) : Good s' :=
  ⟨(hK hG.1).1, by rw [hfs, (hK hG.1).2]; exact hG.2⟩

/-- A flow open: one token, the stack stepped by it, the current key pushed. -/
lemma Good_flowStart (s s' : ScannerState) (t : YamlToken) (hv : vals s' = vals s ++ [t])
    (hfs : s'.flowStack.toList = flowStep s.flowStack.toList t)
    (hk : s'.simpleKey.possible = false)
    (hst : s'.simpleKeyStack = s.simpleKeyStack.push s.simpleKey) (hG : Good s) : Good s' := by
  refine ⟨KeyInv.append s s' [t] hv (fun hp => by rw [hk] at hp; exact absurd hp (by simp)) ?_ hG.1,
    by rw [hv, replayL_snoc, ← hG.2]; exact hfs⟩
  rw [hst]
  intro j hj hp
  by_cases hlt : j < s.simpleKeyStack.size
  · simp only [Array.getElem_push, hlt, dite_true] at hp ⊢
    exact Or.inr ⟨j, hlt, hp, rfl⟩
  · simp only [Array.getElem_push, hlt, dite_false] at hp ⊢
    exact Or.inl ⟨hp, rfl⟩

/-- A flow close: one token, the stack stepped by it, the current key restored. -/
lemma Good_flowEnd (s s' : ScannerState) (t : YamlToken) (hv : vals s' = vals s ++ [t])
    (hfs : s'.flowStack.toList = flowStep s.flowStack.toList t)
    (hk : s'.simpleKey = s.simpleKeyStack.back?.getD {})
    (hst : s'.simpleKeyStack = s.simpleKeyStack.pop) (hG : Good s) : Good s' := by
  refine ⟨KeyInv.append s s' [t] hv ?_ ?_ hG.1, by rw [hv, replayL_snoc, ← hG.2]; exact hfs⟩
  · intro hp
    left
    rw [hk] at hp ⊢
    cases hb : s.simpleKeyStack.back? with
    | none => rw [hb] at hp; simp at hp
    | some k =>
      rw [hb] at hp
      simp only [Option.getD_some] at hp ⊢
      simp only [Array.back?, Array.getElem?_eq_some_iff] at hb
      obtain ⟨hlt, hk'⟩ := hb
      rw [← hk'] at hp ⊢
      exact Or.inr ⟨_, hlt, hp, rfl⟩
  · rw [hst]
    intro j hj hp
    have hj' : j < s.simpleKeyStack.size := by simp at hj; omega
    simp only [Array.getElem_pop] at hp ⊢
    exact Or.inr ⟨j, hj', hp, rfl⟩

lemma Good_dispatchFlow (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (hG : Good s) : Good s' := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact Good_flowStart s _ _ (scanFlowSequenceStart_vals s)
      (by rw [scanFlowSequenceStart_pushes_true]; simp [flowStep])
      (scanFlowSequenceStart_simpleKey_cleared s) (scanFlowSequenceStart_stack_pushed s) hG
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
            exact Good_flowEnd s _ _ (scanFlowSequenceEnd_vals s)
              (by rw [scanFlowSequenceEnd_pops]; simp [flowStep])
              (scanFlowSequenceEnd_simpleKey_restored s) (scanFlowSequenceEnd_stack_popped s) hG
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact Good_flowStart s _ _ (scanFlowMappingStart_vals s)
          (by rw [scanFlowMappingStart_pushes_false]; simp [flowStep])
          (scanFlowMappingStart_simpleKey_cleared s) (scanFlowMappingStart_stack_pushed s) hG
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact Good_flowEnd s _ _ (scanFlowMappingEnd_vals s)
                  (by rw [scanFlowMappingEnd_pops]; simp [flowStep])
                  (scanFlowMappingEnd_simpleKey_restored s) (scanFlowMappingEnd_stack_popped s) hG
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact Good.keep (Keep.same s _ [.flowEntry] (scanFlowEntry_vals s _ h_entry)
                  (by simp [isBracket]) (keyCleared_ok (scanFlowEntry_clears_simpleKey s _ h_entry))
                  (scanFlowEntry_preserves_simpleKeyStack s _ h_entry))
                  (ScannerFlowStack.scanFlowEntry_preserves_flowStack s _ h_entry) hG
          · simp at h

/-! ### One scanner step, the seed, the scan prefix -/

lemma Good_scanNextToken (s s' : ScannerState) (hG : Good s)
    (h : scanNextToken s = .ok (some s')) : Good s' := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hG2 : Good s2 := Good.keep (Keep_preprocess s s2 c h_pre)
    (preprocess_preserves_flowStack s s2 c h_pre) hG
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    rename_i hd
    exact Good.keep (Keep_dispatchStructural s2 c _ hd)
      (dispatchStructural_preserves_flowStack s2 c _ hd) hG2
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have hG3 : Good (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split
      · exact Good.keep (Keep.ofTokens s2 _ rfl (keyEq_ok rfl) rfl) rfl hG2
      · exact hG2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      exact Good_dispatchFlow _ c _ (by assumption) hG3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        rename_i hd
        exact Good.keep (Keep_dispatchBlock _ c _ hd)
          (dispatchBlockIndicators_preserves_flowStack _ c _ hd) hG3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        rename_i hd
        exact Good.keep (Keep_dispatchContent _ c _ hd)
          (dispatchContent_preserves_flowStack _ c _ hd) hG3

/-- What a scanner step keeps: the replay, the saved keys off the brackets, and the key stack as
deep as the flow stack. -/
def FlowInv (s : ScannerState) : Prop :=
  FlowReplay s ∧ KeyInv s ∧ s.simpleKeyStack.size = s.flowStack.size

/-- The step. -/
lemma FlowInv_scanNextToken (s s' : ScannerState) (hI : FlowInv s)
    (h : scanNextToken s = .ok (some s')) : FlowInv s' := by
  obtain ⟨⟨hr, hl⟩, hK, hs⟩ := hI
  have hF := FlowSync_scanNextToken s s' ⟨hl, hs⟩ h
  have hG := Good_scanNextToken s s' ⟨hK, by rw [← flowReplay_eq]; exact hr⟩ h
  exact ⟨⟨by rw [flowReplay_eq]; exact hG.2, hF.1⟩, hG.1, hF.2⟩

/-- The seed. -/
lemma FlowInv_scanSeed (input : String) : FlowInv (scanSeed input) := by
  have h0 : FlowInv ((ScannerState.mk' input).emit .streamStart) := by
    refine ⟨⟨by simp [flowReplay, flowStep, ScannerState.emit, ScannerState.mk'],
      by simp [ScannerState.emit, ScannerState.mk']⟩,
      ⟨fun hp => by simp [ScannerState.emit, ScannerState.mk'] at hp,
        fun j hj => by simp [ScannerState.emit, ScannerState.mk'] at hj⟩,
      by simp [ScannerState.emit, ScannerState.mk']⟩
  have hB : FlowInv ((ScannerState.mk' input).emit .streamStart).consumeBOM := by
    obtain ⟨⟨hr, hl⟩, hK, hs⟩ := h0
    refine ⟨⟨?_, ?_⟩, (Keep.ofTokens _ _ (consumeBOM_preserves_tokens _)
      (keyEq_ok (consumeBOM_preserves_simpleKey _)) (consumeBOM_preserves_simpleKeyStack _) hK).1, ?_⟩
    · rw [consumeBOM_preserves_flowStack, consumeBOM_preserves_tokens]; exact hr
    · rw [consumeBOM_preserves_flowStack, consumeBOM_preserves_flowLevel]; exact hl
    · rw [consumeBOM_preserves_flowStack, consumeBOM_preserves_simpleKeyStack]; exact hs
  unfold scanSeed
  split
  · exact hB
  · exact h0

/-- The fold: every state of a scan carries the invariant. -/
lemma flowInv_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    FlowInv s := by
  induction path with
  | seed => exact FlowInv_scanSeed input
  | step _ h ih => exact FlowInv_scanNextToken _ _ ih h

/-- At every state of a scan the flow stack is the replay of the tokens emitted so far. -/
lemma flowReplay_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    FlowReplay s :=
  (flowInv_of_prefix path).1

end L4YAML.Proofs.FlowReplay

end Blanket
