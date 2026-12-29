/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.Scanner.BlockBalance

@[expose] public section Blanket

/-!
# The indentation stack is a replay of the token array (capstone 7.7, legs `scans` and `shape`)

At every state of a scan, `indents` is the sentinel followed by the block starts of `tokens` not yet
ended by a `.blockEnd`, with their kinds and columns: `indentReplay_of_prefix`.  Stated on the
scanner state and its tokens only.
-/

set_option autoImplicit false

namespace L4YAML.Proofs.IndentReplay

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.FlowSync
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)

/-! ## The statement -/

/-- What one token does to the replayed stack: a block start pushes its column and kind
(`true` a sequence), a `.blockEnd` pops. -/
def act (st : List (Int × Bool)) (t : Positioned YamlToken) : List (Int × Bool) :=
  match t.val with
  | .blockSequenceStart => st ++ [((t.pos.col : Int), true)]
  | .blockMappingStart => st ++ [((t.pos.col : Int), false)]
  | .blockEnd => st.dropLast
  | _ => st

/-- The stack a token array replays. -/
def replay (ts : Array (Positioned YamlToken)) : List (Int × Bool) := ts.foldl act []

/-- `indents` is its base entry, then the kinds the token array replays. -/
def IndentKinds (s : ScannerState) : Prop :=
  (s.indents.toList.take 1).map (fun e => (e.column, e.isSequence)) = [(-1, false)] ∧
    (s.indents.toList.drop 1).map (·.isSequence) = (replay s.tokens).map (·.2)

/-- With the columns, each the `pos.col` of its block start. -/
def IndentCols (s : ScannerState) : Prop :=
  (s.indents.toList.drop 1).map (fun e => (e.column, e.isSequence)) = replay s.tokens

/-- The indentation stack is the sentinel and the block starts not yet ended. -/
def IndentReplay (s : ScannerState) : Prop := IndentKinds s ∧ IndentCols s

instance (s : ScannerState) : Decidable (IndentKinds s) := by unfold IndentKinds; infer_instance
instance (s : ScannerState) : Decidable (IndentCols s) := by unfold IndentCols; infer_instance
instance (s : ScannerState) : Decidable (IndentReplay s) := by unfold IndentReplay; infer_instance

/-! ## What the fold carries beside it -/

/-- The weight of a positioned token: a block start opens a level, `.blockEnd` closes one. -/
def w (t : Positioned YamlToken) : Int := BlockBalance.wt t.val

/-- From index `k` on the tokens are weightless, and `k` is in the list. -/
def Clean (L : List (Positioned YamlToken)) (k : Nat) : Prop :=
  k < L.length ∧ ∀ t ∈ L.drop k, w t = 0

instance (L : List (Positioned YamlToken)) (k : Nat) : Decidable (Clean L k) := by
  unfold Clean; infer_instance

/-- The saved key's slot is clean, or the next preprocessing saves a fresh key. -/
def KeyClean (s : ScannerState) : Prop :=
  s.simpleKey.possible = true →
    Clean s.tokens.toList s.simpleKey.tokenIndex ∨ (s.simpleKeyAllowed = true ∧ s.inFlow = false)

/-- Every key saved under an open flow collection has a clean slot. -/
def StackClean (s : ScannerState) : Prop :=
  ∀ k ∈ s.simpleKeyStack.toList, k.possible = true → Clean s.tokens.toList k.tokenIndex

/-- Outside flow an armed indentation check comes with the key flag up, or in a directive run. -/
def CheckArmed (s : ScannerState) : Prop :=
  s.inFlow = false → s.needIndentCheck = true →
    s.simpleKeyAllowed = true ∨ s.allowDirectives = true

instance (s : ScannerState) : Decidable (KeyClean s) := by unfold KeyClean; infer_instance
instance (s : ScannerState) : Decidable (StackClean s) := by unfold StackClean; infer_instance
instance (s : ScannerState) : Decidable (CheckArmed s) := by unfold CheckArmed; infer_instance

/-- What a step keeps: the replay, the saved keys' clean slots, the armed check. -/
structure RepInv (s : ScannerState) : Prop where
  rep : IndentReplay s
  key : KeyClean s
  stack : StackClean s
  armed : CheckArmed s

instance (s : ScannerState) : Decidable (RepInv s) :=
  decidable_of_iff (IndentReplay s ∧ KeyClean s ∧ StackClean s ∧ CheckArmed s)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- At a preprocessed state: the saved key's slot is clean and the check is spent outside flow. -/
def Pre (p : ScannerState) : Prop :=
  RepInv p ∧ (p.simpleKey.possible = true → Clean p.tokens.toList p.simpleKey.tokenIndex) ∧
    (p.inFlow = false → p.needIndentCheck = false)

instance (p : ScannerState) : Decidable (Pre p) := by unfold Pre; infer_instance

/-! ## The replay on lists -/

/-- The replay of a token list. -/
def replayL (L : List (Positioned YamlToken)) : List (Int × Bool) := L.foldl act []

lemma replay_eq (ts : Array (Positioned YamlToken)) : replay ts = replayL ts.toList := by
  simp [replay, replayL, ← Array.foldl_toList]

lemma act_flat {t : Positioned YamlToken} (h : w t = 0) (st : List (Int × Bool)) : act st t = st := by
  unfold w at h
  unfold act
  split <;> first | rfl | (simp_all [BlockBalance.wt])

lemma foldl_flat : ∀ (M : List (Positioned YamlToken)) (st : List (Int × Bool)),
    (∀ t ∈ M, w t = 0) → M.foldl act st = st := by
  intro M
  induction M with
  | nil => intro st _; rfl
  | cons t M ih =>
    intro st h
    rw [List.foldl_cons, act_flat (h t (by simp)), ih st (fun u hu => h u (by simp [hu]))]

lemma replayL_append (L M : List (Positioned YamlToken)) :
    replayL (L ++ M) = M.foldl act (replayL L) := by
  simp [replayL, List.foldl_append]

lemma replayL_flat (L M : List (Positioned YamlToken)) (h : ∀ t ∈ M, w t = 0) :
    replayL (L ++ M) = replayL L := by
  rw [replayL_append, foldl_flat M _ h]

lemma replayL_snoc (L : List (Positioned YamlToken)) (t : Positioned YamlToken) :
    replayL (L ++ [t]) = act (replayL L) t := by
  simp [replayL_append]

/-- One write into a clean slot is one more token at the end of the replay. -/
lemma replayL_set {L : List (Positioned YamlToken)} {k : Nat} (y : Positioned YamlToken)
    (h : Clean L k) : replayL (L.set k y) = act (replayL L) y := by
  obtain ⟨hk, hc⟩ := h
  have hL : replayL L = replayL (L.take k) := by
    have := replayL_flat (L.take k) (L.drop k) hc
    rwa [List.take_append_drop] at this
  rw [List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte]
  rw [hL, replayL_append, List.foldl_cons]
  exact foldl_flat _ _ fun t ht => hc t (List.mem_of_mem_drop (by
    rw [List.drop_drop]; simpa [Nat.add_comm] using ht))

lemma Clean.append {L : List (Positioned YamlToken)} {k : Nat} (h : Clean L k)
    (M : List (Positioned YamlToken)) (hM : ∀ t ∈ M, w t = 0) : Clean (L ++ M) k := by
  obtain ⟨hk, hc⟩ := h
  refine ⟨by simp; omega, fun t ht => ?_⟩
  rw [List.drop_append_of_le_length (Nat.le_of_lt hk)] at ht
  rcases List.mem_append.1 ht with ht | ht
  · exact hc t ht
  · exact hM t ht

lemma Clean.set {L : List (Positioned YamlToken)} {k : Nat} (h : Clean L k) (j : Nat)
    {y : Positioned YamlToken} (hy : w y = 0) : Clean (L.set j y) k := by
  obtain ⟨hk, hc⟩ := h
  refine ⟨by simpa using hk, fun t ht => ?_⟩
  rw [List.drop_set] at ht
  split at ht
  · exact hc t ht
  · rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact hc t ht
    · exact hy

lemma Clean.fresh (L : List (Positioned YamlToken)) (a b : Positioned YamlToken) (ha : w a = 0)
    (hb : w b = 0) : Clean (L ++ [a, b]) L.length := by
  refine ⟨by simp, fun t ht => ?_⟩
  rw [List.drop_left] at ht
  simp at ht
  rcases ht with rfl | rfl <;> assumption

/-- A later index of a clean slot is clean. -/
lemma Clean.succ {L : List (Positioned YamlToken)} {k : Nat} (h : Clean L k) (hk : k + 1 < L.length) :
    Clean L (k + 1) :=
  ⟨hk, fun t ht => h.2 t (List.mem_of_mem_drop (by rw [List.drop_drop]; simpa [Nat.add_comm] using ht))⟩

/-! ## The replay as one list equation -/

/-- A level's column and kind. -/
def ent (e : IndentEntry) : Int × Bool := (e.column, e.isSequence)

/-- The levels are the sentinel and then the replay. -/
def Rep (s : ScannerState) : Prop :=
  s.indents.toList.map ent = (-1, false) :: replayL s.tokens.toList

lemma rep_iff (s : ScannerState) : IndentReplay s ↔ Rep s := by
  unfold IndentReplay IndentKinds IndentCols Rep
  rw [replay_eq]
  cases h : s.indents.toList with
  | nil => simp
  | cons e es =>
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.drop_succ_cons,
      List.drop_zero, List.cons.injEq, and_true, ent]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rw [← h2, List.map_map]; rfl

/-- Weightless tokens appended, the levels kept. -/
lemma Rep.flat {s s' : ScannerState} (h : Rep s) (Y : List (Positioned YamlToken))
    (ht : s'.tokens.toList = s.tokens.toList ++ Y) (hY : ∀ t ∈ Y, w t = 0)
    (hi : s'.indents = s.indents) : Rep s' := by
  unfold Rep at *
  rw [hi, ht, replayL_flat _ _ hY]; exact h

/-- One token whose action is a push, the level pushed. -/
lemma Rep.push {s s' : ScannerState} (h : Rep s) (t : Positioned YamlToken) (e : IndentEntry)
    (ht : s'.tokens.toList = s.tokens.toList ++ [t]) (ha : ∀ st, act st t = st ++ [ent e])
    (hi : s'.indents = s.indents.push e) : Rep s' := by
  unfold Rep at *
  rw [hi, ht, replayL_snoc, ha, Array.toList_push, List.map_append, h]; rfl

/-- One `.blockEnd`, a level above the sentinel popped. -/
lemma Rep.pop {s s' : ScannerState} (h : Rep s) (t : Positioned YamlToken)
    (ht : s'.tokens.toList = s.tokens.toList ++ [t]) (hv : t.val = .blockEnd)
    (hsz : 1 < s.indents.size) (hi : s'.indents = s.indents.pop) : Rep s' := by
  unfold Rep at *
  have ha : act (replayL s.tokens.toList) t = (replayL s.tokens.toList).dropLast := by
    unfold act; rw [hv]
  have hne : replayL s.tokens.toList ≠ [] := by
    intro h0
    rw [h0] at h
    have := congrArg List.length h
    simp at this; omega
  rw [hi, ht, replayL_snoc, ha, Array.toList_pop, List.map_dropLast, h,
    List.dropLast_cons_of_ne_nil hne]

/-! ## The unwind -/

lemma unwindIndentsLoop_rep : ∀ (fuel : Nat) (s : ScannerState) (col : Int),
    Rep s → Rep (unwindIndentsLoop s col fuel) := by
  intro fuel
  induction fuel with
  | zero => intro s col h; simpa [unwindIndentsLoop] using h
  | succ n ih =>
    intro s col h
    unfold unwindIndentsLoop
    split
    · rename_i hcond
      have hsz : 1 < s.indents.size := by simp at hcond; exact hcond.2
      exact ih _ col (h.pop ⟨s.currentPos, .blockEnd, s.currentPos⟩
        (by simp [ScannerState.emit]) rfl hsz rfl)
    · exact h

lemma Rep.unwind {s : ScannerState} (h : Rep s) (col : Int) : Rep (unwindIndents s col) :=
  unwindIndentsLoop_rep _ s col h

/-! ## Preprocessing -/

lemma RepInv.rep' {s : ScannerState} (h : RepInv s) : Rep s := (rep_iff s).1 h.rep

lemma inFlow_congr {a b : ScannerState} (h : b.flowLevel = a.flowLevel) : b.inFlow = a.inFlow := by
  simp [ScannerState.inFlow, h]

/-- The preprocessed invariant reads eight fields. -/
lemma Pre.congr {a b : ScannerState} (ht : b.tokens = a.tokens) (hi : b.indents = a.indents)
    (hk : b.simpleKey = a.simpleKey) (hs : b.simpleKeyStack = a.simpleKeyStack)
    (ha : b.simpleKeyAllowed = a.simpleKeyAllowed) (hfl : b.flowLevel = a.flowLevel)
    (hn : b.needIndentCheck = a.needIndentCheck)
    (h : Pre a) : Pre b := by
  obtain ⟨⟨r, k, st, ar⟩, kc, nc⟩ := h
  have hf := inFlow_congr hfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [rep_iff] at *; unfold Rep at *; rw [ht, hi]; exact r
  · unfold KeyClean at *; rw [ht, hk, ha, hf]; exact k
  · unfold StackClean at *; rw [ht, hs]; exact st
  · intro h1 h2; rw [hn, nc (hf ▸ h1)] at h2; cases h2
  · rw [ht, hk]; exact kc
  · rw [hf, hn]; exact nc

/-- A key saved or kept, then the stale-key hook: the preprocessed invariant. -/
lemma Pre_save (u : ScannerState) (hR : Rep u)
    (hk : u.simpleKey.possible = true →
      Clean u.tokens.toList u.simpleKey.tokenIndex ∨ (u.simpleKeyAllowed = true ∧ u.inFlow = false))
    (hs : StackClean u) (hn : u.inFlow = false → u.needIndentCheck = false) :
    Pre (closeStaleExplicitKey (saveSimpleKey u)) := by
  have hsave : Pre (saveSimpleKey u) := by
    have kept : u.simpleKeyAllowed = false ∨ u.inFlow = true → Pre u := fun hc =>
      ⟨⟨(rep_iff u).2 hR, hk, hs, fun hf hc' => by rw [hn hf] at hc'; cases hc'⟩,
        fun hp => (hk hp).resolve_right (by rcases hc with hc | hc <;> simp [hc]), hn⟩
    unfold saveSimpleKey
    split
    · rename_i hc
      exact kept (Or.inr (by simp at hc; exact hc.1))
    · split
      · have hph : ∀ t ∈ [(⟨u.currentPos, .placeholder, u.currentPos⟩ : Positioned YamlToken),
            ⟨u.currentPos, .placeholder, u.currentPos⟩], w t = 0 := by
          intro t ht; simp at ht; subst ht; rfl
        refine ⟨⟨(rep_iff _).2 (hR.flat _ (by simp) hph rfl), fun _ => Or.inl ?_, ?_,
          fun hf hc' => by rw [hn hf] at hc'; cases hc'⟩, fun _ => ?_, hn⟩
        · simpa using Clean.fresh u.tokens.toList _ _ rfl rfl
        · intro k hkm hp
          simpa using (hs k hkm hp).append _ hph
        · simpa using Clean.fresh u.tokens.toList _ _ rfl rfl
      · rename_i hc
        exact kept (Or.inl (by simpa using hc))
  rcases closeStaleExplicitKey_cases (saveSimpleKey u) with h | ⟨c, _, h⟩
  · rw [h]; exact hsave
  · rw [h]; exact Pre.congr (a := saveSimpleKey u) rfl rfl rfl rfl rfl rfl rfl hsave

/-- A line break outside flow raises the key flag with the check. -/
lemma skipToContentLoop_armed (s s' : ScannerState) (fuel : Nat) (ha : CheckArmed s)
    (h : skipToContentLoop s fuel = .ok s') : CheckArmed s' := by
  induction fuel generalizing s with
  | zero => unfold skipToContentLoop at h; simp at h; rw [← h]; exact ha
  | succ _ ih =>
    unfold skipToContentLoop at h
    split at h
    · simp at h
    · rename_i s1 hws
      have h2 : CheckArmed (skipToContentComment s1) := by
        unfold CheckArmed at *
        rw [inFlow_congr ((skipToContentComment_preserves_flowLevel s1).trans
            (skipToContentWs_preserves_flowLevel s s1 hws)),
          skipToContentComment_preserves_needIndentCheck,
          skipToContentWs_preserves_needIndentCheck s s1 hws,
          skipToContentComment_preserves_simpleKeyAllowed,
          skipToContentWs_preserves_simpleKeyAllowed s s1 hws,
          skipToContentComment_preserves_allowDirectives,
          skipToContentWs_preserves_allowDirectives s s1 hws]
        exact ha
      simp only [] at h
      split at h
      · split at h
        · split at h
          · exact ih _ (fun _ _ => Or.inl rfl) h
          · rename_i hfl
            exact ih _ (fun hf => by simp [hf] at hfl) h
        · simp at h; rw [← h]; exact h2
      · simp at h; rw [← h]; exact h2

lemma RepInv_preprocess (s s1 : ScannerState) (c : Char)
    (h : scanNextToken_preprocess s = .ok (some (s1, c))) (hD : DirInv s) (hF : FlowSync s)
    (hI : RepInv s) : Pre s1 := by
  unfold scanNextToken_preprocess at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  split at h
  · contradiction
  · rename_i k h_skip
    have ht := skipToContent_preserves_tokens s k h_skip
    have hi := PreprocessIndentStable.skipToContent_preserves_indents s k h_skip
    have hk := skipToContent_preserves_simpleKey s k h_skip
    have hs := skipToContent_preserves_simpleKeyStack s k h_skip
    have hf := inFlow_congr (skipToContent_preserves_flowLevel s k h_skip)
    have har : CheckArmed k := by
      unfold skipToContent at h_skip; exact skipToContentLoop_armed s k _ hI.armed h_skip
    have hR : Rep k := by have := hI.rep'; unfold Rep at *; rw [ht, hi]; exact this
    have hkc : k.simpleKey.possible = true →
        Clean k.tokens.toList k.simpleKey.tokenIndex ∨
          (k.simpleKeyAllowed = true ∧ k.inFlow = false) := by
      intro hp
      rw [hk] at hp
      rcases hI.key hp with hc | ⟨hal, hnf⟩
      · left; rw [ht, hk]; exact hc
      · exact Or.inr ⟨FlowSync.skipToContent_simpleKeyAllowed_mono s k hal h_skip, hf ▸ hnf⟩
    have hsc : StackClean k := by have := hI.stack; unfold StackClean at *; rw [ht, hs]; exact this
    split at h
    · simp at h
    · split at h
      · rename_i hcond
        have hnf : k.inFlow = false := by simp at hcond; exact hcond.1
        have hnic : k.needIndentCheck = true := by simp at hcond; exact hcond.2
        split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            refine Pre_save _ (hR.unwind k.col) ?_ ?_ (fun _ => rfl)
            · intro hp
              rcases har hnf hnic with hal | had
              · exact Or.inr ⟨(unwindIndents_preserves_simpleKeyAllowed k k.col).trans hal,
                  (inFlow_congr (unwindIndents_preserves_flowLevel k k.col)).trans hnf⟩
              · have hq : Quiet k := Quiet_of_indents_eq hi (hD.quiet
                  ((skipToContent_preserves_allowDirectives s k h_skip).symm.trans had))
                have hu := unwindIndents_quiet_eq k k.col hq (by omega)
                simp only [hu] at hp ⊢
                exact hkc hp
            · intro x hx
              have h0 : k.simpleKeyStack.size = 0 := by
                have := BlockBalance.stack_empty hF (hf ▸ hnf); rw [hs]; exact this
              simp only [unwindIndents_preserves_simpleKeyStack] at hx
              have : k.simpleKeyStack.toList = [] := by
                simpa using Array.eq_empty_of_size_eq_zero h0
              rw [this] at hx; cases hx
      · rename_i hcond
        split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact Pre_save k hR hkc hsc (fun hnf => by
              cases hn : k.needIndentCheck with
              | false => rfl
              | true => simp [hnf, hn] at hcond)

/-! ## Steps that append weightless tokens -/

/-- Values appended behind a kept prefix are tokens appended. -/
lemma ext_of_vals {a b : Array (Positioned YamlToken)} {M : List YamlToken}
    (hv : toks b = toks a ++ M)
    (hpre : ∀ i (h : i < a.size) (h' : i < b.size), b[i] = a[i]) :
    ∃ Y, b.toList = a.toList ++ Y ∧ Y.map Positioned.val = M := by
  have hlen : a.size ≤ b.size := by
    have := congrArg List.length hv
    simp [toks] at this; omega
  have htake : b.toList.take a.size = a.toList := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_take, Array.getElem_toList]
      exact hpre i (by simpa using h2) (by simp at h1; omega)
  refine ⟨b.toList.drop a.size, ?_, ?_⟩
  · rw [← htake, List.take_append_drop]
  · have hb : b.toList = a.toList ++ b.toList.drop a.size := by
      rw [← htake, List.take_append_drop]
    unfold toks at hv
    rw [hb, List.map_append] at hv
    exact List.append_cancel_left hv

lemma Pre.src {p : ScannerState} {k : Nat} (hP : Pre p) (h : BlockBalance.Src p k) :
    Clean p.tokens.toList k := by
  rcases h with ⟨hp, rfl⟩ | ⟨j, hj, hp, rfl⟩
  · exact hP.2.1 hp
  · exact hP.1.stack _ (by simp) hp

/-- Weightless values appended behind a kept prefix, the levels kept, every key an old key. -/
lemma RepInv.ofFlat {p s' : ScannerState} {M : List YamlToken} (hP : Pre p)
    (hv : vals s' = vals p ++ M) (hM : ∀ t ∈ M, BlockBalance.wt t = 0)
    (hpre : ∀ i (h : i < p.tokens.size) (h' : i < s'.tokens.size), s'.tokens[i] = p.tokens[i])
    (hi : s'.indents = p.indents)
    (hkey : s'.simpleKey.possible = true → BlockBalance.Src p s'.simpleKey.tokenIndex)
    (hstack : ∀ j (h : j < s'.simpleKeyStack.size), s'.simpleKeyStack[j].possible = true →
      BlockBalance.Src p s'.simpleKeyStack[j].tokenIndex)
    (harm : CheckArmed s') : RepInv s' := by
  obtain ⟨Y, ht, hY⟩ := ext_of_vals hv hpre
  have hw : ∀ t ∈ Y, w t = 0 := fun t ht' =>
    hM _ (hY ▸ List.mem_map_of_mem (f := Positioned.val) ht')
  refine ⟨(rep_iff _).2 (hP.1.rep'.flat Y ht hw hi), fun hp => Or.inl ?_, fun k hk hp => ?_, harm⟩
  · rw [ht]; exact (hP.src (hkey hp)).append Y hw
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hk)
    rw [ht]; exact (hP.src (hstack j hj hp)).append Y hw

lemma quiet_w {t : YamlToken} (h : quietTok t = true) : BlockBalance.wt t = 0 := by
  cases t <;> simp_all [quietTok, BlockBalance.wt]

/-- Outside flow the check stays spent or the key flag is up. -/
lemma armed_of {s' : ScannerState}
    (h : s'.inFlow = false → s'.needIndentCheck = false ∨ s'.simpleKeyAllowed = true) :
    CheckArmed s' := fun hf hn => by
  rcases h hf with h | h
  · rw [h] at hn; cases hn
  · exact Or.inl h

lemma RepInv_dispatchContent (p : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchContent p c = .ok s') (hpk : p.peek? = some c) (hP : Pre p) :
    RepInv s' := by
  obtain ⟨t, hv, hq⟩ := BlockBalance.dispatchContent_push p c s' h
  have hf := inFlow_congr (dispatchContent_preserves_flowLevel p c s' h)
  refine RepInv.ofFlat hP hv (by intro u hu; simp at hu; subst hu; exact quiet_w hq)
    (fun i hi _ => dispatchContent_preserves_prefix p c s' h i hi)
    (IndentStackBase.dispatchContent_preserves_indents h)
    (fun hp => Or.inl ⟨((dispatchContent_shape p c s' h).2 hp).1,
      ((dispatchContent_shape p c s' h).2 hp).2.symm⟩) ?_ (armed_of fun hnf => ?_)
  · rw [dispatchContent_preserves_simpleKeyStack p c s' h]
    exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩
  · have hn0 := hP.2.2 (hf ▸ hnf)
    by_cases h1 : c = '&'
    · subst h1
      exact Or.inl ((PropsRunLineCoupling.dispatchContent_anchor_line_nic hpk h).2.trans hn0)
    by_cases h2 : c = '!'
    · subst h2
      exact Or.inl ((PropsRunLineCoupling.dispatchContent_tag_line_nic hpk h).2.trans hn0)
    by_cases h3 : c = '|' ∨ c = '>'
    · exact Or.inr (StreamAccum.dispatchContent_blockScalar_ska h3 h)
    · exact Or.inl (StreamAccum.dispatchContent_needIndentCheck_false h h1 h2
        (fun hc => h3 (Or.inl hc)) (fun hc => h3 (Or.inr hc)) hn0)

/-! ## Flow indicators -/

lemma scanFlowEntry_allowed (s s' : ScannerState) (h : scanFlowEntry s = .ok s') :
    s'.simpleKeyAllowed = true := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq; rfl))

lemma RepInv_dispatchFlow (p : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some s')) (hP : Pre p) : RepInv s' := by
  have hind := FlowIndentStable.dispatchFlowIndicators_preserves_indents h
  have hpre : ∀ i (hi : i < p.tokens.size) (h' : i < s'.tokens.size),
      s'.tokens[i] = p.tokens[i] := fun i hi _ => dispatchFlowIndicators_preserves_prefix p c s' h i hi
  have start : ∀ t, BlockBalance.wt t = 0 → vals s' = vals p ++ [t] →
      s'.simpleKey.possible = false → s'.simpleKeyStack = p.simpleKeyStack.push p.simpleKey →
      s'.simpleKeyAllowed = true → RepInv s' := by
    intro t ht hv hk hst ha
    refine RepInv.ofFlat hP hv (by simpa using ht) hpre hind
      (fun hp => by rw [hk] at hp; cases hp) ?_ (armed_of fun _ => Or.inr ha)
    rw [hst]
    intro j hj hp
    by_cases hlt : j < p.simpleKeyStack.size
    · simp only [Array.getElem_push, hlt, dite_true] at hp ⊢
      exact Or.inr ⟨j, hlt, hp, rfl⟩
    · simp only [Array.getElem_push, hlt, dite_false] at hp ⊢
      exact Or.inl ⟨hp, rfl⟩
  have fin : ∀ t, BlockBalance.wt t = 0 → vals s' = vals p ++ [t] →
      s'.simpleKey = p.simpleKeyStack.back?.getD {} → s'.simpleKeyStack = p.simpleKeyStack.pop →
      s'.needIndentCheck = false → RepInv s' := by
    intro t ht hv hk hst hn
    refine RepInv.ofFlat hP hv (by simpa using ht) hpre hind ?_ ?_ (armed_of fun _ => Or.inl hn)
    · intro hp
      rw [hk] at hp ⊢
      cases hb : p.simpleKeyStack.back? with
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
      have hj' : j < p.simpleKeyStack.size := by simp at hj; omega
      simp only [Array.getElem_pop] at hp ⊢
      exact Or.inr ⟨j, hj', hp, rfl⟩
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact start _ rfl (scanFlowSequenceStart_vals p) (scanFlowSequenceStart_simpleKey_cleared p)
      (scanFlowSequenceStart_stack_pushed p) rfl
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
            exact fin _ rfl (scanFlowSequenceEnd_vals p) (scanFlowSequenceEnd_simpleKey_restored p)
              (scanFlowSequenceEnd_stack_popped p) rfl
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact start _ rfl (scanFlowMappingStart_vals p) (scanFlowMappingStart_simpleKey_cleared p)
          (scanFlowMappingStart_stack_pushed p) rfl
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact fin _ rfl (scanFlowMappingEnd_vals p) (scanFlowMappingEnd_simpleKey_restored p)
                  (scanFlowMappingEnd_stack_popped p) rfl
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                refine RepInv.ofFlat hP (BlockBalance.scanFlowEntry_vals p _ h_entry)
                  (by intro t ht; simp at ht; subst ht; rfl) hpre hind
                  (fun hp => by rw [scanFlowEntry_clears_simpleKey p _ h_entry] at hp; cases hp)
                  ?_ (armed_of fun _ => Or.inr (scanFlowEntry_allowed p _ h_entry))
                rw [scanFlowEntry_preserves_simpleKeyStack p _ h_entry]
                exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩
          · simp at h

/-! ## Block indicators -/

lemma StackClean.ofEmpty {s : ScannerState} (h : s.simpleKeyStack.size = 0) : StackClean s := by
  intro k hk
  have : s.simpleKeyStack.toList = [] := by simpa using Array.eq_empty_of_size_eq_zero h
  rw [this] at hk; cases hk

lemma Rep.pushSequence {s : ScannerState} (h : Rep s) : Rep (pushSequenceIndent s s.col) := by
  unfold pushSequenceIndent
  split
  · exact h.push ⟨s.currentPos, .blockSequenceStart, s.currentPos⟩ ⟨s.col, true⟩
      (by simp [ScannerState.emit]) (fun _ => rfl) rfl
  · exact h

lemma Rep.pushMapping {s : ScannerState} (h : Rep s) : Rep (pushMappingIndent s s.col) := by
  unfold pushMappingIndent
  split
  · exact h.push ⟨s.currentPos, .blockMappingStart, s.currentPos⟩ ⟨s.col, false⟩
      (by simp [ScannerState.emit]) (fun _ => rfl) rfl
  · exact h

/-- A weightless token behind a level pushed outside flow, the key flag raised. -/
lemma RepInv.afterPush {p X s' : ScannerState} (hP : Pre p) (hF : FlowSync p) (hRX : Rep X)
    (hX : p.inFlow = true → X = p) (t : Positioned YamlToken)
    (ht : s'.tokens.toList = X.tokens.toList ++ [t]) (hw : w t = 0) (hi : s'.indents = X.indents)
    (hk : s'.simpleKey = p.simpleKey ∨ s'.simpleKey.possible = false)
    (hs : s'.simpleKeyStack = p.simpleKeyStack) (ha : s'.simpleKeyAllowed = true)
    (hfl : s'.flowLevel = p.flowLevel) : RepInv s' := by
  have hf := inFlow_congr hfl
  have hw' : ∀ u ∈ [t], w u = 0 := by intro u hu; simp at hu; subst hu; exact hw
  refine ⟨(rep_iff _).2 (hRX.flat [t] ht hw' hi), fun hp => ?_, ?_, fun _ _ => Or.inl ha⟩
  · cases hin : p.inFlow with
    | false => exact Or.inr ⟨ha, hf.trans hin⟩
    | true =>
      rcases hk with hk | hk
      · rw [hX hin] at ht
        rw [hk] at hp ⊢
        exact Or.inl (ht ▸ (hP.2.1 hp).append [t] hw')
      · rw [hk] at hp; cases hp
  · cases hin : p.inFlow with
    | false => exact StackClean.ofEmpty (hs ▸ BlockBalance.stack_empty hF hin)
    | true =>
      rw [hX hin] at ht
      intro k hkm hp
      rw [hs] at hkm
      exact ht ▸ (hP.1.stack k hkm hp).append [t] hw'

lemma RepInv_scanBlockEntry (p s' : ScannerState) (h : scanBlockEntry p = .ok s') (hF : FlowSync p)
    (hP : Pre p) : RepInv s' := by
  have hRX : Rep (if !p.inFlow then pushSequenceIndent p p.col else p) := by
    split
    · exact hP.1.rep'.pushSequence
    · exact hP.1.rep'
  exact RepInv.afterPush hP hF hRX (fun hin => by simp [hin])
    ⟨(if !p.inFlow then pushSequenceIndent p p.col else p).currentPos, .blockEntry,
      (if !p.inFlow then pushSequenceIndent p p.col else p).currentPos⟩
    (by rw [scanBlockEntry_tokens p s' h]; simp [ScannerState.emit]) rfl
    (BlockBalance.scanBlockEntry_fields p s' h).1
    (Or.inl (scanBlockEntry_preserves_simpleKey p s' h))
    (scanBlockEntry_preserves_simpleKeyStack p s' h)
    (PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed h)
    (scanBlockEntry_preserves_flowLevel p s' h)

lemma RepInv_scanKey (p s' : ScannerState) (h : scanKey p = .ok s') (hF : FlowSync p)
    (hP : Pre p) : RepInv s' := by
  have hRX : Rep (if !p.inFlow then pushMappingIndent p p.col else p) := by
    split
    · exact hP.1.rep'.pushMapping
    · exact hP.1.rep'
  exact RepInv.afterPush hP hF hRX (fun hin => by simp [hin])
    ⟨(if !p.inFlow then pushMappingIndent p p.col else p).currentPos, .key,
      (if !p.inFlow then pushMappingIndent p p.col else p).currentPos⟩
    (by rw [scanKey_tokens p s' h]; simp [ScannerState.emit]) rfl
    (BlockBalance.scanKey_fields p s' h).1
    (Or.inr (scanKey_clears_simpleKey p s' h))
    (scanKey_preserves_simpleKeyStack p s' h)
    (PreprocessIndentStable.scanKey_simpleKeyAllowed h)
    (scanKey_preserves_flowLevel p s' h)

/-- A weightless write into a clean slot, or past the end, leaves the replay alone. -/
lemma replayL_set_flat {L : List (Positioned YamlToken)} {k : Nat} {y : Positioned YamlToken}
    (hy : w y = 0) (hc : Clean L k ∨ L.length ≤ k) : replayL (L.set k y) = replayL L := by
  rcases hc with hc | hc
  · rw [replayL_set y hc, act_flat hy]
  · rw [List.set_eq_of_length_le hc]

lemma Clean.setBelow {L : List (Positioned YamlToken)} {k : Nat} (h : Clean L (k + 1))
    (y : Positioned YamlToken) : Clean (L.set k y) (k + 1) := by
  refine ⟨by simpa using h.1, fun t ht => h.2 t ?_⟩
  rwa [List.drop_set_of_lt (by omega)] at ht

lemma succ_clean {L : List (Positioned YamlToken)} {k : Nat} (h : Clean L k) :
    Clean L (k + 1) ∨ L.length ≤ k + 1 := by
  rcases Nat.lt_or_ge (k + 1) L.length with hl | hl
  · exact Or.inl (h.succ hl)
  · exact Or.inr hl

/-- The `:` preparation: the key's slot takes the mapping start, and its level is pushed. -/
lemma prepare_rep (s : ScannerState) (hF : FlowSync s) (hR : Rep s)
    (hk : s.simpleKey.possible = true → Clean s.tokens.toList s.simpleKey.tokenIndex)
    (hs : StackClean s) : Rep (scanValuePrepare s) ∧ StackClean (scanValuePrepare s) := by
  have keyOnly : ∀ s2 : ScannerState, s.simpleKey.possible = true →
      s2.tokens.toList = s.tokens.toList.set (s.simpleKey.tokenIndex + 1)
        ⟨s.simpleKey.pos, .key, s.simpleKey.pos⟩ →
      s2.indents = s.indents → s2.simpleKeyStack = s.simpleKeyStack → Rep s2 ∧ StackClean s2 := by
    intro s2 hp ht hi hst
    refine ⟨?_, ?_⟩
    · unfold Rep at *
      rw [hi, ht, replayL_set_flat rfl (succ_clean (hk hp))]; exact hR
    · intro k hkm hp'
      rw [hst] at hkm
      rw [ht]; exact (hs k hkm hp').set _ rfl
  unfold scanValuePrepare
  split
  · rename_i hp
    split
    · rename_i hnf
      have hnf' : s.inFlow = false := by simpa using hnf
      split
      · refine ⟨?_, StackClean.ofEmpty (BlockBalance.stack_empty hF hnf')⟩
        have hc := hk hp
        unfold Rep at *
        simp only [Array.toList_setIfInBounds, Array.toList_push, List.map_append, List.map_cons,
          List.map_nil]
        have h2 : Clean (s.tokens.toList.set s.simpleKey.tokenIndex
              ⟨s.simpleKey.pos, .blockMappingStart, s.simpleKey.pos⟩) (s.simpleKey.tokenIndex + 1) ∨
            (s.tokens.toList.set s.simpleKey.tokenIndex
              ⟨s.simpleKey.pos, .blockMappingStart, s.simpleKey.pos⟩).length
              ≤ s.simpleKey.tokenIndex + 1 := by
          rcases succ_clean hc with h | h
          · exact Or.inl (h.setBelow _)
          · exact Or.inr (by simpa using h)
        rw [replayL_set_flat rfl h2, replayL_set _ hc, hR]; rfl
      · exact keyOnly _ hp (by simp) rfl rfl
    · exact keyOnly _ hp (by simp) rfl rfl
  · split
    · exact ⟨hR, hs⟩
    · split
      · rename_i hnf
        exact ⟨hR.pushMapping, StackClean.ofEmpty (by
          rw [pushMappingIndent_preserves_simpleKeyStack]
          exact BlockBalance.stack_empty hF (by simpa using hnf))⟩
      · exact ⟨hR, hs⟩

lemma scanValue_tokens (s s' : ScannerState) (h : scanValue s = .ok s') :
    ∃ t, s'.tokens.toList = (scanValuePrepare (scanValueClearKey s)).tokens.toList ++ [t] ∧
      t.val = .value := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals (first
    | contradiction
    | (injection h with h_eq; subst h_eq
       exact ⟨⟨(scanValuePrepare (scanValueClearKey s)).currentPos, .value,
         (scanValuePrepare (scanValueClearKey s)).currentPos⟩,
         by simp [advance_preserves_tokens, ScannerState.emit], rfl⟩))

lemma RepInv_scanValue (p s' : ScannerState) (h : scanValue p = .ok s') (hF : FlowSync p)
    (hP : Pre p) : RepInv s' := by
  obtain ⟨hci, _, hcl, hcs⟩ := BlockBalance.scanValueClearKey_fields p
  have hst1 := scanValueClearKey_preserves_simpleKeyStack p
  have hF1 : FlowSync (scanValueClearKey p) := by
    unfold FlowSync at *; rw [hcl, hcs, hst1]; exact hF
  have h1 : Rep (scanValueClearKey p) ∧ StackClean (scanValueClearKey p) ∧
      ((scanValueClearKey p).simpleKey.possible = true →
        Clean (scanValueClearKey p).tokens.toList (scanValueClearKey p).simpleKey.tokenIndex) := by
    rcases scanValueClearKey_identity_or_clear p with hkc | ⟨hk, ht⟩
    · rw [hkc]; exact ⟨hP.1.rep', hP.1.stack, hP.2.1⟩
    · refine ⟨?_, ?_, fun hp => by rw [hk] at hp; cases hp⟩
      · have := hP.1.rep'; unfold Rep at *; rw [ht, hci]; exact this
      · have := hP.1.stack; unfold StackClean at *; rw [ht, hst1]; exact this
  obtain ⟨hR2, hS2⟩ := prepare_rep _ hF1 h1.1 h1.2.2 h1.2.1
  obtain ⟨t, ht, htv⟩ := scanValue_tokens p s' h
  have hw' : ∀ u ∈ [t], w u = 0 := by
    intro u hu; simp at hu; subst hu; unfold w; rw [htv]; rfl
  refine ⟨(rep_iff _).2 (hR2.flat [t] ht hw' (BlockBalance.scanValue_fields p s' h).1),
    (fun hp => by rw [scanValue_clears_simpleKey p s' h] at hp; cases hp), ?_,
    fun _ _ => Or.inl (PreprocessIndentStable.scanValue_simpleKeyAllowed h)⟩
  intro k hkm hp
  rw [scanValue_preserves_simpleKeyStack p s' h, ← hst1,
    ← scanValuePrepare_preserves_simpleKeyStack (scanValueClearKey p)] at hkm
  rw [ht]; exact (hS2 k hkm hp).append [t] hw'

lemma RepInv_dispatchBlock (p : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchBlockIndicators p c = .ok (some s')) (hF : FlowSync p)
    (hP : Pre p) : RepInv s' := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at *)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact RepInv_scanBlockEntry p _ (by assumption) hF hP
    | exact RepInv_scanKey p _ (by assumption) hF hP
    | exact RepInv_scanValue p _ (by assumption) hF hP

/-! ## Document markers and directives -/

lemma RepInv_marker (p s' : ScannerState) (t : Positioned YamlToken) (hw : w t = 0)
    (ht : s'.tokens.toList = (unwindIndents p (-1)).tokens.toList ++ [t])
    (hi : s'.indents = (unwindIndents p (-1)).indents) (hk : s'.simpleKey.possible = false)
    (hst : s'.simpleKeyStack = p.simpleKeyStack) (ha : s'.simpleKeyAllowed = true)
    (hF : FlowSync p) (hnf : p.inFlow = false) (hP : Pre p) : RepInv s' :=
  ⟨(rep_iff _).2 ((hP.1.rep'.unwind (-1)).flat [t] ht
      (by intro u hu; simp at hu; subst hu; exact hw) hi),
    (fun hp => by rw [hk] at hp; cases hp),
    StackClean.ofEmpty (hst ▸ BlockBalance.stack_empty hF hnf), fun _ _ => Or.inl ha⟩

lemma scanDocumentEnd_tokens (s s' : ScannerState) (h : scanDocumentEnd s = .ok s') :
    s'.tokens.toList = (unwindIndents s (-1)).tokens.toList ++
      [⟨(unwindIndents s (-1)).currentPos, .documentEnd, (unwindIndents s (-1)).currentPos⟩] := by
  have hd := scanDocumentEnd_ok_dp s s' h
  unfold scanDocumentEnd at h
  simp only [hd, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advanceN_preserves_tokens, ScannerState.emit, ScannerState.currentPos]

lemma RepInv_scanDirective (p s' : ScannerState) (h : scanDirective p = .ok s') (hP : Pre p) :
    RepInv s' := by
  obtain ⟨hv, _, had⟩ := scanDirective_fields p s' h
  have hpre : ∀ i (hi : i < p.tokens.size) (h' : i < s'.tokens.size),
      s'.tokens[i] = p.tokens[i] := fun i hi _ => scanDirective_preserves_prefix p s' h i hi
  have hk := scanDirective_preserves_simpleKey p s' h
  have hst := scanDirective_preserves_simpleKeyStack p s' h
  have key : ∀ M : List YamlToken, vals s' = vals p ++ M → (∀ t ∈ M, BlockBalance.wt t = 0) →
      RepInv s' := fun M hv hM =>
    RepInv.ofFlat hP hv hM hpre (IndentStackBase.scanDirective_preserves_indents h)
      (fun hp => Or.inl ⟨hk ▸ hp, by rw [hk]⟩)
      (by rw [hst]; exact fun j hj hp => Or.inr ⟨j, hj, hp, rfl⟩)
      (fun _ _ => Or.inr (had.trans (scanDirective_allowDirectives h)))
  rcases hv with hv | ⟨d, hv, hd⟩
  · exact key [] (by simpa using hv) (by simp)
  · exact key [d] hv (by
      intro t ht; simp at ht; subst ht
      cases t <;> simp_all [isDirTok, BlockBalance.wt])

lemma RepInv_dispatchStructural (p : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchStructural p c = .ok (some s')) (hF : FlowSync p) (hP : Pre p) :
    RepInv s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, pure, Pure.pure, Except.pure] at h
  simp only [Except.bind] at h
  repeat (any_goals (split at h))
  any_goals contradiction
  all_goals (try simp only [Except.ok.injEq, Option.some.injEq] at h)
  any_goals contradiction
  all_goals (try subst_vars)
  all_goals first
    | exact RepInv_scanDirective _ _ (by assumption) hP
    | exact RepInv_marker p _ ⟨(unwindIndents p (-1)).currentPos, .documentStart,
        (unwindIndents p (-1)).currentPos⟩ rfl
        (by simp [scanDocumentStart, advanceN_preserves_tokens, ScannerState.emit,
          ScannerState.currentPos])
        (BlockBalance.scanDocumentStart_indents p) (scanDocumentStart_fields p).2.2.2.1
        (scanDocumentStart_fields p).2.2.2.2 rfl hF
        (by cases hfl : p.inFlow <;> simp_all) hP
    | exact RepInv_marker p _ _ rfl (scanDocumentEnd_tokens p _ (by assumption))
        (scanDocumentEnd_fields p _ (by assumption)).2.2.2.1
        (scanDocumentEnd_fields p _ (by assumption)).2.2.2.2.1
        (scanDocumentEnd_fields p _ (by assumption)).2.2.2.2.2
        (LineOpenGuard.scanDocumentEnd_simpleKeyAllowed (by assumption)) hF
        (by cases hfl : p.inFlow <;> simp_all) hP

/-! ## One step, the seed, every state of a scan -/

/-- One scanner step keeps the replay and its three side facts. -/
lemma RepInv_scanNextToken (s s' : ScannerState) (_hA : AllKeysValid s) (hD : DirInv s)
    (hF : FlowSync s) (hI : RepInv s) (h : scanNextToken s = .ok (some s')) : RepInv s' := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hF2 := FlowSync_preprocess s s2 c h_pre hF
  have hP2 := RepInv_preprocess s s2 c h_pre hD hF hI
  have hpk := preprocess_peek_eq s s2 c h_pre
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact RepInv_dispatchStructural s2 c _ (by assumption) hF2 hP2
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have hP3 : Pre (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split
      · exact Pre.congr (a := s2) rfl rfl rfl rfl rfl rfl rfl hP2
      · exact hP2
    have hF3 : FlowSync (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2) := by
      split <;> exact hF2
    have hpk3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).peek? =
          some c := by
      split <;> exact hpk
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      exact RepInv_dispatchFlow _ c _ (by assumption) hP3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact RepInv_dispatchBlock _ c _ (by assumption) hF3 hP3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact RepInv_dispatchContent _ c _ (by assumption) hpk3 hP3

/-- The step in the statement's own terms. -/
lemma indentReplay_step (s s' : ScannerState) (hA : AllKeysValid s) (hD : DirInv s)
    (hF : FlowSync s) (hI : RepInv s) (h : scanNextToken s = .ok (some s')) : IndentReplay s' :=
  (RepInv_scanNextToken s s' hA hD hF hI h).rep

lemma RepInv_seed (input : String) : RepInv (scanSeed input) ∧ FlowSync (scanSeed input) := by
  have h0 : RepInv ((ScannerState.mk' input).emit .streamStart) :=
    ⟨(rep_iff _).2 (by simp [Rep, ScannerState.mk', ScannerState.emit, replayL, act, ent]),
      (fun hp => by simp [ScannerState.mk', ScannerState.emit] at hp),
      (fun k hk => by simp [ScannerState.mk', ScannerState.emit] at hk), fun _ _ => Or.inl rfl⟩
  have hF0 := BlockBalance.FlowSync_init input
  have hal0 : ((ScannerState.mk' input).emit .streamStart).simpleKeyAllowed = true := rfl
  unfold scanSeed
  split
  · generalize (ScannerState.mk' input).emit .streamStart = s0 at *
    have ht := consumeBOM_preserves_tokens s0
    refine ⟨⟨?_, ?_, ?_, fun _ _ => Or.inl ?_⟩, ?_⟩
    · have := h0.rep'; rw [rep_iff]; unfold Rep at *
      rw [ht, consumeBOM_indents]; exact this
    · intro hp
      rw [consumeBOM_preserves_simpleKey] at hp
      rcases h0.key hp with hc | ⟨ha, hnf⟩
      · rw [ht, consumeBOM_preserves_simpleKey]; exact Or.inl hc
      · refine Or.inr ⟨?_, ?_⟩
        · simp only [ScannerState.consumeBOM, ScannerState.advance]
          repeat' split
          all_goals exact ha
        · simp only [ScannerState.consumeBOM, ScannerState.advance, ScannerState.inFlow] at hnf ⊢
          repeat' split
          all_goals exact hnf
    · have := h0.stack; unfold StackClean at *
      rw [ht, consumeBOM_preserves_simpleKeyStack]; exact this
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals exact hal0
    · unfold FlowSync at *
      simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals exact hF0
  · exact ⟨h0, hF0⟩

/-- The seed's levels are the sentinel alone. -/
lemma indentReplay_seed (input : String) : IndentReplay (scanSeed input) :=
  (RepInv_seed input).1.rep

lemma repInv_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    RepInv s ∧ FlowSync s := by
  induction path with
  | seed => exact RepInv_seed input
  | step hp h ih =>
    obtain ⟨hA, hD⟩ := Serialization.TraceOf.StreamBridge.dirInv_of_prefix hp
    exact ⟨RepInv_scanNextToken _ _ hA hD ih.2 ih.1 h, FlowSync_scanNextToken _ _ ih.2 h⟩

/-- At every state of a scan the levels are the sentinel and then the block starts not yet ended,
with their kinds and columns: the stream loop's fact about `indents`. -/
lemma indentReplay_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    IndentReplay s :=
  (repInv_of_prefix path).1.rep

/-! ## The pending-key slots, one per level -/

open Serialization.TraceOf.StreamBridge in
/-- The scanner-side bundle at every state of a scan. -/
lemma scanBundle_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    ScanBundle s := by
  induction path with
  | seed => exact (scanSeed_depth0 input).2.2.2
  | step _ h ih => exact ih.step h

/-- `pendingKeys` has one slot per level at every state of a scan (not read off the replay). -/
lemma pendingKeys_size_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    s.pendingKeys.size = s.indents.size :=
  (scanBundle_of_prefix path).sound.slots.1

end L4YAML.Proofs.IndentReplay

end Blanket
