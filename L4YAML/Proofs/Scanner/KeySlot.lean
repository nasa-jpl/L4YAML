/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Proofs.Scanner.StepFacts

@[expose] public section Blanket

/-!
# What stands behind a saved key's two slots

`saveSimpleKey` reserves two slots at `tokenIndex` and records the cursor.  `SlotOf` says what the tokens behind the
slots are: the first at the key's own position, the rest strictly behind it.  `KeySlot` is the statement along a scan;
a step keeps the stronger `Kept`, through `Ready` behind preprocessing.

Every index is a projection of the scanner state (`tokenIndex + 2`, `tokens.size`) or a surface position.

Adversarial rows: `P915`, `P919`, `P921` in `Tests/AdversarialInstantiation.lean`. -/

namespace L4YAML.Proofs.KeySlot

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates L4YAML.Proofs.CouplingBridge L4YAML.Proofs.CursorReplay
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed ContentStep MarkerStep IndicatorStep
  corr_of_prefix step_kind adOf)
open L4YAML.Proofs.ScannerPlainScalarValid (AllKeysPlaceholderInv)

/-! ### The statements -/

/-- `q` is strictly behind `p` in the text. -/
def Past (p q : YamlPos) : Prop := p.line < q.line ∨ p.line = q.line ∧ p.col < q.col

/-- What stands behind the two slots reserved for `k`: the token at `k`'s own position, no `?`, then only tokens
strictly behind it, up to the cursor's line; before that token is there, the cursor itself is at `k`. -/
def SlotOf (s : ScannerState) (k : SimpleKeyState) : Prop :=
  match s.tokens.toList.drop (k.tokenIndex + 2) with
  | [] => s.currentPos = k.pos
  | t :: ts => t.pos = k.pos ∧ t.val ≠ .key ∧ Past k.pos s.currentPos ∧
      ∀ u ∈ ts, Past k.pos u.pos ∧ u.pos.line ≤ s.line

/-- The saved key's slot, unless the next preprocessing saves again, and each stacked key's. -/
def KeySlot (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → SlotOf s s.simpleKey ∨ s.simpleKeyAllowed = true ∧ s.inFlow = false) ∧
    ∀ k ∈ s.simpleKeyStack.toList, k.possible = true → SlotOf s k

/-- The slot of `k` with its token there: the cursor has left `k`. -/
def Filled (s : ScannerState) (k : SimpleKeyState) : Prop := SlotOf s k ∧ k.tokenIndex + 2 < s.tokens.size

/-- What a step keeps: `KeySlot` with the token behind the slots there. -/
def Kept (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → Filled s s.simpleKey ∨ s.simpleKeyAllowed = true ∧ s.inFlow = false) ∧
    ∀ k ∈ s.simpleKeyStack.toList, k.possible = true → Filled s k

/-- Behind preprocessing: the saved key's slot with no exception, the cursor still at a fresh key, which was allowed. -/
def Ready (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → SlotOf s s.simpleKey ∧
      (s.simpleKey.tokenIndex + 2 < s.tokens.size ∨ s.simpleKeyAllowed = true)) ∧
    ∀ k ∈ s.simpleKeyStack.toList, k.possible = true → Filled s k

lemma Kept.keySlot {s : ScannerState} (h : Kept s) : KeySlot s :=
  ⟨fun hp => (h.1 hp).imp_left (·.1), fun k hk hp => (h.2 k hk hp).1⟩

lemma kept_seed (input : String) : Kept (scanSeed input) := by
  have hk : (scanSeed input).simpleKey.possible = false ∧ (scanSeed input).simpleKeyStack = #[] := by
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨fun hp => ?_, fun k hm => ?_⟩
  · rw [hk.1] at hp; cases hp
  · rw [hk.2] at hm; cases hm

/-! ### The cursor's order -/

/-- `q` is at `p` or behind it in the text. -/
def Upto (p q : YamlPos) : Prop := p.line < q.line ∨ p.line = q.line ∧ p.col ≤ q.col

lemma Past.upto {a b c : YamlPos} (h : Past a b) (h' : Upto b c) : Past a c := by
  unfold Past Upto at *; omega

/-- The cursor of a state is the input's at its offset: `cursor_of_prefix`'s reading, for a state inside a step too. -/
def At (input : String) (s : ScannerState) : Prop :=
  ∃ pre rest, input.toList = pre ++ rest ∧ listByteSize pre = s.offset ∧
    ¬ (pre.getLast? = some '\r' ∧ rest.head? = some '\n') ∧ (pre = [] → rest.head? ≠ some '\uFEFF') ∧
    s.line = lineBreaks pre ∧ s.col = colOf (stripBOM pre)

lemma at_of_corr {input : String} {s : ScannerState} {sp : SurfPos} (hc : CursorInv s)
    (hcorr : ScannerSurfCorr s sp) (hi : s.input = input) : At input s := by
  obtain ⟨-, pre, rest, hs, ho, hb, hcol⟩ := hc
  obtain ⟨q, hq, hqo⟩ := hcorr.input_prefix
  obtain rfl : pre = q := prefix_unique (hs.symm.trans hq) (ho.trans hqo.symm)
  obtain ⟨-, -, -, hl, hx, -⟩ := hcorr.line_col pre hq
  obtain rfl : rest = sp.chars := List.append_cancel_left (hs.symm.trans hq)
  exact ⟨pre, _, hi ▸ hq, ho, hx, hb, hl, hcol⟩

/-- A later offset is a later cursor. -/
lemma At.past {input : String} {a b : ScannerState} (ha : At input a) (hb : At input b)
    (h : a.offset < b.offset) : Past a.currentPos b.currentPos := by
  obtain ⟨p, r, hp, hpo, hx, hbom, hl, hc⟩ := ha
  obtain ⟨q, r', hq, hqo, -, -, hl', hc'⟩ := hb
  obtain ⟨m, rfl⟩ : ∃ m, q = p ++ m := by
    have := List.prefix_or_prefix_of_prefix (l₃ := input.toList) ⟨r, hp.symm⟩ ⟨r', hq.symm⟩
    rcases this with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, rfl⟩
    · rw [listByteSize_append] at hpo; omega
  obtain rfl : r = m ++ r' := List.append_cancel_left (by rw [← hp, hq, List.append_assoc])
  have hm : m ≠ [] := by rintro rfl; simp at hqo; omega
  show a.line < b.line ∨ a.line = b.line ∧ a.col < b.col
  rw [hl, hl', hc, hc']
  by_cases hbr : ∃ ch ∈ m, isLineBreakProp ch
  · exact .inl (lineBreaks_lt_of_break p m hbr (fun h => hx ⟨h.1, by
      cases m with
      | nil => exact absurd rfl hm
      | cons x xs => simpa using h.2⟩))
  · have hno : ∀ ch ∈ m, (ch == '\n' || ch == '\r') = false := fun ch hm' => by
      cases hch : (ch == '\n' || ch == '\r') with
      | false => rfl
      | true => exact absurd ⟨ch, hm', by simpa [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] using hch⟩ hbr
    have hs : stripBOM (p ++ m) = stripBOM p ++ m := by
      match p, m, hm, hbom with
      | [], x :: xs, _, hbom =>
        have : x ≠ '\uFEFF' := by simpa using hbom rfl
        unfold stripBOM; split <;> simp_all
      | y :: ys, _, _, _ => unfold stripBOM; split <;> simp_all
    have := lineBreaks_le_append p m
    have hlen : 0 < m.length := List.length_pos_iff.mpr hm
    rw [hs, colOf_append _ _ hno]; omega

lemma At.upto {input : String} {a b : ScannerState} (ha : At input a) (hb : At input b)
    (h : a.offset ≤ b.offset) : Upto a.currentPos b.currentPos := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact (ha.past hb h).imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩
  · obtain ⟨p, r, hp, hpo, -, -, hl, hc⟩ := ha
    obtain ⟨q, r', hq, hqo, -, -, hl', hc'⟩ := hb
    obtain rfl : p = q := prefix_unique (hp.symm.trans hq) (by omega)
    exact .inr ⟨hl.trans hl'.symm, Nat.le_of_eq (hc.trans hc'.symm)⟩

/-! ### A slot under a push and a cursor move -/

lemma slotOf_nil {s : ScannerState} {k : SimpleKeyState} (h : s.tokens.size ≤ k.tokenIndex + 2) :
    SlotOf s k ↔ s.currentPos = k.pos := by
  unfold SlotOf; rw [List.drop_eq_nil_of_le (by simpa using h)]

lemma slotOf_cons {s : ScannerState} {k : SimpleKeyState} (h : k.tokenIndex + 2 < s.tokens.size) :
    ∃ t ts, s.tokens.toList.drop (k.tokenIndex + 2) = t :: ts ∧ (SlotOf s k ↔ t.pos = k.pos ∧ t.val ≠ .key ∧
      Past k.pos s.currentPos ∧ ∀ u ∈ ts, Past k.pos u.pos ∧ u.pos.line ≤ s.line) := by
  match hd : s.tokens.toList.drop (k.tokenIndex + 2) with
  | [] => rw [List.drop_eq_nil_iff] at hd; simp at hd; omega
  | t :: ts => exact ⟨t, ts, rfl, by unfold SlotOf; rw [hd]⟩

lemma Upto.line {p q : YamlPos} (h : Upto p q) : p.line ≤ q.line := by unfold Upto at h; omega

/-- A filled slot under tokens appended at the cursor or behind it. -/
lemma Filled.append {s s' : ScannerState} {k : SimpleKeyState} {m : List (Positioned YamlToken)} (h : Filled s k)
    (ht : s'.tokens.toList = s.tokens.toList ++ m) (hm : ∀ u ∈ m, Upto s.currentPos u.pos ∧ u.pos.line ≤ s'.line)
    (hc : Upto s.currentPos s'.currentPos) : Filled s' k := by
  have hsz : k.tokenIndex + 2 < s'.tokens.size := by
    have := congrArg List.length ht; simp at this; have := h.2; omega
  obtain ⟨t, ts, hd, hiff⟩ := slotOf_cons h.2
  obtain ⟨t', ts', hd', hiff'⟩ := slotOf_cons hsz
  rw [ht, List.drop_append_of_le_length (by simpa using Nat.le_of_lt h.2), hd] at hd'
  cases hd'
  obtain ⟨h1, h2, h3, h4⟩ := hiff.1 h.1
  refine ⟨hiff'.2 ⟨h1, h2, h3.upto hc, fun v hv => ?_⟩, hsz⟩
  rcases List.mem_append.1 hv with hv | hv
  · exact ⟨(h4 v hv).1, Nat.le_trans (h4 v hv).2 hc.line⟩
  · exact ⟨h3.upto (hm v hv).1, (hm v hv).2⟩

lemma Upto.rfl {p : YamlPos} : Upto p p := .inr ⟨Eq.refl _, Nat.le_refl _⟩

/-- A filled slot under a cursor move. -/
lemma Filled.move {s s' : ScannerState} {k : SimpleKeyState} (h : Filled s k) (ht : s'.tokens = s.tokens)
    (hc : Upto s.currentPos s'.currentPos) : Filled s' k :=
  h.append (m := []) (by simp [ht]) (fun _ h => nomatch h) hc

/-- A filled slot under a token pushed at the cursor. -/
lemma Filled.push {s s' : ScannerState} {k : SimpleKeyState} {u : Positioned YamlToken} (h : Filled s k)
    (ht : s'.tokens = s.tokens.push u) (hu : u.pos = s.currentPos) (hc : Upto s.currentPos s'.currentPos) :
    Filled s' k :=
  h.append (m := [u]) (by simp [ht]) (fun v hv => by
    obtain rfl : v = u := by simpa using hv
    exact ⟨hu ▸ .rfl, by rw [hu]; exact hc.line⟩) hc

/-- The first token behind the two slots: pushed at the key's position, the cursor moving past it. -/
lemma SlotOf.first {s s' : ScannerState} {k : SimpleKeyState} {u : Positioned YamlToken} (h : SlotOf s k)
    (hb : k.tokenIndex + 2 = s.tokens.size) (ht : s'.tokens = s.tokens.push u) (hu : u.pos = s.currentPos)
    (hv : u.val ≠ .key) (hc : Past s.currentPos s'.currentPos) : Filled s' k := by
  have hsz : k.tokenIndex + 2 < s'.tokens.size := by rw [ht, Array.size_push]; omega
  obtain ⟨t', ts', hd', hiff'⟩ := slotOf_cons hsz
  rw [ht, Array.toList_push, List.drop_append_of_le_length (by simp [hb]),
    List.drop_eq_nil_of_le (by simp [hb])] at hd'
  cases hd'
  have hk := (slotOf_nil (Nat.le_of_eq hb.symm)).1 h
  exact ⟨hiff'.2 ⟨hu.trans hk, hv, hk ▸ hc, fun _ h => nomatch h⟩, hsz⟩

/-! ### Preprocessing -/

/-- An unwind pushes its `blockEnd`s at the cursor and leaves the cursor. -/
lemma unwind_at (col : Int) : ∀ (fuel : Nat) (s : ScannerState), ∃ ends : List (Positioned YamlToken),
    (unwindIndentsLoop s col fuel).tokens.toList = s.tokens.toList ++ ends ∧
      (∀ t ∈ ends, t.pos = s.currentPos) ∧ (unwindIndentsLoop s col fuel).currentPos = s.currentPos := by
  intro fuel
  induction fuel with
  | zero => intro s; exact ⟨[], by simp [unwindIndentsLoop], by simp, by simp [unwindIndentsLoop]⟩
  | succ f ih =>
    intro s
    unfold unwindIndentsLoop
    split
    · obtain ⟨ends, hM, hall, hc⟩ := ih { s.emit .blockEnd with
        indents := (s.emit .blockEnd).indents.pop, pendingKeys := (s.emit .blockEnd).pendingKeys.pop }
      refine ⟨{ pos := s.currentPos, val := .blockEnd } :: ends, by rw [hM]; simp [ScannerState.emit], ?_, hc⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · rfl
      · exact hall t ht
    · exact ⟨[], by simp, by simp, rfl⟩

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.EntryBoundaryLayout in
/-- **Preprocessing**: the cursor moves on, the unwind and the save push at it; a saved key's slot is the cursor. -/
lemma Kept.preprocess {input : String} {s p : ScannerState} {c : Char} (h : Kept s) (hs : At input s)
    (hp : At input p) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) : Ready p := by
  have hge := preprocess_offset_ge s p c hpre
  obtain ⟨u, w, hw, rfl, hu⟩ := preprocess_save_elim hpre
  have hcur : (closeStaleExplicitKey (saveSimpleKey u)).currentPos = u.currentPos := by
    rcases L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_cases (saveSimpleKey u) with e | ⟨_, _, e⟩ <;>
      rw [e] <;> unfold saveSimpleKey <;> (repeat' split) <;> rfl
  have hup : Upto s.currentPos u.currentPos := hcur ▸ hs.upto hp hge
  obtain ⟨m, hm, hpos, hk, hst, hal, hf⟩ : ∃ m, u.tokens.toList = s.tokens.toList ++ m ∧
      (∀ t ∈ m, t.pos = u.currentPos) ∧ u.simpleKey = s.simpleKey ∧ u.simpleKeyStack = s.simpleKeyStack ∧
      (s.simpleKeyAllowed = true → u.simpleKeyAllowed = true) ∧ u.flowLevel = s.flowLevel := by
    have hw' := fun ha => skipToContent_simpleKeyAllowed_mono s w ha hw
    rcases hu with rfl | rfl
    · exact ⟨[], by rw [skipToContent_preserves_tokens _ _ hw]; simp, by simp,
        skipToContent_preserves_simpleKey _ _ hw, skipToContent_preserves_simpleKeyStack _ _ hw, hw',
        skipToContent_preserves_flowLevel _ _ hw⟩
    · obtain ⟨m, hm, hall, hc⟩ := unwind_at w.col w.indents.size w
      exact ⟨m, by rw [← skipToContent_preserves_tokens _ _ hw]; exact hm, fun t ht => (hall t ht).trans hc.symm,
        (unwindIndents_preserves_simpleKey _ _).trans (skipToContent_preserves_simpleKey _ _ hw),
        (unwindIndents_preserves_simpleKeyStack _ _).trans (skipToContent_preserves_simpleKeyStack _ _ hw),
        fun ha => (unwindIndents_preserves_simpleKeyAllowed _ _).trans (hw' ha),
        (unwindIndents_preserves_flowLevel _ _).trans (skipToContent_preserves_flowLevel _ _ hw)⟩
  have hfill : ∀ k, Filled s k → Filled u k := fun k hk =>
    hk.append hm (fun t ht => by rw [hpos t ht]; exact ⟨hup, Nat.le_refl _⟩) hup
  have hstk : ∀ k ∈ u.simpleKeyStack.toList, k.possible = true → Filled u k :=
    fun k hk hpos => hfill k (h.2 k (hst ▸ hk) hpos)
  have hkey : u.simpleKey.possible = true → Filled u u.simpleKey ∨ u.simpleKeyAllowed = true ∧ u.inFlow = false :=
    by rw [hk]; exact fun hp => (h.1 hp).imp (hfill _) fun h => ⟨hal h.1, by
      simpa only [ScannerState.inFlow, hf] using h.2⟩
  suffices Ready (saveSimpleKey u) by
    rcases L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_cases (saveSimpleKey u) with e | ⟨_, _, e⟩ <;>
      rw [e] <;> exact this
  unfold saveSimpleKey
  split
  · rename_i he
    simp only [Bool.and_eq_true] at he
    exact ⟨fun hk => ((hkey hk).resolve_right (by simp [he.1])).imp_right .inl, hstk⟩
  split
  · rename_i ha
    refine ⟨fun _ => ⟨(slotOf_nil (by simp)).2 rfl, .inr ha⟩, fun k hk hpos => (hstk k hk hpos).append
      (m := [⟨u.currentPos, .placeholder, u.currentPos⟩, ⟨u.currentPos, .placeholder, u.currentPos⟩]) (by simp)
      (fun t ht => ?_) .rfl⟩
    have : t.pos = u.currentPos := by rcases List.mem_cons.1 ht with rfl | ht; · rfl
                                      · simp at ht; rw [ht]
    rw [this]; exact ⟨.rfl, Nat.le_refl _⟩
  · rename_i ha
    exact ⟨fun hk => ((hkey hk).resolve_right (by simp [ha])).imp_right .inl, hstk⟩

/-! ### The step arms, behind preprocessing -/

/-- A content step moves the cursor. -/
lemma content_offset {s p s' : ScannerState} {c : Char} (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ContentStep p s' c) : p.offset < s'.offset := by
  obtain ⟨-, hdoc, hd⟩ := hc
  have hm := L4YAML.Proofs.ScannerCorrectness.preprocess_hasMore s p c hpre
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hpre
  have key : ∀ q : ScannerState, q.offset = p.offset → q.inputEnd = p.inputEnd → q.peek? = some c →
      (q.col = 0 → atDocumentBoundary q = false) → scanNextToken_dispatchContent q c = .ok s' →
      p.offset < s'.offset := fun q ho he hk hb hq => by
    have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_offset_gt q s' c (by omega) hk (by
      cases h0 : q.col == 0 with
      | false => rfl
      | true => simpa using hb (by simpa using h0)) hq
    omega
  by_cases ha : p.allowDirectives = true
  · simp only [ha, ite_true] at hd hdoc; exact key _ (by rfl) (by rfl) (by exact hpk) (by exact hdoc) hd
  · simp only [ha] at hd hdoc; exact key _ rfl rfl hpk hdoc hd

/-- **A token pushed at the cursor**, the cursor moving past it: every key the state keeps, saved or stacked,
out of the saved key and the stack in front, has its slot filled. -/
lemma Ready.arm {p s' : ScannerState} {u : Positioned YamlToken} (h : Ready p)
    (hb : p.simpleKey.possible = true → p.simpleKey.tokenIndex + 2 ≤ p.tokens.size)
    (ht : s'.tokens = p.tokens.push u) (hu : u.pos = p.currentPos) (hv : u.val ≠ .key)
    (hc : Past p.currentPos s'.currentPos)
    (hk : s'.simpleKey.possible = true → ∃ k, (k = p.simpleKey ∨ k ∈ p.simpleKeyStack.toList) ∧
      k.possible = true ∧ s'.simpleKey.tokenIndex = k.tokenIndex ∧ s'.simpleKey.pos = k.pos)
    (hst : ∀ k ∈ s'.simpleKeyStack.toList, k = p.simpleKey ∨ k ∈ p.simpleKeyStack.toList) : Kept s' := by
  have hup : Upto p.currentPos s'.currentPos := hc.imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩
  have hf : ∀ k, k = p.simpleKey ∨ k ∈ p.simpleKeyStack.toList → k.possible = true → Filled s' k := by
    rintro k (rfl | hk) hpos
    · rcases Nat.lt_or_eq_of_le (hb hpos) with hlt | heq
      · exact Filled.push ⟨(h.1 hpos).1, hlt⟩ ht hu hup
      · exact (h.1 hpos).1.first heq ht hu hv hc
    · exact (h.2 k hk hpos).push ht hu hup
  refine ⟨fun hpos => .inl ?_, fun k hk hpos => hf k (hst k hk) hpos⟩
  obtain ⟨k, hk, hkp, hi, hq⟩ := hk hpos
  have := hf k hk hkp
  unfold Filled SlotOf at this ⊢
  rw [hi, hq]; exact this

/-- **The content arm**: the token is pushed at the cursor, which moves past it; a fresh key's slot is filled. -/
lemma Ready.content {input : String} {p s' : ScannerState} {c : Char} (h : Ready p)
    (hb : p.simpleKey.possible = true → p.simpleKey.tokenIndex + 2 ≤ p.tokens.size)
    (hp : At input p) (hs : At input s') (hlt : p.offset < s'.offset) (hc : ContentStep p s' c) : Kept s' := by
  obtain ⟨-, -, hd⟩ := hc
  obtain ⟨t, ht, htok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hd
  have hst := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_simpleKeyStack _ c s' hd
  have hkey := (L4YAML.Proofs.DocStartLiveInv.dispatchContent_live _ c s' hd).2
  have htok' : s'.tokens = p.tokens.push { pos := p.currentPos, val := t } := by rw [htok]; split <;> rfl
  have hst' : s'.simpleKeyStack = p.simpleKeyStack := by rw [hst]; split <;> rfl
  refine h.arm hb htok' rfl (by rintro rfl; simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at ht)
    (hp.past hs hlt) (fun hk => ?_) (fun k hk => .inr (hst' ▸ hk))
  obtain ⟨hk0, hidx, hpos⟩ := hkey hk
  exact ⟨_, .inl rfl, by revert hk0; split <;> exact id, by rw [hidx]; split <;> rfl, by rw [hpos]; split <;> rfl⟩

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
  L4YAML.Proofs.EntryBoundaryLayout in
/-- A directive pushes its token at the cursor, or none and leaves the key allowed as it was. -/
lemma directive_slot {p s' : ScannerState} (h : scanDirective p = .ok s') :
    (s'.tokens = p.tokens ∧ s'.simpleKeyAllowed = p.simpleKeyAllowed) ∨
      ∃ d, s'.tokens = p.tokens.push { pos := p.currentPos, val := d } ∧ d ≠ .key := by
  have hn : ∀ (s : ScannerState) (n : String) (fuel : Nat),
      (collectDirectiveNameLoop s n fuel).snd.simpleKeyAllowed = s.simpleKeyAllowed := fun s n fuel => by
    induction fuel generalizing s n with
    | zero => unfold collectDirectiveNameLoop; rfl
    | succ fuel' ih =>
      unfold collectDirectiveNameLoop; split
      · split
        · rw [ih]; exact advance_preserves_simpleKeyAllowed s
        · rfl
      · rfl
  have push : ∀ (q : ScannerState) (d : YamlToken), q.tokens = p.tokens → d ≠ .key →
      ∃ d', (q.emitAt p.currentPos d).tokens = p.tokens.push { pos := p.currentPos, val := d' } ∧ d' ≠ .key :=
    fun q d hq hd => ⟨d, by simp [ScannerState.emitAt, hq], hd⟩
  unfold scanDirective at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · split at h
      · rename_i s_inner h_inner
        have h_eq := Except.ok.inj h; subst h_eq
        right
        simp only [skipToEndOfLine_preserves_tokens]
        unfold scanYamlDirective at h_inner
        simp only [bind, Except.bind] at h_inner
        split at h_inner <;> try contradiction
        repeat (any_goals (split at h_inner))
        all_goals (try contradiction)
        all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
        all_goals exact push _ _ (by simp [skipWhitespace_preserves_tokens,
          collectVersionMinorLoop_preserves_tokens, collectVersionMajorLoop_preserves_tokens,
          collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]) (by simp)
      · contradiction
    · split at h
      · split at h
        · rename_i s_inner h_inner
          have h_eq := Except.ok.inj h; subst h_eq
          right
          simp only [skipToEndOfLine_preserves_tokens]
          unfold scanTagDirective at h_inner
          dsimp only [] at h_inner
          simp only [bind, Except.bind] at h_inner
          split at h_inner
          · contradiction
          split at h_inner
          · contradiction
          split at h_inner <;> try (split at h_inner <;> try contradiction)
          all_goals (try contradiction)
          all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
          all_goals exact push _ _ (by simp [collectTagPrefixLoop_preserves_tokens,
            skipWhitespace_preserves_tokens, collectTagHandleDirectiveLoop_preserves_tokens,
            collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]) (by simp)
        · contradiction
      · simp only [Except.ok.injEq] at h; subst h
        exact .inl ⟨by simp [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
            collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens],
          by simp [skipToEndOfLine_preserves_simpleKeyAllowed, skipWhitespace_preserves_simpleKeyAllowed, hn,
            advance_preserves_simpleKeyAllowed]⟩

/-- **The directive arm**: a directive's token fills a fresh key's slot; a reserved directive pushes none, and the
key stays allowed outside flow. -/
lemma Ready.directive {input : String} {p s' : ScannerState} (h : Ready p)
    (hb : p.simpleKey.possible = true → p.simpleKey.tokenIndex + 2 ≤ p.tokens.size)
    (hp : At input p) (hs : At input s') (hlt : p.offset < s'.offset) (hfl : s'.inFlow = false)
    (hd : scanDirective p = .ok s') : Kept s' := by
  have hkey := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_simpleKey p s' hd
  have hst := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_simpleKeyStack p s' hd
  have hpast := hp.past hs hlt
  have hup : Upto p.currentPos s'.currentPos := hpast.imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩
  rcases directive_slot hd with ⟨htok, hska⟩ | ⟨d, htok, hdk⟩
  · rw [Kept, hkey, hst]
    refine ⟨fun hk => ?_, fun k hk hpos => (h.2 k hk hpos).move htok hup⟩
    rcases (h.1 hk).2 with hlt' | ha
    · exact .inl (Filled.move ⟨(h.1 hk).1, hlt'⟩ htok hup)
    · exact .inr ⟨hska.trans ha, hfl⟩
  · exact h.arm hb htok rfl hdk hpast (fun hk => ⟨_, .inl rfl, hkey ▸ hk, by rw [hkey], by rw [hkey]⟩)
      (fun k hk => .inr (hst ▸ hk))

open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness in
/-- **The flow arm**: `[` and `{` stack the saved key behind their token, `]` and `}` restore one, `,` drops it. -/
lemma Ready.flow {q s' : ScannerState} {c : Char} (h : Ready q)
    (hb : q.simpleKey.possible = true → q.simpleKey.tokenIndex + 2 ≤ q.tokens.size)
    (hc : Past q.currentPos s'.currentPos) (hf : scanNextToken_dispatchFlowIndicators q c = .ok (some s')) :
    Kept s' := by
  have hback : ∀ k : SimpleKeyState, (q.simpleKeyStack.back?.getD {}) = k → k.possible = true →
      k ∈ q.simpleKeyStack.toList := fun k hk hp => by
    cases hbk : q.simpleKeyStack.back? with
    | none => rw [hbk] at hk; subst hk; cases hp
    | some v => rw [hbk] at hk; subst hk; exact Array.mem_toList_iff.2 (Array.mem_of_back? hbk)
  rcases L4YAML.Proofs.StepFacts.flow_elim hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, hx⟩
  · exact h.arm hb (scanFlowSequenceStart_tokens q) rfl (by simp) hc (fun hk => by
      rw [show (scanFlowSequenceStart q).simpleKey = { possible := false } from advance_preserves_simpleKey _] at hk
      cases hk) (fun k hk => by
      rw [show (scanFlowSequenceStart q).simpleKeyStack = q.simpleKeyStack.push q.simpleKey from
        congrArg (·.push q.simpleKey) (advance_preserves_simpleKeyStack _)] at hk
      simpa [or_comm] using hk)
  · exact h.arm hb (u := ⟨q.currentPos, .flowSequenceEnd, q.currentPos⟩)
      (by simp [scanFlowSequenceEnd, advance_preserves_tokens, ScannerState.emit]) rfl (by simp) hc
      (fun hk => ⟨_, .inr (hback _ rfl hk), hk, rfl, rfl⟩) (fun k hk => by
      rw [show (scanFlowSequenceEnd q).simpleKeyStack = q.simpleKeyStack.pop from
        congrArg (·.pop) (advance_preserves_simpleKeyStack _)] at hk
      rw [Array.toList_pop] at hk; exact .inr (List.dropLast_subset _ hk))
  · exact h.arm hb (scanFlowMappingStart_tokens q) rfl (by simp) hc (fun hk => by
      rw [show (scanFlowMappingStart q).simpleKey = { possible := false } from advance_preserves_simpleKey _] at hk
      cases hk) (fun k hk => by
      rw [show (scanFlowMappingStart q).simpleKeyStack = q.simpleKeyStack.push q.simpleKey from
        congrArg (·.push q.simpleKey) (advance_preserves_simpleKeyStack _)] at hk
      simpa [or_comm] using hk)
  · exact h.arm hb (u := ⟨q.currentPos, .flowMappingEnd, q.currentPos⟩)
      (by simp [scanFlowMappingEnd, advance_preserves_tokens, ScannerState.emit]) rfl (by simp) hc
      (fun hk => ⟨_, .inr (hback _ rfl hk), hk, rfl, rfl⟩) (fun k hk => by
      rw [show (scanFlowMappingEnd q).simpleKeyStack = q.simpleKeyStack.pop from
        congrArg (·.pop) (advance_preserves_simpleKeyStack _)] at hk
      rw [Array.toList_pop] at hk; exact .inr (List.dropLast_subset _ hk))
  · exact h.arm hb (scanFlowEntry_tokens hx) rfl (by simp) hc
      (fun hk => by rw [scanFlowEntry_clears_simpleKey q s' hx] at hk; cases hk)
      (fun k hk => .inr (scanFlowEntry_preserves_simpleKeyStack q s' hx ▸ hk))

open L4YAML.Proofs.ScannerCorrectness in
/-- **The marker arm**: `---` and `...` push the unwind's `blockEnd`s and their token at the cursor, and drop
the saved key. -/
lemma Ready.marker {p s' : ScannerState} (h : Ready p) (hc : Upto p.currentPos s'.currentPos)
    (hm : MarkerStep p s') : Kept s' := by
  have key : ∀ d, s'.tokens.toList = (unwindIndents p (-1)).tokens.toList ++
      [⟨(unwindIndents p (-1)).currentPos, d, (unwindIndents p (-1)).currentPos⟩] →
      s'.simpleKey.possible = false → s'.simpleKeyStack = p.simpleKeyStack → Kept s' := fun d ht hk hst => by
    obtain ⟨ends, he, hall, hcur⟩ := unwind_at (-1) p.indents.size p
    refine ⟨fun hp => absurd hp (by simp [hk]), fun k hkm hpos => (h.2 k (hst ▸ hkm) hpos).append
      (m := ends ++ [⟨p.currentPos, d, p.currentPos⟩]) ?_ (fun u hu => ?_) hc⟩
    · rw [ht, show (unwindIndents p (-1)).tokens.toList = _ from he,
        show (unwindIndents p (-1)).currentPos = _ from hcur, List.append_assoc]
    · have : u.pos = p.currentPos := by
        rcases List.mem_append.1 hu with hu | hu
        · exact hall u hu
        · rw [List.mem_singleton.1 hu]
      rw [this]; exact ⟨.rfl, hc.line⟩
  rcases hm with ⟨-, rfl⟩ | ⟨-, he⟩
  · exact key .documentStart (by
      simp only [scanDocumentStart, advanceN_preserves_tokens, ScannerState.emit, Array.toList_push]; rfl)
      (L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).2.2.2.1
      (L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).2.2.2.2
  · exact key .documentEnd (L4YAML.Proofs.IndentReplay.scanDocumentEnd_tokens p s' he)
      (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p s' he).2.2.2.2.1
      (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p s' he).2.2.2.2.2

/-! ### The block indicators -/

/-- **Tokens pushed at the cursor**, the cursor moving past them, the stack kept: a key still saved is one the
next preprocessing saves again.  The `-` and `?` arms' form; `m` is the pushed tokens. -/
lemma Ready.block {p s' : ScannerState} {m : List (Positioned YamlToken)} (h : Ready p)
    (ht : s'.tokens.toList = p.tokens.toList ++ m) (hm : ∀ v ∈ m, v.pos = p.currentPos)
    (hc : Past p.currentPos s'.currentPos)
    (hk : s'.simpleKey.possible = true → s'.simpleKeyAllowed = true ∧ s'.inFlow = false)
    (hst : s'.simpleKeyStack = p.simpleKeyStack) : Kept s' := by
  have hup : Upto p.currentPos s'.currentPos := hc.imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩
  exact ⟨fun hp => .inr (hk hp), fun k hkm hpos => (h.2 k (hst ▸ hkm) hpos).append ht
    (fun v hv => by rw [hm v hv]; exact ⟨.rfl, hup.line⟩) hup⟩

/-- A block indicator moves the cursor past itself. -/
lemma past_emit {r m s' : ScannerState} {t : YamlToken} {c : Char} (hpk : m.peek? = some c) (h1 : c ≠ '\n')
    (h2 : c ≠ '\r') (hm : m.currentPos = r.currentPos) (hs : s'.currentPos = (m.emit t).advance.currentPos) :
    Past r.currentPos s'.currentPos := by
  obtain ⟨-, hl, hcol, -⟩ := L4YAML.Proofs.StepFacts.advance_at (s := m.emit t) hpk h1 h2
  rw [hs, ← hm]
  exact .inr ⟨hl.symm, by show m.col < (m.emit t).advance.col; rw [hcol]; exact Nat.lt_succ_self _⟩

open L4YAML.Proofs.ScannerCorrectness in
/-- **A `-` or a `?`**: the level it opens (`r`) and its token stand at the cursor, which moves past them. -/
lemma Ready.entry {p r s' : ScannerState} {t : YamlToken} {c : Char} (h : Ready p) (hpk : p.peek? = some c)
    (h1 : c ≠ '\n') (h2 : c ≠ '\r') (hr : r = pushSequenceIndent p p.col ∨ r = pushMappingIndent p p.col ∨ r = p)
    (ht : s'.tokens = (r.emit t).tokens) (hc : s'.currentPos = (r.emit t).advance.currentPos)
    (hk : s'.simpleKey.possible = true → s'.simpleKeyAllowed = true ∧ s'.inFlow = false)
    (hst : s'.simpleKeyStack = p.simpleKeyStack) : Kept s' := by
  have hlv : r.currentPos = p.currentPos ∧ r.peek? = p.peek? ∧
      ∃ m, r.tokens.toList = p.tokens.toList ++ m ∧ ∀ v ∈ m, v.pos = p.currentPos := by
    rcases hr with rfl | rfl | rfl
    · unfold pushSequenceIndent; split
      · exact ⟨rfl, rfl, [⟨p.currentPos, .blockSequenceStart, p.currentPos⟩], by simp [ScannerState.emit], by simp⟩
      · exact ⟨rfl, rfl, [], by simp, by simp⟩
    · unfold pushMappingIndent; split
      · exact ⟨rfl, rfl, [⟨p.currentPos, .blockMappingStart, p.currentPos⟩], by simp [ScannerState.emit], by simp⟩
      · exact ⟨rfl, rfl, [], by simp, by simp⟩
    · exact ⟨rfl, rfl, [], by simp, by simp⟩
  obtain ⟨hcur, hpeek, m, hm, hall⟩ := hlv
  refine h.block (m := m ++ [⟨p.currentPos, t, p.currentPos⟩]) ?_ (fun v hv => ?_)
    (past_emit (t := t) (hpeek.trans hpk) h1 h2 hcur hc) hk hst
  · rw [ht, ← List.append_assoc, ← hm, ← hcur]; simp [ScannerState.emit]
  · rcases List.mem_append.1 hv with hv | hv
    · exact hall v hv
    · rw [List.mem_singleton.1 hv]

open L4YAML.Proofs.ScannerCorrectness in
/-- **The `-`**: a key still saved is saved again, a key being allowed outside flow. -/
lemma Ready.dash {p s' : ScannerState} (h : Ready p) (hpk : p.peek? = some '-') (hnf : p.inFlow = false)
    (hd : scanBlockEntry p = .ok s') : Kept s' := by
  refine h.entry (t := .blockEntry) hpk (by decide) (by decide) (.inl rfl)
    (by rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens p s' hd]; simp [hnf]) ?_ (fun _ =>
    ⟨L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd, ?_⟩)
    (scanBlockEntry_preserves_simpleKeyStack p s' hd)
  · unfold scanBlockEntry at hd; simp only [bind, Except.bind, hnf] at hd
    repeat (any_goals (split at hd))
    all_goals (try contradiction)
    all_goals (simp only [Except.ok.injEq] at hd; subst hd; rfl)
  · unfold ScannerState.inFlow at hnf ⊢; rw [scanBlockEntry_preserves_flowLevel p s' hd]; exact hnf

open L4YAML.Proofs.ScannerCorrectness in
/-- **The `?`**: the saved key is dropped. -/
lemma Ready.question {p s' : ScannerState} (h : Ready p) (hpk : p.peek? = some '?')
    (hd : scanKey p = .ok s') : Kept s' := by
  have hk : s'.simpleKey.possible = true → s'.simpleKeyAllowed = true ∧ s'.inFlow = false := fun hk =>
    absurd hk (by simp [scanKey_clears_simpleKey p s' hd])
  have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens p s' hd
  have hst := scanKey_preserves_simpleKeyStack p s' hd
  rcases Bool.eq_false_or_eq_true p.inFlow with hf | hf
  · refine h.entry (t := .key) hpk (by decide) (by decide) (.inr (.inr rfl)) (by rw [ht]; simp [hf]) ?_ hk hst
    unfold scanKey at hd; simp only [bind, Except.bind, hf] at hd
    repeat (any_goals (split at hd))
    all_goals (try contradiction)
    all_goals (simp only [Except.ok.injEq] at hd; subst hd; rfl)
  · refine h.entry (t := .key) hpk (by decide) (by decide) (.inr (.inl rfl)) (by rw [ht]; simp [hf]) ?_ hk hst
    unfold scanKey at hd; simp only [bind, Except.bind, hf] at hd
    repeat (any_goals (split at hd))
    all_goals (try contradiction)
    all_goals (simp only [Except.ok.injEq] at hd; subst hd; rfl)

/-- A filled slot under a write behind its first token, at a position behind the key's. -/
lemma Filled.set {s s' : ScannerState} {k : SimpleKeyState} {i : Nat} {v : Positioned YamlToken} (h : Filled s k)
    (hi : k.tokenIndex + 2 < i) (ht : s'.tokens = s.tokens.setIfInBounds i v)
    (hv : Past k.pos v.pos ∧ v.pos.line ≤ s.line) (hc : s'.currentPos = s.currentPos) (hl : s'.line = s.line) :
    Filled s' k := by
  have hsz : k.tokenIndex + 2 < s'.tokens.size := by rw [ht]; simpa using h.2
  obtain ⟨t, ts, hd, hiff⟩ := slotOf_cons h.2
  obtain ⟨t', ts', hd', hiff'⟩ := slotOf_cons hsz
  obtain ⟨n, hn⟩ : ∃ n, i - (k.tokenIndex + 2) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [ht, Array.toList_setIfInBounds, List.drop_set] at hd'
  simp only [show ¬ i < k.tokenIndex + 2 by omega, ↓reduceIte, hd, hn, List.set_cons_succ] at hd'
  cases hd'
  obtain ⟨h1, h2, h3, h4⟩ := hiff.1 h.1
  refine ⟨hiff'.2 ⟨h1, h2, hc ▸ h3, fun u hu => ?_⟩, hsz⟩
  rw [hl]; rcases List.mem_or_eq_of_mem_set hu with hu | rfl
  · exact h4 u hu
  · exact hv

/-- A key whose slots are right of a filled slot is saved behind that slot's key. -/
lemma Filled.behind {s : ScannerState} {k j : SimpleKeyState} (h : Filled s k) (hj : SlotOf s j)
    (hi : k.tokenIndex + 1 < j.tokenIndex) : Past k.pos j.pos ∧ j.pos.line ≤ s.line := by
  obtain ⟨t, ts, hd, hiff⟩ := slotOf_cons h.2
  obtain ⟨-, -, h3, h4⟩ := hiff.1 h.1
  by_cases hb : j.tokenIndex + 2 < s.tokens.size
  · obtain ⟨t0, ts0, hd0, hiff0⟩ := slotOf_cons hb
    have e : j.tokenIndex + 2 = (k.tokenIndex + 2) + ((j.tokenIndex - k.tokenIndex - 1) + 1) := by omega
    rw [e, ← List.drop_drop, hd, List.drop_succ_cons] at hd0
    exact (hiff0.1 hj).1 ▸ h4 t0 (List.mem_of_mem_drop (hd0 ▸ List.mem_cons_self))
  · exact (slotOf_nil (by omega)).1 hj ▸ ⟨h3, Nat.le_refl _⟩

open L4YAML.Proofs.ScannerCorrectness in
/-- **The `:`**: the saved key is dropped; in flow its second slot is written, right of every stacked key's slot,
and no key is stacked outside flow. -/
lemma Ready.colon {p s' : ScannerState} (h : Ready p) (hpk : p.peek? = some ':')
    (hd : p.simpleKey.possible = true → ∀ k ∈ p.simpleKeyStack.toList, k.possible = true →
      k.tokenIndex + 1 < p.simpleKey.tokenIndex)
    (he : p.inFlow = false → p.simpleKeyStack = #[]) (hv : scanValue p = .ok s') : Kept s' := by
  refine ⟨fun hp => absurd hp (by simp [scanValue_clears_simpleKey p s' hv]), fun k hkm hpos => ?_⟩
  rw [scanValue_preserves_simpleKeyStack p s' hv] at hkm
  have hfl : p.inFlow = true := by
    rcases Bool.eq_false_or_eq_true p.inFlow with hn | hn
    · exact hn
    · rw [he hn] at hkm; simp at hkm
  have hF := h.2 k hkm hpos
  obtain ⟨q, hqe, hqf, hFq, hqk⟩ : ∃ q, scanValueClearKey p = q ∧ q.inFlow = true ∧ Filled q k ∧
      (q.simpleKey.possible = true → SlotOf q q.simpleKey ∧ k.tokenIndex + 1 < q.simpleKey.tokenIndex) := by
    rcases L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear p with e | e
    · exact ⟨_, e, hfl, hF, fun hp => ⟨(h.1 hp).1, hd hp k hkm hpos⟩⟩
    · exact ⟨_, e, hfl, hF, fun hp => by cases hp⟩
  have hr : Filled (scanValuePrepare q) k := by
    unfold scanValuePrepare
    split
    · rename_i hp
      simp only [hqf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hFq.set (v := ⟨q.simpleKey.pos, .key, q.simpleKey.pos⟩) (by have := (hqk hp).2; omega) rfl
        (hFq.behind (hqk hp).1 (hqk hp).2) rfl rfl
    · split
      · exact hFq.move rfl .rfl
      · simp only [hqf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hFq.move rfl .rfl
  have hpast : Past (scanValuePrepare q).currentPos s'.currentPos := by
    refine past_emit (t := .value) ((L4YAML.Proofs.StepFacts.scanValuePrepare_peek _).trans
      (hqe ▸ (L4YAML.Proofs.StepFacts.scanValueClearKey_peek _).trans hpk)) (by decide) (by decide) rfl ?_
    unfold scanValue at hv; simp only [bind, Except.bind, hqe] at hv
    repeat (any_goals (split at hv))
    all_goals (try contradiction)
    all_goals (simp only [Except.ok.injEq] at hv; subst hv; rfl)
  exact hr.push (u := ⟨_, .value, _⟩) (by
    rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens p s' hv, hqe]; rfl) rfl
    (hpast.imp_right fun h => ⟨h.1, Nat.le_of_lt h.2⟩)

/-! ### Along a scan -/

/-- **The open block-indicator arm** (`-`, `?`, `:`): behind a scan's preprocessing, the step of a block
indicator keeps every saved key's slot filled.  `kept_of_prefix`'s one hypothesis; proved as `blockArm`. -/
def BlockArm : Prop :=
  ∀ (input : String) (s p s' : ScannerState) (c : Char), ScanPrefix input s →
    scanNextToken_preprocess s = .ok (some (p, c)) → Ready p → IndicatorStep p s' c → Kept s'

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StepFacts in
/-- **`Kept` along `ScanPrefix`, behind the open block-indicator arm**: the seed, preprocessing, and the
directive, marker, flow and content arms are proved; the `-`/`?`/`:` arm is the hypothesis `BlockArm`. -/
lemma kept_of_prefix (hB : BlockArm) {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Kept s := by
  induction path with
  | seed => exact kept_seed input
  | @step s t q h ih =>
    have at_of : ∀ {r : ScannerState}, ScanPrefix input r → At input r := fun pr => by
      obtain ⟨sp, hc⟩ := corr_of_prefix pr
      exact at_of_corr (cursorInv_of_prefix pr).1 hc (cursorInv_of_prefix pr).2
    have ht := at_of (q.step h)
    obtain ⟨p, c, hpre, hk⟩ := step_kind h
    obtain ⟨sp, hc⟩ := corr_of_prefix q
    obtain ⟨sp', hc'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hc p c hpre
    have hp : At input p := at_of_corr (preprocess_cur hpre (cursorInv_of_prefix q).1) hc'
      ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (cursorInv_of_prefix q).2)
    have hR := ih.preprocess (at_of q) hp hpre
    have hm := preprocess_hasMore s p c hpre
    have hb : p.simpleKey.possible = true → p.simpleKey.tokenIndex + 2 ≤ p.tokens.size := fun hk => by
      simpa [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks] using
        (((L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q).saved.1.preprocess hpre).1 hk).1
    rcases hk with ⟨-, -, -, hd⟩ | hmk | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hcn⟩
    · refine hR.directive hb hp ht (scanDirective_offset_lt p t hm hd) ?_ hd
      have ha := (L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s p c hpre).symm.trans
        (L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd)
      unfold ScannerState.inFlow
      rw [scanDirective_preserves_flowLevel p t hd, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre,
        ((behind_of_prefix q).2 ha).1]; rfl
    · refine hR.marker (hp.upto ht (Nat.le_of_lt ?_)) hmk
      rcases hmk with ⟨-, rfl⟩ | ⟨-, he⟩
      · exact scanDocumentStart_offset_lt p hm
      · exact scanDocumentEnd_offset_lt p t hm he
    · have key : ∀ r : ScannerState, r.currentPos = p.currentPos → r.offset = p.offset → r.inputEnd = p.inputEnd →
          Ready r → (r.simpleKey.possible = true → r.simpleKey.tokenIndex + 2 ≤ r.tokens.size) →
          scanNextToken_dispatchFlowIndicators r c = .ok (some t) → Kept t := fun r h1 h2 h3 hr hbr hfr =>
        hr.flow hbr (h1 ▸ hp.past ht (by
          have := dispatchFlowIndicators_offset_gt r t c (by omega) hfr
          omega)) hfr
      unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf at hf; split at hf
      · exact key { p with allowDirectives := false, documentEverStarted := true } rfl rfl rfl hR hb hf
      · exact key p rfl rfl rfl hR hb hf
    · exact hB input s p t c q hpre hR hi
    · exact hR.content hb hp ht (content_offset hpre hcn) hcn

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerPlainScalarValid in
/-- **The block-indicator arm**, proved: the saved key's slots are right of every stacked key's and no key is
stacked outside flow, both read off the scan's bundle behind preprocessing. -/
lemma blockArm : BlockArm := fun input s p t c q hpre hR hi => by
  have hB := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q
  have hdis := (preprocess_preserves_AllKeysPlaceholderInv s p c hpre hB.akpi).2.2.1
  have hstk : p.inFlow = false → p.simpleKeyStack = #[] := fun hf => by
    have h1 := hB.lkt.2.2
    rw [← preprocess_preserves_simpleKeyStack s p c hpre,
      ← L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre] at h1
    unfold ScannerState.inFlow at hf
    exact Array.eq_empty_of_size_eq_zero (by simp at hf; omega)
  have key : ∀ r : ScannerState, r.peek? = some c → Ready r → r.simpleKey = p.simpleKey →
      r.simpleKeyStack = p.simpleKeyStack → r.inFlow = p.inFlow →
      scanNextToken_dispatchBlockIndicators r c = .ok (some t) → Kept t := fun r hpk hr h1 h2 h3 hx => by
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hx with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
    · refine hr.dash hpk ?_ hy
      rcases Bool.eq_false_or_eq_true r.inFlow with hf | hf
      · unfold scanNextToken_dispatchBlockIndicators at hx; simp [hf] at hx; cases hx
      · exact hf
    · exact hr.question hpk hy
    · refine hr.colon hpk (fun hp k hk hpos => ?_) (fun hf => h2 ▸ hstk (h3 ▸ hf)) hy
      rw [h2] at hk; rw [h1] at hp ⊢
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hk)
      exact hdis hp j hj hpos
  have hpk := preprocess_peek_eq s p c hpre
  obtain ⟨-, hi⟩ := hi
  split at hi
  · exact key { p with allowDirectives := false, documentEverStarted := true } hpk hR rfl rfl rfl hi
  · exact key p hpk hR rfl rfl rfl hi

/-- **`Kept` along `ScanPrefix`**, with no premise. -/
lemma kept_along {input : String} {s : ScannerState} (path : ScanPrefix input s) : Kept s :=
  kept_of_prefix blockArm path

/-! ### The `:` against the top level -/

open L4YAML.Proofs.StepFacts

/-- The last `.key` at its column starts the token behind it: slot `i + 1` holds a `.key` at the position of the
token behind it, and no `.key` stands at that column further on. -/
lemma implicitKeyAt_set {L : List (Positioned YamlToken)} {i : Nat} {kt t v : Positioned YamlToken}
    {ts : List (Positioned YamlToken)} (hd : L.drop (i + 2) = t :: ts) (hk : kt.val = .key)
    (ht : t.pos = kt.pos) (hn : ∀ u ∈ t :: (ts ++ [v]), ¬ (u.val = .key ∧ u.pos.col = kt.pos.col)) :
    implicitKeyAt (L.set (i + 1) kt ++ [v]) kt.pos.col = true := by
  have hlen : i + 2 < L.length := Nat.lt_of_not_le fun hc => by
    rw [List.drop_eq_nil_of_le hc] at hd; cases hd
  obtain ⟨pre, x, rfl, hp⟩ : ∃ pre x, L = pre ++ x :: t :: ts ∧ pre.length = i + 1 :=
    ⟨L.take (i + 1), L[i + 1], by rw [← hd, ← List.drop_eq_getElem_cons, List.take_append_drop],
      by rw [List.length_take]; omega⟩
  have e : (pre ++ x :: t :: ts).set (i + 1) kt ++ [v] = pre ++ kt :: (t :: (ts ++ [v])) := by
    simp [hp]
  have hA : ∀ a ∈ (t :: (ts ++ [v])).reverse, (!(a.val == .key && a.pos.col == kt.pos.col)) = true := fun a ha => by
    have := hn a (List.mem_reverse.1 ha); simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; exact Classical.not_and_iff_not_or_not.1 this
  unfold implicitKeyAt
  simp only [e, List.reverse_append, List.reverse_cons (a := kt), List.append_assoc]
  rw [List.takeWhile_append_of_pos hA]
  have hT : List.takeWhile (fun a => !(a.val == YamlToken.key && a.pos.col == kt.pos.col)) ([kt] ++ pre.reverse) = [] := by
    simp [hk]
  rw [hT, List.append_nil, List.drop_left]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.head?_cons, Option.map_some, Option.getD_some]
  rw [List.getLast?_concat]; simp [ht]

open L4YAML.Proofs.ScannerCorrectness in
/-- The `:` against the level under it, at the state `scanValuePrepare` leaves: at the level's column, or closing
the key written at it. -/
lemma colonAt_prepare {q : ScannerState} (hs : q.simpleKey.possible = true → SlotOf q q.simpleKey)
    (hnf : q.inFlow = false) (hfl : q.currentIndent ≤ (q.col : Int))
    (ht : q.simpleKey.possible = true → q.simpleKey.pos.line = q.line →
      q.simpleKey.pos = q.currentPos ∨ q.currentIndent ≤ (q.simpleKey.pos.col : Int))
    (hval : scanValueValidate q = .ok ()) :
    ((scanValuePrepare q).col : Int) = (scanValuePrepare q).currentIndent ∨
      implicitKeyAt ((scanValuePrepare q).emit .value).tokens.toList (scanValuePrepare q).currentIndent.toNat = true := by
  have K : q.simpleKey.possible = true → ∀ (m : ScannerState) (T : Array (Positioned YamlToken)),
      m.tokens = T.setIfInBounds (q.simpleKey.tokenIndex + 1) ⟨q.simpleKey.pos, .key, q.simpleKey.pos⟩ →
      T.toList.drop (q.simpleKey.tokenIndex + 2) = q.tokens.toList.drop (q.simpleKey.tokenIndex + 2) →
      m.col = q.col → (q.currentPos = q.simpleKey.pos → m.currentIndent = q.col) →
      (q.currentPos ≠ q.simpleKey.pos → m.currentIndent = q.simpleKey.pos.col) →
      (m.col : Int) = m.currentIndent ∨ implicitKeyAt (m.emit .value).tokens.toList m.currentIndent.toNat = true := by
    intro hp m T hm hT hc h1 h2
    by_cases e : q.currentPos = q.simpleKey.pos
    · exact .inl (by rw [h1 e, hc])
    · have hsl := hs hp
      have hline := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hval hnf hp
      unfold SlotOf at hsl
      cases hd : q.tokens.toList.drop (q.simpleKey.tokenIndex + 2) with
      | nil => rw [hd] at hsl; exact absurd hsl e
      | cons t ts =>
        rw [hd] at hsl hT
        obtain ⟨htp, htv, -, hrest⟩ := hsl
        refine .inr ?_
        rw [h2 e, Int.toNat_natCast]
        simp only [ScannerState.emit, hm, Array.toList_push, Array.toList_setIfInBounds]
        refine implicitKeyAt_set (kt := ⟨q.simpleKey.pos, .key, q.simpleKey.pos⟩) hT rfl htp fun u hu => ?_
        rintro ⟨huv, huc⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact htv huv
        · rcases List.mem_append.1 hu with hu | hu
          · have := hrest u hu
            unfold Past at this
            dsimp only at huc
            omega
          · simp at hu; subst hu; cases huv
  unfold scanValuePrepare
  split
  · rename_i hp
    simp only [hnf, Bool.not_false, ↓reduceIte]
    have hcur : q.currentPos = q.simpleKey.pos → (q.col : Int) = q.simpleKey.pos.col := fun e => by rw [← e]; rfl
    split
    · exact K hp _ (q.tokens.setIfInBounds q.simpleKey.tokenIndex _) rfl
        (by rw [Array.toList_setIfInBounds, List.drop_set_of_lt (by omega)]) rfl
        (fun e => by simp [ScannerState.currentIndent, hcur e]) (fun _ => by simp [ScannerState.currentIndent])
    · have hline := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hval hnf hp
      refine K hp _ q.tokens rfl rfl rfl (fun e => ?_) (fun e => ?_)
      · show q.currentIndent = _
        have := hcur e
        omega
      · show q.currentIndent = _
        rcases ht hp hline with h | h
        · exact absurd h.symm e
        · omega
  · rename_i hp
    split
    · rename_i hek
      exact .inl (L4YAML.Proofs.PreprocessIndentStable.scanValueValidate_explicit_col (s := q) (by simpa using hp) hnf hek hval)
    · simp only [hnf, Bool.not_false, ↓reduceIte]
      obtain ⟨h1, h2⟩ := pushMappingIndent_top hfl
      exact .inl (by rw [h1, h2])

open L4YAML.Proofs.ScannerCorrectness in
/-- **The `:` outside flow**: at the top level's column, or closing the implicit key at it.  The saved key's slot
places the written `.key`; a key saved on the line is at the cursor or at or right of the top level. -/
lemma colonAt_value {p s' : ScannerState} (hs : p.simpleKey.possible = true → SlotOf p p.simpleKey)
    (hf : p.flowLevel = 0) (hfl : p.currentIndent ≤ (p.col : Int))
    (ht : p.simpleKey.possible = true → p.simpleKey.pos.line = p.line →
      p.simpleKey.pos = p.currentPos ∨ p.currentIndent ≤ (p.simpleKey.pos.col : Int))
    (hv : scanValue p = .ok s') : ColonAtIndent s' := by
  obtain ⟨q, hq, hq'⟩ : ∃ q, scanValueClearKey p = q ∧ (q = p ∨ q = { p with simpleKey := { possible := false } }) :=
    ⟨_, rfl, L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear p⟩
  have hnf : p.inFlow = false := by simp [ScannerState.inFlow, hf]
  have hval : scanValueValidate q = .ok () := by
    unfold scanValue at hv
    simp only [bind, Except.bind, hq] at hv
    cases hx : scanValueValidate q with
    | error e => rw [hx] at hv; cases hv
    | ok u => rfl
  have hP : ((scanValuePrepare q).col : Int) = (scanValuePrepare q).currentIndent ∨ implicitKeyAt
      ((scanValuePrepare q).emit .value).tokens.toList (scanValuePrepare q).currentIndent.toNat = true := by
    rcases hq' with rfl | rfl
    · exact colonAt_prepare hs hnf hfl ht hval
    · exact colonAt_prepare (fun h => by cases h) hnf hfl (fun h => by cases h) hval
  intro _ v hv' _
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens p s' hv, hq] at hv' ⊢
  rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
    (L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq hv), hq]
  simp only [ScannerState.emit, Array.back?_push, Option.mem_def, Option.some.injEq] at hv'
  subst hv'
  exact hP

open L4YAML.Proofs.DirectiveRuns (vals) in
lemma colonAt_of_last {s : ScannerState} (h : ∀ t ∈ (vals s).getLast?, t ≠ .value) : ColonAtIndent s :=
  fun _ v hv hval => (h v.val (by rw [← back_vals, Option.mem_def.mp hv]; rfl) hval).elim

lemma colonAt_of_quiet {s : ScannerState} (h : Quiet s) : ColonAtIndent s :=
  colonAt_of_last fun t ht e => by have := h t ht; subst e; cases this

open L4YAML.Proofs.DirectiveRuns (vals) in
lemma colonAt_of_vals {s : ScannerState} {l : List YamlToken} {t : YamlToken} (h : vals s = l ++ [t])
    (hb : t ≠ .value) : ColonAtIndent s :=
  colonAt_of_last fun u hu => by rw [h, List.getLast?_concat] at hu; cases hu; exact hb

open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness in
/-- **A last `:` outside flow against the top level, at every state of a scan**, with no premise. -/
lemma colonAtIndent_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : ColonAtIndent s := by
  induction path with
  | seed => exact colonAt_of_quiet (seed_quiet i).1
  | @step s s' q h _ =>
    have hS := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q
    obtain ⟨p, c, hpre, hk⟩ := step_kind h
    rcases hk with ⟨-, -, -, hd⟩ | (⟨hat, rfl⟩ | ⟨hat, he⟩) | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · exact colonAt_of_quiet (quiet_directive (behind_of_prefix q).2 hpre hd).1
    · exact colonAt_of_vals (scanDocumentStart_fields p).1 (by decide)
    · exact colonAt_of_vals (scanDocumentEnd_fields p s' he).1 (by decide)
    · rcases flow_elim hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
      · exact colonAt_of_vals (scanFlowSequenceStart_vals _) (by decide)
      · exact colonAt_of_vals (scanFlowSequenceEnd_vals _) (by decide)
      · exact colonAt_of_vals (scanFlowMappingStart_vals _) (by decide)
      · exact colonAt_of_vals (scanFlowMappingEnd_vals _) (by decide)
      · exact colonAt_of_vals (L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ hx) (by decide)
    · obtain ⟨a, b, he⟩ : ∃ a b, adOf p = { p with allowDirectives := a, documentEverStarted := b } := by
        unfold adOf; split
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      replace hb : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s') := hb
      rw [he] at hb
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
      · exact fun _ v hv hval => by
          rw [scanBlockEntry_tokens _ _ hx] at hv
          simp only [ScannerState.emit, Array.back?_push, Option.mem_def, Option.some.injEq] at hv
          subst hv; cases hval
      · exact fun _ v hv hval => by
          rw [scanKey_tokens _ _ hx] at hv
          simp only [ScannerState.emit, Array.back?_push, Option.mem_def, Option.some.injEq] at hv
          subst hv; cases hval
      · by_cases hfl : p.flowLevel = 0
        · have hnf : p.inFlow = false := by simp [ScannerState.inFlow, hfl]
          obtain ⟨sp, hcr⟩ := corr_of_prefix q
          obtain ⟨sp', hcr'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcr p c hpre
          have hR := (kept_along q).preprocess (at_of_corr (cursorInv_of_prefix q).1 hcr (cursorInv_of_prefix q).2)
            (at_of_corr (preprocess_cur hpre (cursorInv_of_prefix q).1) hcr'
              ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (cursorInv_of_prefix q).2)) hpre
          exact colonAt_value (p := { p with allowDirectives := a, documentEverStarted := b })
            (fun hp => (hR.1 hp).1) hfl
            (L4YAML.Proofs.ColFloor.preprocessFloor hS.cf hS.base p c hpre hnf)
            (fun hp hl => ((L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hpre hS.lkt hS.cf).1 hp hl).imp_right (·.1)) hx
        · exact fun h0 => absurd ((scanValue_preserves_flowLevel _ _ hx).symm.trans h0) hfl
    · refine colonAt_of_quiet ?_
      by_cases ha : c = '&'
      · subst ha; obtain ⟨n, hn⟩ := dispatchContent_anchor_tokens hc
        exact quiet_of_push hn rfl
      by_cases hb : c = '!'
      · subst hb; obtain ⟨a, b, hn⟩ := dispatchContent_tag_tokens hc
        exact quiet_of_push hn rfl
      obtain ⟨t, ht, hn⟩ := dispatchContent_tokens_push hc ha hb
      exact quiet_of_push hn (by cases t <;> simp_all [YamlToken.isNodeBody, indicator])

end L4YAML.Proofs.KeySlot

end Blanket
