module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepFacts
public import L4YAML.Proofs.Scanner.PropsAdjacent

/-!
# The positional step facts of a scan, PROVED (item 859)

`FilterFact`, `EndFact`, and what the nine step facts of item 855 carry: `MarkerInv` and `PropInv`
along a scan prefix, hence `DocStartFact` (for `shape.32`) and `PropLineFact` (for `shape.30`).
-/

@[expose] public section

namespace L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-! ## §1 The last real token, as a fold -/

lemma ifp {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
lemma ifn {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

def real (t : PT) : Bool := t.val != .placeholder
def lr (acc : Option PT) (L : List PT) : Option PT :=
  L.foldl (fun a t => if real t then some t else a) acc

lemma lr_append (acc : Option PT) (A B : List PT) : lr acc (A ++ B) = lr (lr acc A) B := by
  simp [lr, List.foldl_append]

lemma lr_eq (L : List PT) : ∀ acc, lr acc L = ((L.filter real).getLast?).or acc := by
  induction L with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    by_cases h : real a
    · rw [List.filter_cons_of_pos h, List.getLast?_cons]
      show lr (if real a then some a else acc) l = _
      rw [show (if real a then some a else acc) = some a from by simp [h], ih]
      cases (l.filter real).getLast? <;> rfl
    · rw [List.filter_cons_of_neg h]
      show lr (if real a then some a else acc) l = _
      rw [show (if real a then some a else acc) = acc from by simp [h], ih]

lemma getLast_filter_eq (L : List PT) : (L.filter real).getLast? = lr none L := by
  rw [lr_eq]; simp

lemma lastReal_eq (ts : Array PT) (n : Nat) : lastReal ts n = lr none (ts.toList.take n) :=
  getLast_filter_eq _

/-- The fold over a segment: its last real token, or the seed when it has none. -/
lemma lr_seg (M : List PT) : ∀ acc, (lr acc M = acc ∧ ∀ t ∈ M, real t = false) ∨
    ∃ (i : Nat) (t : PT), M[i]? = some t ∧ real t = true ∧ lr acc M = some t := by
  induction M with
  | nil => intro acc; exact .inl ⟨rfl, by simp⟩
  | cons a m ih =>
    intro acc
    by_cases h : real a
    · rcases ih (some a) with ⟨h1, _⟩ | ⟨i, t, h1, h2, h3⟩
      · exact .inr ⟨0, a, rfl, h, by simp [lr, h] at h1 ⊢; exact h1⟩
      · exact .inr ⟨i + 1, t, by simpa using h1, h2, by simp [lr, h] at h3 ⊢; exact h3⟩
    · rcases ih acc with ⟨h1, h2⟩ | ⟨i, t, h1, h2, h3⟩
      · exact .inl ⟨by simp [lr, h] at h1 ⊢; exact h1, by
          intro t ht; rcases List.mem_cons.mp ht with rfl | ht
          · simpa using h
          · exact h2 t ht⟩
      · exact .inr ⟨i + 1, t, by simpa using h1, h2, by simp [lr, h] at h3 ⊢; exact h3⟩

/-! ## §2 The filter fact -/

lemma filter_idx (L : List PT) : ∀ (n : Nat) (y : PT), (L.filter real)[n]? = some y →
    ∃ j, j < L.length ∧ L[j]? = some y ∧ (L.take j).filter real = (L.filter real).take n := by
  induction L with
  | nil => intro n y h; simp at h
  | cons a l ih =>
    intro n y h
    by_cases ha : real a
    · rw [List.filter_cons_of_pos ha] at h ⊢
      cases n with
      | zero => exact ⟨0, by simp, by simpa using h, by simp⟩
      | succ n =>
        obtain ⟨j, h1, h2, h3⟩ := ih n y (by simpa using h)
        exact ⟨j + 1, by simp; omega, by simpa using h2, by simp [List.take_succ_cons, ha, h3]⟩
    · rw [List.filter_cons_of_neg ha] at h ⊢
      obtain ⟨j, h1, h2, h3⟩ := ih n y h
      exact ⟨j + 1, by simp; omega, by simpa using h2, by simp [List.take_succ_cons, ha, h3]⟩

lemma filterFact : FilterFact := by
  intro ts d x y hx hy
  have e : (ts.filter fun t => t.val != .placeholder).toList = ts.toList.filter real := by
    rw [Array.toList_filter]; rfl
  have hx' : (ts.toList.filter real)[d]? = some x := by rw [← e, Array.getElem?_toList]; exact hx
  have hy' : (ts.toList.filter real)[d + 1]? = some y := by rw [← e, Array.getElem?_toList]; exact hy
  obtain ⟨j, h1, h2, h3⟩ := filter_idx _ _ _ hy'
  refine ⟨j, by simpa using h1, by simpa using h2, ?_⟩
  show ((ts.toList.take j).filter real).getLast? = some x
  rw [h3, List.getLast?_eq_getElem?]
  have hlen : d + 1 < (ts.toList.filter real).length := by
    rcases Nat.lt_or_ge (d + 1) (ts.toList.filter real).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy'; cases hy'
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlen), Nat.add_sub_cancel]
  rw [List.getElem?_take_of_lt (by omega)]; exact hx'

/-! ## §3 The last real token under one step -/

lemma lastReal_succ {ts : Array PT} {n : Nat} {t : PT} (h : ts[n]? = some t) :
    lastReal ts (n + 1) = if real t then some t else lastReal ts n := by
  have hl : ts.toList[n]? = some t := by rw [Array.getElem?_toList]; exact h
  have e : ts.toList.take (n + 1) = ts.toList.take n ++ [t] := by
    rw [List.take_add_one, hl]; rfl
  rw [lastReal_eq, lastReal_eq, e, lr_append]; rfl

lemma lastReal_ge {ts : Array PT} {n : Nat} (h : ts.size ≤ n) : lastReal ts n = lastReal ts ts.size := by
  unfold lastReal
  rw [List.take_of_length_le (by simpa using h), List.take_of_length_le (by simp)]

/-- The reading of a step on one earlier last real token: kept, or a filled slot. -/
def Rel (o o' : Option PT) : Prop :=
  o' = o ∨ ∃ t, o' = some t ∧ (t.val = .blockMappingStart ∨ t.val = .key)

lemma Rel.marker {o o' : Option PT} (h : Rel o o') : markerLine o' = none ∨ markerLine o' = markerLine o := by
  rcases h with rfl | ⟨t, rfl, h | h⟩
  · exact .inr rfl
  · exact .inl (by simp [markerLine, h])
  · exact .inl (by simp [markerLine, h])

lemma Rel.prop {o o' : Option PT} {l : Nat} (h : Rel o o') (ho : propOnLine o l = false) :
    propOnLine o' l = false := by
  rcases h with rfl | ⟨t, rfl, h | h⟩
  · exact ho
  · simp [propOnLine, h, YamlToken.isNodeProperty]
  · simp [propOnLine, h, YamlToken.isNodeProperty]

lemma pt_ext {a b : PT} (h1 : b.val = a.val) (h2 : b.pos = a.pos) (h3 : b.endPos = a.endPos) : b = a := by
  cases a; cases b; simp_all

/-- F1 and F2 on the last real token in front of an old index. -/
lemma rel_old {s s' : ScannerState} (h1 : TokensKept s s') (h2 : SlotBecomes s s') :
    ∀ n, n ≤ s.tokens.size → Rel (lastReal s.tokens n) (lastReal s'.tokens n) := by
  intro n
  induction n with
  | zero => intro _; exact .inl rfl
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    obtain ⟨a, ha⟩ : ∃ a, s.tokens[n]? = some a := ⟨s.tokens[n], by simp [show n < s.tokens.size by omega]⟩
    obtain ⟨b, hb⟩ : ∃ b, s'.tokens[n]? = some b :=
      ⟨s'.tokens[n]'(by have := h1.1; omega), by simp [show n < s'.tokens.size by have := h1.1; omega]⟩
    rw [lastReal_succ ha, lastReal_succ hb]
    by_cases hr : real a
    · rcases h1.2 n (by omega) with h | ⟨e1, e2, e3⟩
      · simp [valAt, ha, real] at h hr; exact absurd h hr
      · simp only [valAt, posAt, endAt, ha, hb, Option.map_some, Option.some.injEq] at e1 e2 e3
        have : b = a := pt_ext e1 e2 e3
        subst this; simp [hr]; exact .inl rfl
    · have hph : valAt s.tokens n = some .placeholder := by
        simp [real] at hr; simp [valAt, ha, hr]
      have := (h2 n (by omega) hph).1
      simp only [valAt, hb, Option.map_some, Option.some.injEq] at this
      rw [ifn hr]
      rcases this with h | h | h
      · rw [ifn (by simp [real, h])]; exact ih
      · rw [ifp (by simp [real, h])]; exact .inr ⟨b, rfl, .inl h⟩
      · rw [ifp (by simp [real, h])]; exact .inr ⟨b, rfl, .inr h⟩

/-- The last real token in front of an index at or past the old size: an appended one, or the one
in front of the old size. -/
lemma last_new (s s' : ScannerState) : ∀ m,
    (∃ i t, s.tokens.size ≤ i ∧ i < s.tokens.size + m ∧ s'.tokens[i]? = some t ∧ real t = true ∧
      lastReal s'.tokens (s.tokens.size + m) = some t) ∨
    lastReal s'.tokens (s.tokens.size + m) = lastReal s'.tokens s.tokens.size := by
  intro m
  induction m with
  | zero => exact .inr rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    by_cases hlt : s.tokens.size + m < s'.tokens.size
    · have hb : s'.tokens[s.tokens.size + m]? = some s'.tokens[s.tokens.size + m] := by simp [hlt]
      rw [lastReal_succ hb]
      by_cases hr : real s'.tokens[s.tokens.size + m]
      · rw [ifp hr]; exact .inl ⟨_, _, by omega, by omega, hb, hr, rfl⟩
      · rw [ifn hr]
        rcases ih with ⟨i, t, a, b, c, d, e⟩ | h
        · exact .inl ⟨i, t, a, by omega, c, d, e⟩
        · exact .inr h
    · rw [lastReal_ge (ts := s'.tokens) (n := s.tokens.size + m + 1) (by omega),
        ← lastReal_ge (ts := s'.tokens) (n := s.tokens.size + m) (by omega)]
      rcases ih with ⟨i, t, a, b, c, d, e⟩ | h
      · exact .inl ⟨i, t, a, by omega, c, d, e⟩
      · exact .inr h

/-! ## §4 The two invariants ride a step that has the facts -/

lemma lineAt_of_posAt {ts ts' : Array PT} {j : Nat} (h : posAt ts' j = posAt ts j) :
    lineAt ts' j = lineAt ts j := by
  simp only [posAt, lineAt] at h ⊢
  cases h1 : ts[j]? <;> cases h2 : ts'[j]? <;> simp_all

lemma old_cases {s s' : ScannerState} (h1 : TokensKept s s') {j : Nat} (hj : j < s.tokens.size)
    (hb : BlockStartAt s'.tokens j) :
    (BlockStartAt s.tokens j ∧ lineAt s'.tokens j = lineAt s.tokens j) ∨ Created s s' j := by
  rcases h1.2 j hj with h | ⟨e1, e2, -⟩
  · exact .inr ⟨hb, .inr h⟩
  · exact .inl ⟨by unfold BlockStartAt at hb ⊢; rw [← e1]; exact hb, lineAt_of_posAt e2⟩

lemma MarkerInv.step {s s' : ScannerState} (h1 : TokensKept s s') (h2 : SlotBecomes s s')
    (h3 : CreatedOffMarker s s') (h4 : PositionalStepFacts.MarkerStep s s') (h5 : RegisterKept s s') (h6 : KeysKept s s')
    (h7 : SlotWriter s s') (hv : ∀ k ∈ liveKeys s, k.tokenIndex < s.tokens.size)
    (hI : MarkerInv s) : MarkerInv s' := by
  obtain ⟨ia, ib, ic⟩ := hI
  have hsz := h1.1
  have hold := rel_old h1 h2
  by_cases hD : ∃ j, j < s'.tokens.size ∧ s.tokens.size ≤ j ∧ valAt s'.tokens j = some .documentStart
  · obtain ⟨i, hi, hsi, hvi⟩ := hD
    obtain ⟨hlast, hreg, hkeys, hnc⟩ := h4 i hi hsi hvi
    refine ⟨fun j hj hb => ?_, ?_, fun k hk => ?_⟩
    · rcases Nat.lt_or_ge j s.tokens.size with hjs | hjs
      · rcases old_cases h1 hjs hb with ⟨hb0, hl⟩ | hc
        · rw [hl]
          rcases (hold j (by omega)).marker with h | h
          · exact .inl h
          · rw [h]; exact ia j hjs hb0
        · exact absurd hc (hnc j hj)
      · exact absurd ⟨hb, .inl (by simp [valAt, Array.getElem?_eq_none hjs])⟩ (hnc j hj)
    · right
      obtain ⟨t, ht⟩ : ∃ t, s'.tokens[i]? = some t := ⟨s'.tokens[i], by simp [hi]⟩
      have hv' : t.val = .documentStart := by simpa [valAt, ht] using hvi
      rw [← hlast, lastReal_succ ht, ifp (by simp [real, hv']), hreg]
      simp [markerLine, hv', lineAt, ht]
    · rw [List.length_eq_zero_iff] at hkeys; rw [hkeys] at hk; cases hk
  · have hreg : s'.docStartLine = s.docStartLine := by
      rcases h5 with h | h
      · exact absurd h hD
      · exact h
    have G : ∀ n, s.tokens.size ≤ n → markerLine (lastReal s'.tokens n) = none ∨
        markerLine (lastReal s'.tokens n) = s'.docStartLine := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rcases last_new s s' m with ⟨i, t, a, b, c, d, e⟩ | h
      · left
        rw [e]
        have hi : i < s'.tokens.size := by
          rcases Nat.lt_or_ge i s'.tokens.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at c; cases c
        have : t.val ≠ .documentStart := fun h => hD ⟨i, hi, a, by simp [valAt, c, h]⟩
        simp [markerLine, this]
      · rw [h, hreg]
        rcases (hold _ (Nat.le_refl _)).marker with h' | h'
        · exact .inl h'
        · rw [h']; exact ib
    have K : ∀ k ∈ liveKeys s, markerLine (lastReal s'.tokens k.tokenIndex) = none ∨
        markerLine (lastReal s'.tokens k.tokenIndex) = s'.docStartLine := by
      intro k hk
      rcases (hold _ (Nat.le_of_lt (hv k hk))).marker with h | h
      · exact .inl h
      · rw [h, hreg]; exact ic k hk
    refine ⟨fun j hj hb => ?_, G _ hsz, fun k hk => ?_⟩
    · have created : Created s s' j → markerLine (lastReal s'.tokens j) = none ∨
          markerLine (lastReal s'.tokens j) = s'.docStartLine →
          markerLine (lastReal s'.tokens j) = none ∨ markerLine (lastReal s'.tokens j) ≠ lineAt s'.tokens j := by
        intro hc h
        obtain ⟨hl, hne⟩ := h3 j hj hc
        rcases h with h | h
        · exact .inl h
        · right; rw [h, hl]; exact hne
      rcases Nat.lt_or_ge j s.tokens.size with hjs | hjs
      · rcases old_cases h1 hjs hb with ⟨hb0, hl⟩ | hc
        · rw [hl]
          rcases (hold j (by omega)).marker with h | h
          · exact .inl h
          · rw [h]; exact ia j hjs hb0
        · obtain ⟨k, hk, hkj, -⟩ := h7 j hjs hc
          exact created hc (hkj ▸ K k hk)
      · exact created ⟨hb, .inl (by simp [valAt, Array.getElem?_eq_none hjs])⟩ (G j hjs)
    · rcases h6 k hk with ⟨k0, hk0, e, -⟩ | ⟨h, -⟩
      · rw [← e]; exact K k0 hk0
      · exact G _ h

lemma PropInv.step {s s' : ScannerState} (h1 : TokensKept s s') (h2 : SlotBecomes s s')
    (h3 : CreatedOffMarker s s') (h7 : SlotWriter s s') (h9 : OffPropLine s s')
    (hv : ∀ k ∈ liveKeys s, k.tokenIndex < s.tokens.size) (hI : PropInv s) : PropInv s' := by
  obtain ⟨ia, ic⟩ := hI
  have hold := rel_old h1 h2
  refine ⟨fun j hj hb l hl => ?_, fun k hk => ?_⟩
  · rcases Nat.lt_or_ge j s.tokens.size with hjs | hjs
    · rcases old_cases h1 hjs hb with ⟨hb0, hl0⟩ | hc
      · exact (hold j (by omega)).prop (ia j hjs hb0 l (by rw [← hl0]; exact hl))
      · obtain ⟨k, hk, hkj, hp⟩ := h7 j hjs hc
        have : l = k.pos.line := by
          simp only [posAt, lineAt] at hp hl
          cases h : s'.tokens[j]? with
          | none => simp [h] at hl
          | some t => simp [h] at hp hl; rw [← hl, hp]
        subst this
        exact (hold j (by omega)).prop (hkj ▸ ic k hk)
    · have hc : Created s s' j := ⟨hb, .inl (by simp [valAt, Array.getElem?_eq_none hjs])⟩
      have := (h3 j hj hc).1
      rw [hl] at this; cases this
      exact h9.2 j hj hjs hb
  · rcases h9.1 k hk with ⟨k0, hk0, e1, e2⟩ | h
    · rw [← e1, ← e2]
      exact (hold _ (Nat.le_of_lt (hv k0 hk0))).prop (ic k0 hk0)
    · exact h

/-! ## §5 The loop's end -/

lemma unwindLoop_toks : ∀ (fuel : Nat) (s : ScannerState) (col : Int),
    ∃ E, (unwindIndentsLoop s col fuel).tokens.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.val = .blockEnd ∧ t.pos.line = s.line := by
  intro fuel
  induction fuel with
  | zero => intro s col; exact ⟨[], by simp [unwindIndentsLoop], by simp⟩
  | succ f ih =>
    intro s col
    unfold unwindIndentsLoop
    split
    · obtain ⟨E, h1, h2⟩ := ih
        { (s.emit .blockEnd) with
            indents := (s.emit .blockEnd).indents.pop, pendingKeys := (s.emit .blockEnd).pendingKeys.pop } col
      refine ⟨({ pos := s.currentPos, val := .blockEnd } : PT) :: E, by rw [h1]; simp [ScannerState.emit], ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨rfl, rfl⟩
      · exact h2 t ht
    · exact ⟨[], by simp, by simp⟩

lemma unwind_toks (s : ScannerState) (col : Int) :
    ∃ E, (unwindIndents s col).tokens.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.val = .blockEnd ∧ t.pos.line = s.line := unwindLoop_toks _ s col

lemma scanLoop_end {input : String} : ∀ (fuel : Nat) (s : ScannerState) (ts : Array PT),
    ScanPrefix input s → scanLoop s fuel = .ok ts →
    ∃ s E, ScanPrefix input s ∧ scanNextToken s = .ok none ∧ ts.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.val = .blockEnd ∨ t.val = .streamEnd := by
  intro fuel
  induction fuel with
  | zero => intro s ts _ h; simp [scanLoop] at h
  | succ n ih =>
    intro s ts path h
    unfold scanLoop at h
    split at h
    · contradiction
    · rename_i hnone
      split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · simp only [Except.ok.injEq] at h; subst h
              obtain ⟨E, h1, h2⟩ := unwind_toks s (-1)
              refine ⟨s, E ++ [⟨(unwindIndents s (-1)).currentPos, .streamEnd, (unwindIndents s (-1)).currentPos⟩],
                path, hnone, by simp [ScannerState.emit, h1], ?_⟩
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact .inl (h2 t ht).1
              · simp at ht; subst ht; exact .inr rfl
    · rename_i s' hs'
      exact ih s' ts (path.step hs') h

lemma endFact : EndFact := by
  intro input ts h
  unfold scan at h
  exact scanLoop_end _ _ ts (by
    have : ScanPrefix input (scanSeed input) := .seed
    unfold scanSeed at this
    exact this) h

/-! ## §6 The invariants along a scan, and the two consumers -/

lemma seed_tokens (input : String) : ∃ t : PT, (scanSeed input).tokens = #[t] ∧ t.val = .streamStart ∧
    liveKeys (scanSeed input) = [] := by
  unfold scanSeed
  split
  · refine ⟨_, by rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]; rfl, rfl, ?_⟩
    unfold liveKeys
    rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_simpleKey,
      L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_simpleKeyStack]
    simp [ScannerState.mk', ScannerState.emit]
  · exact ⟨_, rfl, rfl, by simp [liveKeys, ScannerState.mk', ScannerState.emit]⟩

lemma keys_valid {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    ∀ k ∈ liveKeys s, k.tokenIndex < s.tokens.size := by
  obtain ⟨⟨hk, hst⟩, -⟩ := dirInv_of_prefix path
  intro k hk'
  simp only [liveKeys, List.mem_filter, List.mem_cons] at hk'
  obtain ⟨h | h, hp⟩ := hk'
  · subst h; exact (hk hp).1
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
    exact (hst j hj hp).1

lemma inv_of_prefix (hS : StepFacts) {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    MarkerInv s ∧ PropInv s := by
  induction path with
  | seed =>
    obtain ⟨t, ht, hv, hk⟩ := seed_tokens input
    have hb : ∀ j, ¬ BlockStartAt (scanSeed input).tokens j := by
      intro j hj
      rw [ht] at hj
      rcases j with _ | j <;> simp [BlockStartAt, valAt, hv] at hj
    refine ⟨⟨fun j _ h => absurd h (hb j), .inl ?_, fun k hk' => by rw [hk] at hk'; cases hk'⟩,
      fun j _ h => absurd h (hb j), fun k hk' => by rw [hk] at hk'; cases hk'⟩
    rw [ht]; simp [lastReal, markerLine, hv]
  | step p h ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := hS _ _ _ p h
    exact ⟨MarkerInv.step h1 h2 h3 h4 h5 h6 h7 (keys_valid p) ih.1,
      PropInv.step h1 h2 h3 h7 h9 (keys_valid p) ih.2⟩

/-- A block start of a filtered scan and the token in front of it, read in a prefix state. -/
lemma scan_neighbours {input : String} {ts : Array PT} (h : scanFiltered input = .ok ts) {d : Nat}
    {x y : PT} (hx : ts[d]? = some x) (hy : ts[d + 1]? = some y)
    (hb : y.val = .blockSequenceStart ∨ y.val = .blockMappingStart) :
    ∃ s j, ScanPrefix input s ∧ j < s.tokens.size ∧ s.tokens[j]? = some y ∧
      lastReal s.tokens j = some x := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hraw
    simp only [Except.ok.injEq] at h; subst h
    obtain ⟨s, E, path, -, hts, hE⟩ := endFact input raw hraw
    obtain ⟨j, hj, hjy, hl⟩ := filterFact raw d x y hx hy
    have hjy' : (s.tokens.toList ++ E)[j]? = some y := by rw [← hts, Array.getElem?_toList]; exact hjy
    have hjs : j < s.tokens.size := by
      rcases Nat.lt_or_ge j s.tokens.size with h | h
      · exact h
      · rw [List.getElem?_append_right (by simpa using h)] at hjy'
        rcases hE y (List.mem_of_getElem? hjy') with h' | h' <;> rcases hb with hb | hb <;>
          rw [hb] at h' <;> cases h'
    refine ⟨s, j, path, hjs, ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa using hjs), Array.getElem?_toList] at hjy'; exact hjy'
    · rw [← hl]; unfold lastReal
      rw [hts, List.take_append_of_le_length (by simp; omega)]
  · cases h

lemma docStartFact_of (hS : StepFacts) : DocStartFact := by
  intro input ts h d hd hb
  have hdx : ∃ x, ts[d]? = some x ∧ x.val = .documentStart := by
    unfold L4YAML.Proofs.TokenGrammar.tok at hd
    cases hx : ts[d]? with
    | none => simp [hx] at hd
    | some x => exact ⟨x, rfl, by simpa [hx] using hd⟩
  obtain ⟨x, hx, hxv⟩ := hdx
  have hdy : ∃ y, ts[d + 1]? = some y ∧ (y.val = .blockSequenceStart ∨ y.val = .blockMappingStart) := by
    unfold L4YAML.Proofs.TokenGrammar.tok at hb
    cases hy : ts[d + 1]? with
    | none => simp [hy, L4YAML.Proofs.TokenGrammar.isBlockStart] at hb
    | some y =>
      refine ⟨y, rfl, ?_⟩
      rw [hy] at hb
      cases hv : y.val <;> simp [hv, L4YAML.Proofs.TokenGrammar.isBlockStart] at hb ⊢
  obtain ⟨y, hy, hyv⟩ := hdy
  obtain ⟨s, j, path, hj, hjy, hl⟩ := scan_neighbours h hx hy hyv
  have := (inv_of_prefix hS path).1.1 j hj (by simpa [BlockStartAt, valAt, hjy] using hyv)
  simp only [hl, markerLine, hxv, ite_true, lineAt, hjy, Option.map_some] at this
  simp only [L4YAML.Proofs.TokenGrammar.lineAt, L4YAML.Proofs.TokenGrammar.posAt, hx, hy]
  rcases this with h | h
  · cases h
  · exact fun e => h (by rw [e])

lemma propLineFact_of (hS : StepFacts) : PropLineFact := by
  intro input ts h d x y hx hy hp hyv e
  obtain ⟨s, j, path, hj, hjy, hl⟩ := scan_neighbours h hx hy hyv
  have := (inv_of_prefix hS path).2.1 j hj (by simpa [BlockStartAt, valAt, hjy] using hyv) y.pos.line
    (by simp [lineAt, hjy])
  simp [hl, propOnLine, hp, e] at this

end L4YAML.Tests.Guards.PositionalStepProofs
