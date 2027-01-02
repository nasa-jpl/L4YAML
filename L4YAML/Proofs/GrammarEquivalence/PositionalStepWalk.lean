/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepProofs

/-!
# The positional step facts, by halves of a scanner step (item 859)

A step is preprocessing (`Pre`) followed by one dispatcher (`Disp`); `facts_of` reads the nine facts of
`PositionalStepFacts.StepFacts` off the two.  `Pre` is proved for every preprocessing (`pre_of`), `Disp` for
the flow indicators only (`disp_flow`): the nine are proved for no complete step yet.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.PositionalStepProofs

open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)

/-! ## §1 The two halves of a step -/

/-- The live keys of `b` are keys of `a`, by slot and position. -/
def KeySub (a b : ScannerState) : Prop :=
  ∀ k ∈ liveKeys b, ∃ k₀ ∈ liveKeys a, k₀.tokenIndex = k.tokenIndex ∧ k₀.pos = k.pos

/-- A live key's two slots are placeholders at its position. -/
def KeysOK (s : ScannerState) : Prop :=
  ∀ k ∈ liveKeys s, k.tokenIndex + 1 < s.tokens.size ∧
    ∀ j, (j = k.tokenIndex ∨ j = k.tokenIndex + 1) →
      ∃ t, s.tokens[j]? = some t ∧ t.val = .placeholder ∧ t.pos = k.pos

/-- What a step that makes a block start passed. -/
def Bms (p s' : ScannerState) : Prop :=
  p.inFlow = false ∧ p.markerOnLine = false ∧ s'.line = p.line ∧ s'.docStartLine = p.docStartLine

/-- Preprocessing saved a key behind `n` block ends. -/
structure Fresh (s p : ScannerState) (n : Nat) : Prop where
  size : p.tokens.size = s.tokens.size + n + 2
  poss : p.simpleKey.possible = true
  idx : p.simpleKey.tokenIndex = s.tokens.size + n
  line : p.simpleKey.pos.line = p.line
  slots : ∀ j, (j = s.tokens.size + n ∨ j = s.tokens.size + n + 1) →
    p.tokens[j]? = some ⟨p.simpleKey.pos, .placeholder, p.simpleKey.pos⟩
  prop : propOnLine (lastReal p.tokens (s.tokens.size + n)) p.line = false

/-- Preprocessing: `n` block ends on the landing line, then nothing or a saved key. -/
structure Pre (s p : ScannerState) (n : Nat) : Prop where
  old : ∀ j, j < s.tokens.size → p.tokens[j]? = s.tokens[j]?
  ends : ∀ j, s.tokens.size ≤ j → j < s.tokens.size + n →
    ∃ t, p.tokens[j]? = some t ∧ t.val = .blockEnd ∧ t.pos.line = p.line
  line : s.line ≤ p.line
  dsl : p.docStartLine = s.docStartLine
  stack : p.simpleKeyStack = s.simpleKeyStack
  key : (p.tokens.size = s.tokens.size + n ∧ p.simpleKey = s.simpleKey) ∨ Fresh s p n

/-- One dispatcher: old slots kept or the saved key's two rewritten, appended tokens on the line. -/
structure Disp (p s' : ScannerState) : Prop where
  size : p.tokens.size ≤ s'.tokens.size
  old : ∀ j, j < p.tokens.size → s'.tokens[j]? = p.tokens[j]? ∨
    (p.simpleKey.possible = true ∧ ∃ v, s'.tokens[j]? = some ⟨p.simpleKey.pos, v, p.simpleKey.pos⟩ ∧
      ((v = .key ∧ j = p.simpleKey.tokenIndex + 1) ∨
        (v = .blockMappingStart ∧ j = p.simpleKey.tokenIndex ∧ p.simpleKey.pos.line = p.line ∧
          Bms p s')))
  new : ∀ j t, p.tokens.size ≤ j → s'.tokens[j]? = some t → t.pos.line = p.line
  keys : KeySub p s'
  kind : ((∀ j, j < p.tokens.size → s'.tokens[j]? = p.tokens[j]?) ∧
      ∃ m, s'.tokens.size = m + 1 ∧ p.tokens.size ≤ m ∧ valAt s'.tokens m = some .documentStart ∧
        (∀ j, p.tokens.size ≤ j → j < m → valAt s'.tokens j = some .blockEnd) ∧
        s'.docStartLine = some p.line ∧ liveKeys s' = []) ∨
    (s'.docStartLine = p.docStartLine ∧
      (∀ j, p.tokens.size ≤ j → valAt s'.tokens j ≠ some .documentStart) ∧
      ∀ j, p.tokens.size ≤ j → BlockStartAt s'.tokens j →
        j = p.tokens.size ∧ Bms p s' ∧ (∀ i, i < p.tokens.size → s'.tokens[i]? = p.tokens[i]?) ∧
          (lastTokenIsNodePropertyOnLine p.tokens p.line = false ∨ p.simpleKey.possible = false))

lemma mem_live {s : ScannerState} {k : SimpleKeyState} :
    k ∈ liveKeys s ↔ (k = s.simpleKey ∨ k ∈ s.simpleKeyStack.toList) ∧ k.possible = true := by
  simp [liveKeys, List.mem_filter]

lemma lastReal_congr {a b : Array PT} {n : Nat} (h : ∀ i, i < n → a[i]? = b[i]?) :
    lastReal a n = lastReal b n := by
  have : a.toList.take n = b.toList.take n := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split
    · rename_i hi; simpa using h i hi
    · rfl
  unfold lastReal; rw [this]

section walk
variable {s p s' : ScannerState} {n : Nat}

lemma Pre.size_le (h : Pre s p n) : s.tokens.size ≤ p.tokens.size := by
  rcases h.key with ⟨e, -⟩ | f
  · omega
  · have := f.size; omega

lemma Pre.mid (h : Pre s p n) {j : Nat} (h1 : s.tokens.size ≤ j) (h2 : j < p.tokens.size) :
    ∃ t, p.tokens[j]? = some t ∧ (t.val = .blockEnd ∨ t.val = .placeholder) ∧ t.pos.line = p.line := by
  by_cases h3 : j < s.tokens.size + n
  · obtain ⟨t, ht, hv, hl⟩ := h.ends j h1 h3
    exact ⟨t, ht, .inl hv, hl⟩
  · rcases h.key with ⟨e, -⟩ | f
    · omega
    · exact ⟨_, f.slots j (by have := f.size; omega), .inr rfl, f.line⟩

lemma Pre.keyCases (h : Pre s p n) (hk : KeysOK s) (hp : p.simpleKey.possible = true) :
    (p.simpleKey ∈ liveKeys s ∧ p.simpleKey.tokenIndex + 1 < s.tokens.size) ∨ Fresh s p n := by
  rcases h.key with ⟨-, e⟩ | f
  · have hm : p.simpleKey ∈ liveKeys s := mem_live.2 ⟨.inl e, hp⟩
    exact .inl ⟨hm, (hk _ hm).1⟩
  · exact .inr f

/-- Every slot of the state behind, against the state in front. -/
lemma slot (hP : Pre s p n) (hD : Disp p s') (hk : KeysOK s) {j : Nat} (hj : j < s'.tokens.size) :
    (j < s.tokens.size ∧ s'.tokens[j]? = s.tokens[j]?) ∨
    (j < s.tokens.size ∧ ∃ k ∈ liveKeys s, ∃ t v, s.tokens[j]? = some t ∧ t.val = .placeholder ∧
      t.pos = k.pos ∧ s'.tokens[j]? = some ⟨k.pos, v, k.pos⟩ ∧
      (v = .key ∨ (v = .blockMappingStart ∧ j = k.tokenIndex ∧ k.pos.line = p.line ∧ Bms p s'))) ∨
    (s.tokens.size ≤ j ∧ j < p.tokens.size ∧ ∃ t, s'.tokens[j]? = some t ∧ t.pos.line = p.line ∧
      (t.val = .blockEnd ∨ t.val = .placeholder ∨ t.val = .key ∨
        (t.val = .blockMappingStart ∧ Fresh s p n ∧ j = s.tokens.size + n ∧ Bms p s'))) ∨
    (p.tokens.size ≤ j ∧ ∃ t, s'.tokens[j]? = some t ∧ t.pos.line = p.line) := by
  by_cases h1 : j < p.tokens.size
  · rcases hD.old j h1 with e | ⟨hp, v, e, hv⟩
    · by_cases h2 : j < s.tokens.size
      · exact .inl ⟨h2, e.trans (hP.old j h2)⟩
      · obtain ⟨t, ht, hv, hl⟩ := hP.mid (Nat.le_of_not_lt h2) h1
        refine .inr (.inr (.inl ⟨Nat.le_of_not_lt h2, h1, t, e.trans ht, hl, ?_⟩))
        rcases hv with h | h
        · exact .inl h
        · exact .inr (.inl h)
    · rcases hP.keyCases hk hp with ⟨hm, hlt⟩ | hf
      · have hjk : j = p.simpleKey.tokenIndex ∨ j = p.simpleKey.tokenIndex + 1 := by
          rcases hv with ⟨-, h⟩ | ⟨-, h, -⟩
          · exact .inr h
          · exact .inl h
        obtain ⟨t, ht, htv, htp⟩ := (hk _ hm).2 j hjk
        refine .inr (.inl ⟨by rcases hjk with h | h <;> omega, _, hm, t, v, ht, htv, htp, e, ?_⟩)
        rcases hv with ⟨h, -⟩ | ⟨h, h2, h3, h4⟩
        · exact .inl h
        · exact .inr ⟨h, h2, h3, h4⟩
      · have hi := hf.idx
        refine .inr (.inr (.inl ⟨by rcases hv with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega, h1, _, e, hf.line, ?_⟩))
        rcases hv with ⟨h, -⟩ | ⟨h, h2, h3, h4⟩
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr ⟨h, hf, by omega, h4⟩))
  · exact .inr (.inr (.inr ⟨Nat.le_of_not_lt h1, s'.tokens[j], by simp [hj],
      hD.new j _ (Nat.le_of_not_lt h1) (by simp [hj])⟩))

lemma marker_new
    (hm : ∃ m, s'.tokens.size = m + 1 ∧ p.tokens.size ≤ m ∧ valAt s'.tokens m = some .documentStart ∧
        (∀ j, p.tokens.size ≤ j → j < m → valAt s'.tokens j = some .blockEnd) ∧
        s'.docStartLine = some p.line ∧ liveKeys s' = [])
    {j : Nat} (h1 : p.tokens.size ≤ j) (h2 : j < s'.tokens.size) : ¬ BlockStartAt s'.tokens j := by
  obtain ⟨m, hsz, -, hv, he, -⟩ := hm
  intro hb
  by_cases h : j < m
  · have := he j h1 h; rcases hb with hb | hb <;> rw [this] at hb <;> cases hb
  · have : j = m := by omega
    subst this; rcases hb with hb | hb <;> rw [hv] at hb <;> cases hb

/-- A created block start: a live key's slot, the fresh key's slot, or appended. -/
lemma created (hP : Pre s p n) (hD : Disp p s') (hk : KeysOK s) {j : Nat} (hj : j < s'.tokens.size)
    (hc : Created s s' j) :
    lineAt s'.tokens j = some p.line ∧
    ((j < s.tokens.size ∧ Bms p s' ∧ ∃ k ∈ liveKeys s, k.tokenIndex = j ∧ posAt s'.tokens j = some k.pos) ∨
      (s.tokens.size ≤ j ∧ j < p.tokens.size ∧ Fresh s p n ∧ j = s.tokens.size + n ∧ Bms p s') ∨
      p.tokens.size ≤ j) := by
  obtain ⟨hb, hc⟩ := hc
  rcases slot hP hD hk hj with ⟨-, e⟩ | ⟨h, k, hkm, t, v, ht, htv, htp, e, hv⟩ | ⟨h1, h2, t, e, hl, hv⟩ |
      ⟨h, t, e, hl⟩
  · have : valAt s'.tokens j = valAt s.tokens j := by simp [valAt, e]
    unfold BlockStartAt at hb; rw [this] at hb
    rcases hc with h | h <;> rcases hb with h' | h' <;> rw [h] at h' <;> cases h'
  · rcases hv with rfl | ⟨rfl, h2, h3, h4⟩
    · rcases hb with hb | hb <;> simp [valAt, e] at hb
    · exact ⟨by simp [lineAt, e, h3], .inl ⟨h, h4, k, hkm, h2.symm, by simp [posAt, e]⟩⟩
  · rcases hv with h | h | h | ⟨h, hf, h3, h4⟩
    · rcases hb with hb | hb <;> simp [valAt, e, h] at hb
    · rcases hb with hb | hb <;> simp [valAt, e, h] at hb
    · rcases hb with hb | hb <;> simp [valAt, e, h] at hb
    · exact ⟨by simp [lineAt, e, hl], .inr (.inl ⟨h1, h2, hf, h3, h4⟩)⟩
  · exact ⟨by simp [lineAt, e, hl], .inr (.inr h)⟩

/-- The nine facts of a step, off its two halves. -/
lemma facts_of (hP : Pre s p n) (hD : Disp p s') (hk : KeysOK s) (hle : p.line ≤ s'.line)
    (front : p.inFlow = false → lastTokenIsNodePropertyOnLine p.tokens p.line = false →
      propOnLine (lastReal p.tokens p.tokens.size) p.line = false)
    (poss : p.inFlow = false → p.simpleKey.possible = true) :
    TokensKept s s' ∧ SlotBecomes s s' ∧ CreatedOffMarker s s' ∧ PositionalStepFacts.MarkerStep s s' ∧
      RegisterKept s s' ∧ KeysKept s s' ∧ SlotWriter s s' ∧ EmitLine s s' ∧ OffPropLine s s' := by
  have hsz1 := hP.size_le
  have hsz2 := hD.size
  have hmark : ∀ {B : Bms p s'}, s'.docStartLine ≠ some s'.line := by
    intro B; obtain ⟨-, h2, h3, h4⟩ := B
    rw [h3, h4]; simpa [ScannerState.markerOnLine] using h2
  have hfresh : Fresh s p n → propOnLine (lastReal s'.tokens (s.tokens.size + n)) p.line = false := by
    intro hf
    rw [lastReal_congr (b := p.tokens)]
    · exact hf.prop
    · intro i hi
      rcases hD.old i (by have := hf.size; omega) with e | ⟨-, v, -, hv⟩
      · exact e
      · have := hf.idx; rcases hv with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have keyOf : ∀ k ∈ liveKeys s', OldKey s k ∨
      (Fresh s p n ∧ k.tokenIndex = s.tokens.size + n ∧ k.pos.line = p.line) := by
    intro k hkm
    obtain ⟨k0, hk0, e1, e2⟩ := hD.keys k hkm
    obtain ⟨h | h, hp⟩ := mem_live.1 hk0
    · subst h
      rcases hP.keyCases hk hp with ⟨hm, -⟩ | hf
      · exact .inl ⟨_, hm, e1, e2⟩
      · exact .inr ⟨hf, by rw [← e1]; exact hf.idx, by rw [← e2]; exact hf.line⟩
    · rw [hP.stack] at h
      exact .inl ⟨k0, mem_live.2 ⟨.inr h, hp⟩, e1, e2⟩
  refine ⟨⟨by omega, fun j hj => ?_⟩, fun j hj hv => ?_, fun j hj hc => ?_, fun j hj hjs hv => ?_, ?_,
    fun k hkm => ?_, fun j hj hc => ?_, fun j hj hjs => ?_, fun k hkm => ?_, fun j hj hjs hb => ?_⟩
  · rcases slot hP hD hk (j := j) (by omega) with ⟨-, e⟩ | ⟨-, k, -, t, v, ht, htv, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inr (by simp [valAt, posAt, endAt, e])
    · exact .inl (by simp [valAt, ht, htv])
    · omega
    · omega
  · rcases slot hP hD hk (j := j) (by omega) with ⟨-, e⟩ | ⟨-, k, -, t, v, ht, htv, htp, e, hvv⟩ |
        ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨.inl ?_, by simp [posAt, e]⟩
      rw [show valAt s'.tokens j = valAt s.tokens j from by simp [valAt, e]]; exact hv
    · refine ⟨?_, by simp [posAt, e, ht, htp]⟩
      rcases hvv with rfl | ⟨rfl, -⟩
      · exact .inr (.inr (by simp [valAt, e]))
      · exact .inr (.inl (by simp [valAt, e]))
    · omega
    · omega
  · obtain ⟨hl, hcs⟩ := created hP hD hk hj hc
    rcases hcs with ⟨-, B, -⟩ | ⟨-, -, -, -, B⟩ | h
    · exact ⟨by rw [B.2.2.1]; exact hl, hmark (B := B)⟩
    · exact ⟨by rw [B.2.2.1]; exact hl, hmark (B := B)⟩
    · rcases hD.kind with ⟨-, hm⟩ | ⟨-, -, hbl⟩
      · exact absurd hc.1 (marker_new hm h hj)
      · obtain ⟨-, B, -⟩ := hbl j h hc.1
        exact ⟨by rw [B.2.2.1]; exact hl, hmark (B := B)⟩
  · rcases slot hP hD hk hj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, t, e, -, hc⟩ | ⟨hpj, t, ht, hl⟩
    · omega
    · omega
    · rcases hc with h | h | h | ⟨h, -⟩ <;> simp [valAt, e, h] at hv
    · rcases hD.kind with ⟨hold, m, hm, hpm, hvm, hends, hdsl, hlive⟩ | ⟨-, hnd, -⟩
      · have hjm : j = m := by
          by_cases hne : j = m
          · exact hne
          · have := hends j hpj (by omega)
            rw [this] at hv; cases hv
        subst hjm
        refine ⟨by omega, by rw [hdsl]; simp [lineAt, ht, hl], by simp [hlive], ?_⟩
        intro i hi ⟨hb, hc⟩
        by_cases hip : i < p.tokens.size
        · have e := hold i hip
          by_cases his : i < s.tokens.size
          · have : valAt s'.tokens i = valAt s.tokens i := by simp [valAt, e, hP.old i his]
            unfold BlockStartAt at hb; rw [this] at hb
            rcases hc with h | h <;> rcases hb with h' | h' <;> rw [h] at h' <;> cases h'
          · obtain ⟨t', ht', hv', -⟩ := hP.mid (Nat.le_of_not_lt his) hip
            rcases hv' with h | h <;> rcases hb with hb | hb <;> simp [valAt, e, ht', h] at hb
        · exact marker_new ⟨j, hm, hpm, hvm, hends, hdsl, hlive⟩ (Nat.le_of_not_lt hip) hi hb
      · exact absurd hv (hnd j hpj)
  · rcases hD.kind with ⟨-, m, hm, hpm, hvm, -⟩ | ⟨h, -⟩
    · exact .inl ⟨m, by omega, by omega, hvm⟩
    · exact .inr (by rw [h, hP.dsl])
  · rcases keyOf k hkm with h | ⟨hf, hi, -⟩
    · exact .inl h
    · refine .inr ⟨by omega, fun j hj1 hj2 hv => ?_⟩
      have hfs := hf.size
      rcases slot hP hD hk (j := j) (by omega) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, t, e, -, hc⟩ | ⟨h, -⟩
      · omega
      · omega
      · rcases hc with h | h | h | ⟨h, -⟩ <;> simp [valAt, e, h] at hv
      · omega
  · obtain ⟨-, hcs⟩ := created hP hD hk (by omega) hc
    rcases hcs with ⟨-, -, h⟩ | ⟨h, -⟩ | h
    · exact h
    · omega
    · omega
  · rcases slot hP hD hk hj with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, t, e, hl, -⟩ | ⟨-, t, e, hl⟩
    · omega
    · omega
    · exact ⟨p.line, by simp [lineAt, e, hl], hP.line, hle⟩
    · exact ⟨p.line, by simp [lineAt, e, hl], hP.line, hle⟩
  · rcases keyOf k hkm with h | ⟨hf, hi, hl⟩
    · exact .inl h
    · exact .inr (by rw [hi, hl]; exact hfresh hf)
  · obtain ⟨-, hcs⟩ := created hP hD hk hj ⟨hb, .inl (by simp [valAt]; omega)⟩
    rcases hcs with ⟨h, -⟩ | ⟨-, -, hf, h, B⟩ | h
    · omega
    · rw [h, B.2.2.1]; exact hfresh hf
    · rcases hD.kind with ⟨-, hm⟩ | ⟨-, -, hbl⟩
      · exact absurd hb (marker_new hm h hj)
      · obtain ⟨e, B, hsame, hd⟩ := hbl j h hb
        rw [e, B.2.2.1, lastReal_congr hsame]
        rcases hd with hd | hd
        · exact front B.1 hd
        · rw [poss B.1] at hd; cases hd

end walk

/-! ## §3 Preprocessing -/

lemma get_of_toList {a : Array PT} {L : List PT} (h : a.toList = L) (j : Nat) : a[j]? = L[j]? := by
  rw [← h, Array.getElem?_toList]

lemma push2_get (a : Array PT) (x y : PT) (j : Nat) :
    ((a.push x).push y)[j]? = (a.toList ++ [x, y])[j]? := by
  rw [← Array.getElem?_toList]; simp

open L4YAML.Proofs.StaleCursorFloor L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.ScalarProduction
  L4YAML.Proofs.ScannerCorrectness in
/-- A skip that stays on its line does not raise the key flag. -/
lemma skipLoop_allowed_of_line_eq (fuel : Nat) : ∀ {s s' : ScannerState},
    skipToContentLoop s fuel = .ok s' → s'.line = s.line → s'.simpleKeyAllowed = s.simpleKeyAllowed := by
  induction fuel with
  | zero => intro s s' h _; unfold skipToContentLoop at h; injection h with e; subst e; rfl
  | succ fuel' ih =>
    intro s s' h hl
    unfold skipToContentLoop at h
    split at h
    · cases h
    · rename_i s1 hws
      have h_l1 : s1.line = s.line := skipToContentWs_preserves_line s s1 hws
      have h_l2 := skipToContentComment_preserves_line s1
      have h_a : (skipToContentComment s1).simpleKeyAllowed = s.simpleKeyAllowed :=
        (skipToContentComment_preserves_simpleKeyAllowed s1).trans
          (skipToContentWs_preserves_simpleKeyAllowed s s1 hws)
      dsimp only [] at h
      split at h
      · rename_i c hpk
        split at h
        · rename_i hlb
          have h_l3 := consumeNewline_line_succ (skipToContentComment s1) c hpk hlb
          exfalso
          split at h
          · have h_rec0 := skipToContentLoop_line_ge _ h
            have h_rec : (consumeNewline (skipToContentComment s1)).line ≤ s'.line := h_rec0
            omega
          · have h_rec := skipToContentLoop_line_ge _ h
            omega
        · injection h with e; subst e; exact h_a
      · injection h with e; subst e; exact h_a

lemma lr_blockEnds (E : List PT) (hE : ∀ t ∈ E, t.val = .blockEnd) (hne : E ≠ []) :
    ∀ acc, ∃ t, lr acc E = some t ∧ t.val = .blockEnd := by
  induction E with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    intro acc
    have ha := hE a (by simp)
    have e : lr acc (a :: l) = lr (some a) l := by
      show lr (if real a then some a else acc) l = _
      rw [show real a = true by simp [real, ha]]; rfl
    by_cases hl : l = []
    · subst hl; exact ⟨a, e, ha⟩
    · rw [e]; exact ih (fun t ht => hE t (by simp [ht])) hl _

/-- Preprocessing is a `Pre`, given that a property ending the array is on the line, no key allowed. -/
lemma pre_of {s p : ScannerState} {c : Char} (h : scanNextToken_preprocess s = .ok (some (p, c)))
    (hprop : ∀ t, lastReal s.tokens s.tokens.size = some t → t.val.isNodeProperty = true →
      t.pos.line = s.line ∧ s.simpleKeyAllowed = false) : ∃ n, Pre s p n := by
  have hline := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_line_ge h
  have hdsl := L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ h
  have hstack := L4YAML.Proofs.ScannerCorrectness.preprocess_preserves_simpleKeyStack _ _ _ h
  obtain ⟨s_u, s_skip, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have ht0 := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s s_skip hsk
  have hk0 := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_simpleKey s s_skip hsk
  have hsa : s_skip.line = s.line → s_skip.simpleKeyAllowed = s.simpleKeyAllowed := by
    unfold skipToContent at hsk; exact skipLoop_allowed_of_line_eq _ hsk
  obtain ⟨E, hE, hEl, hku, hua⟩ : ∃ E, s_u.tokens.toList = s.tokens.toList ++ E ∧
      (∀ t ∈ E, t.val = .blockEnd ∧ t.pos.line = s_u.line) ∧ s_u.simpleKey = s.simpleKey ∧
      (s_u.line = s.line → s_u.simpleKeyAllowed = s.simpleKeyAllowed) := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [ht0], by simp, hk0, hsa⟩
    · obtain ⟨E, h1, h2⟩ := unwind_toks s_skip s_skip.col
      exact ⟨E, by rw [← ht0]; exact h1, fun t ht => ⟨(h2 t ht).1, by
        rw [(h2 t ht).2]; exact (L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _).symm⟩,
        (L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_simpleKey _ _).trans hk0, fun hl =>
        (L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed _ _).trans
          (hsa ((L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _).symm.trans hl))⟩
  have hpl : (closeStaleExplicitKey (saveSimpleKey s_u)).line = s_u.line := by
    rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have hsz : s_u.tokens.size = s.tokens.size + E.length := by
    have := congrArg List.length hE; simpa using this
  have hid := @L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed s_u
  have hqt := L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_tokens (saveSimpleKey s_u)
  have hqk := L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey (saveSimpleKey s_u)
  generalize closeStaleExplicitKey (saveSimpleKey s_u) = q at *
  have hold : ∀ j, j < s.tokens.size → s_u.tokens[j]? = s.tokens[j]? := by
    intro j hj
    rw [get_of_toList hE, List.getElem?_append_left (by simpa using hj), Array.getElem?_toList]
  have hends : ∀ j, s.tokens.size ≤ j → j < s.tokens.size + E.length →
      ∃ t, s_u.tokens[j]? = some t ∧ t.val = .blockEnd ∧ t.pos.line = s_u.line := by
    intro j h1 h2
    rw [get_of_toList hE, List.getElem?_append_right (by simpa using h1)]
    have hlt : j - s.tokens.toList.length < E.length := by simp; omega
    exact ⟨E[j - s.tokens.toList.length], by simp, hEl _ (List.getElem_mem _)⟩
  refine ⟨E.length, ?_⟩
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases s_u with ⟨e1, e2⟩ | ⟨e1, e2, e3, e4⟩
  · replace e1 := hqt.trans e1
    refine ⟨?_, ?_, hline, hdsl, hstack, .inl ⟨by rw [e1, hsz], by rw [hqk, e2, hku]⟩⟩
    · intro j hj; rw [e1]; exact hold j hj
    · intro j h1 h2; rw [e1, hpl]; exact hends j h1 h2
  · replace e1 := hqt.trans e1
    rw [← hqk] at e2 e3 e4
    have hget : ∀ j, j < s_u.tokens.size → q.tokens[j]? = s_u.tokens[j]? := by
      intro j hj; rw [e1]; simp [Array.getElem?_push, Nat.ne_of_lt hj, show j ≠ s_u.tokens.size + 1 by omega]
    have hsz2 : q.tokens.size = s.tokens.size + E.length + 2 := by rw [e1]; simp [hsz]
    refine ⟨?_, ?_, hline, hdsl, hstack, .inr ⟨hsz2, e2, by rw [e3, hsz], by rw [e4, hpl]; rfl, ?_, ?_⟩⟩
    · intro j hj; rw [hget j (by omega)]; exact hold j hj
    · intro j h1 h2; rw [hget j (by omega), hpl]; exact hends j h1 h2
    · intro j hj; rw [e1, e4]
      rcases hj with rfl | rfl <;> rw [← hsz, push2_get] <;> simp
    · have htk : q.tokens.toList.take (s.tokens.size + E.length) = s.tokens.toList ++ E := by
        rw [e1]; simp only [Array.toList_push, hE, List.append_assoc]
        rw [← List.append_assoc, List.take_left' (by simp)]
      rw [lastReal_eq, htk, lr_append, ← List.take_of_length_le (Nat.le_refl s.tokens.toList.length),
        Array.length_toList, ← lastReal_eq]
      by_cases hE0 : E = []
      · subst hE0
        show propOnLine (lastReal s.tokens s.tokens.size) q.line = false
        cases hlr : lastReal s.tokens s.tokens.size with
        | none => rfl
        | some t =>
          by_cases hp : t.val.isNodeProperty = true
          · obtain ⟨h1, h2⟩ := hprop t hlr hp
            by_cases hl : t.pos.line = q.line
            · exfalso
              have h3 := hid ((hua (by omega)).trans h2)
              have := congrArg Array.size (e1.symm.trans (hqt.trans (congrArg (·.tokens) h3)))
              simp at this; omega
            · simp [propOnLine, hl]
          · simp [propOnLine, hp]
      · obtain ⟨t, ht, hv⟩ := lr_blockEnds E (fun t ht => (hEl t ht).1) hE0 (lastReal s.tokens s.tokens.size)
        rw [ht]; simp [propOnLine, hv, YamlToken.isNodeProperty]

/-! ## §4 A node property that ends the array is on the cursor's line -/

open L4YAML.Proofs.PropsAdjacent in
/-- The library's `lk` reads the kind of `lastReal`. -/
lemma lk_lr (L : List PT) : ∀ acc : Option PT,
    lk (match acc with | some t => kind t.val | none => 0) (L.map (·.val)) =
      match lr acc L with | some t => kind t.val | none => 0 := by
  induction L with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    have e : lr acc (a :: l) = lr (if real a then some a else acc) l := rfl
    rw [e, List.map_cons, lk]
    by_cases h : a.val = .placeholder
    · have h1 : real a = false := by simp [real, h]
      have h2 : L4YAML.Proofs.DirectiveRuns.nonPh a.val = false := by rw [h]; rfl
      rw [h1, h2]; exact ih acc
    · have h1 : real a = true := by simp [real, h]
      have h2 : L4YAML.Proofs.DirectiveRuns.nonPh a.val = true := by
        cases hv : a.val <;> simp_all [L4YAML.Proofs.DirectiveRuns.nonPh]
      rw [h1, h2]; exact ih (some a)

open L4YAML.Proofs.PropsAdjacent L4YAML.Proofs.DirectiveRuns in
lemma lk_lastReal (s : ScannerState) :
    lk 0 (vals s) = match lastReal s.tokens s.tokens.size with | some t => kind t.val | none => 0 := by
  rw [lastReal_eq, List.take_of_length_le (by simp)]
  exact lk_lr s.tokens.toList none

lemma lastReal_back {ts : Array PT} {t : PT} (h : ts.back? = some t) (hr : real t = true) :
    lastReal ts ts.size = some t := by
  have hsz : 0 < ts.size := by
    rcases Nat.eq_zero_or_pos ts.size with h0 | h0
    · simp [Array.back?, h0] at h
    · exact h0
  have h' : ts[ts.size - 1]? = some t := by simpa [Array.back?] using h
  have := lastReal_succ h'
  rw [show ts.size - 1 + 1 = ts.size by omega, hr] at this
  simpa using this

open L4YAML.Proofs.PropsAdjacent L4YAML.Proofs.DirectiveRuns
  L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.StreamAccum
  L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.PropsRunLineCoupling in
/-- A step that leaves a property last pushed it at the cursor and stayed on the line. -/
lemma propLine_step {s s' : ScannerState} (h_ok : scanNextToken s = .ok (some s')) (hL : LastProp s)
    (hne : lk 0 (vals s') ≠ 0) : ∃ t, s'.tokens.back? = some t ∧ t.pos.line = s'.line := by
  obtain ⟨p, c, h_pre, hext, hk⟩ := step_shape h_ok
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre
  rcases hk with hd | hr | ⟨-, -, -, -, hc⟩
  · exfalso
    have h1 := scanDirective_allowDirectives hd
    rw [preprocess_preserves_allowDirectives _ _ _ h_pre] at h1
    rcases lk_plainExt (directive_plainExt hd) with h | h
    · rcases lk_plainExt hext.plainExt with h' | h'
      · rw [h, h'] at hne; rw [(hL hne).1] at h1; cases h1
      · exact hne (h.trans h')
    · exact hne h
  · exact absurd (lk_resReal hr) hne
  · generalize hq : (if p.allowDirectives then { p with allowDirectives := false, documentEverStarted := true }
        else p) = q at hc
    have hqpk : q.peek? = some c := by subst hq; split <;> exact hpk
    obtain ⟨t, htk, ht⟩ := dispatchContent_tokens_push_node hc
    have hnp : nonPh t = true := by
      rcases htk with h | h <;> cases t <;> simp_all [nonPh, YamlToken.isNodeBody, YamlToken.isNodeProperty]
    have hlk : lk 0 (vals s') = kind t := by
      simp only [vals, toks, ht, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
      exact lk_plain_real _ _ _ hnp
    have hcp : c = '&' ∨ c = '!' := by
      refine Classical.byContradiction fun hcn => ?_
      obtain ⟨t2, hb, ht2⟩ := dispatchContent_tokens_push hc (fun h => hcn (.inl h)) (fun h => hcn (.inr h))
      have : t2 = t := by
        have := (Array.push_inj_right.mp (ht2.symm.trans ht))
        simpa using congrArg Positioned.val this
      subst this
      apply hne; rw [hlk]
      cases t2 <;> simp_all [kind, YamlToken.isNodeBody]
    have hsk : s'.line = q.line := by
      rcases hcp with rfl | rfl
      · exact (dispatchContent_anchor_line_nic hqpk hc).1
      · exact (dispatchContent_tag_line_nic hqpk hc).1
    exact ⟨_, by rw [ht, Array.back?_push], by rw [hsk]; rfl⟩

open L4YAML.Proofs.PropsAdjacent in
lemma lastProp_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) : LastProp s := by
  induction path with
  | seed => exact (Inv_seed input).1
  | step _ h ih => exact ih.step h

open L4YAML.Proofs.PropsAdjacent L4YAML.Proofs.DirectiveRuns in
/-- **A property that is the last real token** is on the cursor's line, with no key allowed. -/
lemma prop_last {input : String} {s : ScannerState} (path : ScanPrefix input s) {t : PT}
    (ht : lastReal s.tokens s.tokens.size = some t) (hp : t.val.isNodeProperty = true) :
    t.pos.line = s.line ∧ s.simpleKeyAllowed = false := by
  have hk : kind t.val ≠ 0 := by cases hv : t.val <;> simp_all [kind, YamlToken.isNodeProperty]
  have hne : lk 0 (vals s) ≠ 0 := by rw [lk_lastReal, ht]; exact hk
  obtain ⟨-, hal, t', hb, hk', -⟩ := lastProp_of_prefix path hne
  have hr : real t' = true := by
    rw [← hk'] at hne
    cases hv : t'.val <;> simp_all [real, kind]
  have e : t = t' := Option.some.inj (ht.symm.trans (lastReal_back hb hr))
  subst e
  refine ⟨?_, hal⟩
  cases path with
  | seed =>
    obtain ⟨t0, h0, hv0, -⟩ := seed_tokens input
    rw [h0] at hb
    obtain rfl : t0 = t := by simpa using hb
    rw [hv0] at hp; cases hp
  | step q h =>
    obtain ⟨t2, hb2, hl⟩ := propLine_step h (lastProp_of_prefix q) hne
    rw [hb] at hb2; cases hb2; exact hl

/-! ## §5 The dispatchers -/

lemma keySub_of {p s' : ScannerState} (hst : s'.simpleKeyStack = p.simpleKeyStack)
    (hk : s'.simpleKey.possible = true → p.simpleKey.possible = true ∧
      p.simpleKey.tokenIndex = s'.simpleKey.tokenIndex ∧ p.simpleKey.pos = s'.simpleKey.pos) :
    KeySub p s' := by
  intro k hk'
  obtain ⟨h | h, hp⟩ := mem_live.1 hk'
  · subst h
    obtain ⟨h1, h2, h3⟩ := hk hp
    exact ⟨_, mem_live.2 ⟨.inl rfl, h1⟩, h2, h3⟩
  · exact ⟨k, mem_live.2 ⟨.inr (hst ▸ h), hp⟩, rfl, rfl⟩

/-- A dispatcher that only appends, on the line, neither a marker nor a block start. -/
lemma disp_append {p s' : ScannerState} {N : List PT} (ht : s'.tokens.toList = p.tokens.toList ++ N)
    (hN : ∀ t ∈ N, t.pos.line = p.line ∧ t.val ≠ .documentStart ∧ t.val ≠ .blockSequenceStart ∧
      t.val ≠ .blockMappingStart)
    (hkeys : KeySub p s') (hdsl : s'.docStartLine = p.docStartLine) : Disp p s' := by
  have hold : ∀ j, j < p.tokens.size → s'.tokens[j]? = p.tokens[j]? := by
    intro j hj
    rw [get_of_toList ht, List.getElem?_append_left (by simpa using hj), Array.getElem?_toList]
  have hnew : ∀ j t, p.tokens.size ≤ j → s'.tokens[j]? = some t → t ∈ N := by
    intro j t hj h
    rw [get_of_toList ht, List.getElem?_append_right (by simpa using hj)] at h
    exact List.mem_of_getElem? h
  refine ⟨?_, fun j hj => .inl (hold j hj), fun j t hj h => (hN t (hnew j t hj h)).1, hkeys, .inr ⟨hdsl, ?_, ?_⟩⟩
  · have := congrArg List.length ht; simp at this; omega
  · intro j hj h
    simp only [valAt, Option.map_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    exact (hN t (hnew j t hj h1)).2.1 h2
  · intro j hj h
    exfalso
    rcases h with h | h <;> simp only [valAt, Option.map_eq_some_iff] at h <;> obtain ⟨t, h1, h2⟩ := h
    · exact (hN t (hnew j t hj h1)).2.2.1 h2
    · exact (hN t (hnew j t hj h1)).2.2.2 h2

/-- A push of one token, as a `Disp`. -/
lemma disp_push {p s' : ScannerState} {t : PT} (ht : s'.tokens = p.tokens.push t)
    (hl : t.pos.line = p.line) (hv : t.val ≠ .documentStart ∧ t.val ≠ .blockSequenceStart ∧
      t.val ≠ .blockMappingStart) (hkeys : KeySub p s') (hdsl : s'.docStartLine = p.docStartLine) :
    Disp p s' :=
  disp_append (N := [t]) (by simp [ht]) (by simpa using ⟨hl, hv⟩) hkeys hdsl

/-! ### The register's frame lemmas below the dispatchers (twins of the `explicitKeyStack` family) -/

section frames
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.CloseStaleExplicitKey L4YAML.CharPredicates
  L4YAML.Proofs.FlowAdjacency

lemma skipToEndOfLineLoop_preserves_docStartLine (s : ScannerState) (fuel : Nat) :
    (skipToEndOfLineLoop s fuel).docStartLine = s.docStartLine := by
  induction fuel generalizing s with
  | zero => unfold skipToEndOfLineLoop; rfl
  | succ _ ih =>
    unfold skipToEndOfLineLoop; split
    · split
      · rfl
      · exact (ih _).trans (advance_preserves_docStartLine _)
    · rfl

lemma skipToEndOfLine_preserves_docStartLine (s : ScannerState) :
    (skipToEndOfLine s).docStartLine = s.docStartLine := by
  unfold skipToEndOfLine; exact skipToEndOfLineLoop_preserves_docStartLine s _

lemma collectVersionMinorLoop_preserves_docStartLine (s : ScannerState) (minor : String) (fuel : Nat) :
    (collectVersionMinorLoop s minor fuel).snd.docStartLine = s.docStartLine := by
  induction fuel generalizing s minor with
  | zero => unfold collectVersionMinorLoop; rfl
  | succ fuel' ih =>
    unfold collectVersionMinorLoop; split
    · split
      · rw [ih]; exact advance_preserves_docStartLine s
      · rfl
    · rfl

lemma collectVersionMajorLoop_preserves_docStartLine (s : ScannerState) (major : String) (fuel : Nat) :
    (collectVersionMajorLoop s major fuel).snd.docStartLine = s.docStartLine := by
  induction fuel generalizing s major with
  | zero => unfold collectVersionMajorLoop; rfl
  | succ fuel' ih =>
    unfold collectVersionMajorLoop; split
    · exact advance_preserves_docStartLine s
    · split
      · rw [ih]; exact advance_preserves_docStartLine s
      · rfl
    · rfl

lemma collectDirectiveNameLoop_preserves_docStartLine (s : ScannerState) (name : String) (fuel : Nat) :
    (collectDirectiveNameLoop s name fuel).snd.docStartLine = s.docStartLine := by
  induction fuel generalizing s name with
  | zero => unfold collectDirectiveNameLoop; rfl
  | succ fuel' ih =>
    unfold collectDirectiveNameLoop; split
    · split
      · rw [ih]; exact advance_preserves_docStartLine s
      · rfl
    · rfl

lemma collectTagPrefixLoop_preserves_docStartLine (s : ScannerState) (pfx : String) (fuel : Nat) :
    (collectTagPrefixLoop s pfx fuel).snd.docStartLine = s.docStartLine := by
  induction fuel generalizing s pfx with
  | zero => unfold collectTagPrefixLoop; rfl
  | succ fuel' ih =>
    unfold collectTagPrefixLoop; split
    · split
      · rw [ih]; exact advance_preserves_docStartLine s
      · rfl
    · rfl

lemma collectTagHandleDirectiveLoop_preserves_docStartLine (s : ScannerState) (handle : String) (fuel : Nat) :
    (collectTagHandleDirectiveLoop s handle fuel).snd.docStartLine = s.docStartLine := by
  induction fuel generalizing s handle with
  | zero => unfold collectTagHandleDirectiveLoop; rfl
  | succ fuel' ih =>
    unfold collectTagHandleDirectiveLoop; split
    · split
      · rw [ih]; exact advance_preserves_docStartLine s
      · rfl
    · rfl

lemma scanDirective_preserves_docStartLine (s : ScannerState) (s' : ScannerState)
    (h : scanDirective s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanDirective at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · -- YAML directive (match wrapper)
      split at h
      · rename_i s_inner h_inner
        have h_eq := Except.ok.inj h; subst h_eq
        rw [skipToEndOfLine_preserves_docStartLine]
        unfold scanYamlDirective at h_inner
        simp only [bind, Except.bind] at h_inner
        split at h_inner <;> try contradiction
        repeat (any_goals (split at h_inner))
        all_goals (try contradiction)
        all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
        all_goals (try simp [emitAt_preserves_docStartLine, skipWhitespace_preserves_docStartLine,
              collectVersionMinorLoop_preserves_docStartLine,
              collectVersionMajorLoop_preserves_docStartLine])
        all_goals (rw [collectDirectiveNameLoop_preserves_docStartLine, advance_preserves_docStartLine])
      · contradiction
    · split at h
      · -- TAG directive (match wrapper)
        split at h
        · rename_i s_inner h_inner
          have h_eq := Except.ok.inj h; subst h_eq
          rw [skipToEndOfLine_preserves_docStartLine]
          unfold scanTagDirective at h_inner
          dsimp only [] at h_inner
          simp only [bind, Except.bind] at h_inner
          split at h_inner
          · contradiction  -- [89]: a malformed `%TAG` handle is refused
          split at h_inner
          · contradiction  -- [39]: a malformed `%` escape in the `%TAG` prefix is refused
          split at h_inner <;> try (split at h_inner <;> try contradiction)
          all_goals (try contradiction)
          all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
          all_goals simp [emitAt_preserves_docStartLine, collectTagPrefixLoop_preserves_docStartLine,
                skipWhitespace_preserves_docStartLine,
                collectTagHandleDirectiveLoop_preserves_docStartLine,
                collectDirectiveNameLoop_preserves_docStartLine,
                advance_preserves_docStartLine]
        · contradiction
      · simp only [Except.ok.injEq] at h; subst h
        simp [skipToEndOfLine_preserves_docStartLine, skipWhitespace_preserves_docStartLine,
              collectDirectiveNameLoop_preserves_docStartLine, advance_preserves_docStartLine]

lemma advanceNLoop_preserves_docStartLine (s : ScannerState) (n : Nat) :
    (s.advanceNLoop n).docStartLine = s.docStartLine := by
  induction n generalizing s with
  | zero => unfold ScannerState.advanceNLoop; rfl
  | succ _ ih =>
    unfold ScannerState.advanceNLoop
    exact (ih s.advance).trans (advance_preserves_docStartLine s)

lemma advanceN_preserves_docStartLine (s : ScannerState) (n : Nat) :
    (s.advanceN n).docStartLine = s.docStartLine := by
  unfold ScannerState.advanceN; exact advanceNLoop_preserves_docStartLine s n

lemma scanDocumentEnd_preserves_docStartLine (s : ScannerState) (s' : ScannerState)
    (h : scanDocumentEnd s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advanceN_preserves_docStartLine, emit_preserves_docStartLine,
        unwindIndents_preserves_docStartLine]

lemma scanFlowEntry_preserves_docStartLine (s : ScannerState) (s' : ScannerState)
    (h : scanFlowEntry s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advance_preserves_docStartLine, emit_preserves_docStartLine]

lemma pushSequenceIndent_preserves_docStartLine (s : ScannerState) (col : Int) :
    (pushSequenceIndent s col).docStartLine = s.docStartLine := by
  unfold pushSequenceIndent; split
  · simp [emit_preserves_docStartLine]
  · rfl

lemma scanBlockEntry_preserves_docStartLine (s : ScannerState) (s' : ScannerState)
    (h : scanBlockEntry s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advance_preserves_docStartLine, emit_preserves_docStartLine,
                  pushSequenceIndent_preserves_docStartLine]

lemma pushMappingIndent_preserves_docStartLine (s : ScannerState) (col : Int) :
    (pushMappingIndent s col).docStartLine = s.docStartLine := by
  unfold pushMappingIndent; split
  · simp [emit_preserves_docStartLine]
  · rfl

lemma scanKey_preserves_docStartLine (s : ScannerState) (s' : ScannerState)
    (h : scanKey s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advance_preserves_docStartLine, emit_preserves_docStartLine,
                  pushMappingIndent_preserves_docStartLine]

lemma scanValuePrepare_preserves_docStartLine (s : ScannerState) :
    (scanValuePrepare s).docStartLine = s.docStartLine := by
  unfold scanValuePrepare
  split
  · split
    · split <;> rfl
    · rfl
  · split
    · rfl
    · split
      · exact pushMappingIndent_preserves_docStartLine s s.col
      · rfl

lemma scanValue_preserves_docStartLine (s : ScannerState) (s' : ScannerState)
    (h : scanValue s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  -- Three guards since item 31: validate, indent-tab check, tab check
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h; subst h
  simp [advance_preserves_docStartLine, emit_preserves_docStartLine,
        scanValuePrepare_preserves_docStartLine]
  unfold scanValueClearKey; split
  · split
    · rfl
    · split <;> rfl
  · rfl


end frames

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency in
lemma disp_flow {p s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some s')) : Disp p s' := by
  suffices hs : ∃ t : PT, s'.tokens = p.tokens.push t ∧ t.pos = p.currentPos ∧
      (t.val ≠ .documentStart ∧ t.val ≠ .blockSequenceStart ∧ t.val ≠ .blockMappingStart) ∧
      s'.docStartLine = p.docStartLine ∧
      ((s'.simpleKeyStack = p.simpleKeyStack ∨ s'.simpleKeyStack = p.simpleKeyStack.push p.simpleKey) ∧
          s'.simpleKey.possible = false ∨
        s'.simpleKeyStack = p.simpleKeyStack.pop ∧ s'.simpleKey = p.simpleKeyStack.back?.getD {}) by
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := hs
    refine disp_push h1 (by rw [h2]; rfl) h3 ?_ h4
    intro k hk
    obtain ⟨hm, hp⟩ := mem_live.1 hk
    refine ⟨k, mem_live.2 ⟨?_, hp⟩, rfl, rfl⟩
    rcases h5 with ⟨hst, hf⟩ | ⟨hst, hb⟩
    · rcases hm with rfl | hm
      · rw [hf] at hp; cases hp
      · rcases hst with e | e
        · exact .inr (e ▸ hm)
        · rw [e] at hm; simp at hm; rcases hm with hm | rfl
          · exact .inr (by simpa using hm)
          · exact .inl rfl
    · rcases hm with rfl | hm
      · rw [hb] at hp ⊢
        cases hbk : p.simpleKeyStack.back? with
        | none => rw [hbk] at hp; cases hp
        | some k => right; simpa using Array.mem_of_back? hbk
      · rw [hst] at hm; right
        have hm' : k ∈ p.simpleKeyStack.pop := Array.mem_toList_iff.1 hm
        exact Array.mem_toList_iff.2 (L4YAML.Proofs.ColFloor.mem_of_mem_pop hm')
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h))
  all_goals first
    | (cases h; done)
    | (rename_i v hv
       unfold scanFlowEntry at hv
       simp only [bind, Except.bind] at hv
       repeat (any_goals (split at hv))
       all_goals (try contradiction)
       all_goals (simp only [Except.ok.injEq] at hv; subst hv)
       all_goals
         refine ⟨{ pos := p.currentPos, val := .flowEntry }, ?_, rfl, by simp, ?_, .inl ⟨.inl ?_, rfl⟩⟩
         · dsimp only []; rw [advance_preserves_tokens]; rfl
         · simp [advance_preserves_docStartLine, ScannerState.emit]
         · simp [advance_preserves_simpleKeyStack, ScannerState.emit])
    | (refine ⟨{ pos := p.currentPos, val := .flowSequenceStart }, ?_, rfl, by simp, ?_, ?_⟩
       · dsimp only [scanFlowSequenceStart]; rw [advance_preserves_tokens]; rfl
       · simp [scanFlowSequenceStart, advance_preserves_docStartLine, ScannerState.emit]
       · simp [scanFlowSequenceStart, advance_preserves_simpleKeyStack, advance_preserves_simpleKey,
           ScannerState.emit])
    | (refine ⟨{ pos := p.currentPos, val := .flowSequenceEnd }, ?_, rfl, by simp, ?_, ?_⟩
       · dsimp only [scanFlowSequenceEnd]; rw [advance_preserves_tokens]; rfl
       · simp [scanFlowSequenceEnd, advance_preserves_docStartLine, ScannerState.emit]
       · simp [scanFlowSequenceEnd, advance_preserves_simpleKeyStack, ScannerState.emit])
    | (refine ⟨{ pos := p.currentPos, val := .flowMappingStart }, ?_, rfl, by simp, ?_, ?_⟩
       · dsimp only [scanFlowMappingStart]; rw [advance_preserves_tokens]; rfl
       · simp [scanFlowMappingStart, advance_preserves_docStartLine, ScannerState.emit]
       · simp [scanFlowMappingStart, advance_preserves_simpleKeyStack, advance_preserves_simpleKey,
           ScannerState.emit])
    | (refine ⟨{ pos := p.currentPos, val := .flowMappingEnd }, ?_, rfl, by simp, ?_, ?_⟩
       · dsimp only [scanFlowMappingEnd]; rw [advance_preserves_tokens]; rfl
       · simp [scanFlowMappingEnd, advance_preserves_docStartLine, ScannerState.emit]
       · simp [scanFlowMappingEnd, advance_preserves_simpleKeyStack, ScannerState.emit])

end L4YAML.Tests.Guards.PositionalStepProofs
