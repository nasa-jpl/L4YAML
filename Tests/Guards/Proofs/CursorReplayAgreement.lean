module
public import L4YAML.Proofs.GrammarEquivalence.OwedStatement
public import L4YAML.Proofs.Scanner.CursorReplay

/-!
# `cursorOf` is the scanner's cursor along a scan (item 897)

`cursorOf` (the recomputation `rewind` uses) agrees with the library's `cursorAt` at every offset
that does not split a `\r\n` pair, so `cursor_of_prefix` gives `cursorOf input s.offset =
(s.line, s.col)` at every `ScanPrefix` state, and `rewind`'s cursor is the scanner's wherever a scan
state has its offset.  No `Owed` leaf is proved here.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.CursorReplayAgreement
open L4YAML L4YAML.Scanner L4YAML.Proofs.CouplingBridge L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)

/-- `utf8GetAux?` at the byte boundary of a prefix reads the head of what follows. -/
lemma utf8GetAux?_at_boundary (pre suf : List Char) (base : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux? (pre ++ suf) base ⟨base.byteIdx + listByteSize pre⟩ = suf.head? := by
  induction pre generalizing base with
  | nil =>
    cases suf with
    | nil => simp [listByteSize, String.Pos.Raw.utf8GetAux?]
    | cons c r => simp [listByteSize, String.Pos.Raw.utf8GetAux?]
  | cons p ps ih =>
    simp only [List.cons_append, listByteSize]
    rw [String.Pos.Raw.utf8GetAux?]
    have hne : base ≠ ⟨base.byteIdx + (p.utf8Size + listByteSize ps)⟩ := by
      intro heq
      have := congrArg String.Pos.Raw.byteIdx heq
      simp at this
      have := Char.utf8Size_pos p
      omega
    simp [hne]
    rw [show (⟨base.byteIdx + (p.utf8Size + listByteSize ps)⟩ : String.Pos.Raw) =
            ⟨(base + p).byteIdx + listByteSize ps⟩ from by ext; simp; omega]
    exact ih (base + p)

/-- A loop whose body always yields keeps an invariant; a measure the body lowers ends at 0. -/
lemma forIn_inv {β : Type} (Inv : β → Prop) (μ : β → Nat) (F : Nat → β → Id (ForInStep β))
    (hF : ∀ x b, Inv b → ∃ b', F x b = pure (.yield b') ∧ Inv b' ∧ μ b' ≤ μ b - 1) :
    ∀ (l : List Nat) (b : β) (r : Id β), Inv b → μ b ≤ l.length → forIn l b F = r →
      Inv r.run ∧ μ r.run = 0
  | [], b, _, hi, hm, rfl => ⟨hi, by simpa using hm⟩
  | x :: l, b, _, hi, hm, rfl => by
    obtain ⟨b', hb, hi', hm'⟩ := hF x b hi
    rw [List.forIn_cons, hb]
    exact forIn_inv Inv μ F hF l b' _ hi' (by simp at hm; omega) rfl

/-- The loop's state against the characters read: behind a `\r` in front of its `\n` the line is one
short and the column is not read; elsewhere both are `cursorAt`. -/
def Q (pk rest : List Char) (line col : Nat) : Prop :=
  if pk.getLast? = some '\r' ∧ rest.head? = some '\n' then line + 1 = lineBreaks pk
  else (line, col) = cursorAt pk

lemma Q_neg {pk rest : List Char} {l c : Nat} (h : ¬ (pk.getLast? = some '\r' ∧ rest.head? = some '\n')) :
    Q pk rest l c = ((l, c) = cursorAt pk) := by unfold Q; simp [h]
lemma Q_pos {pk rest : List Char} {l c : Nat} (h : pk.getLast? = some '\r' ∧ rest.head? = some '\n') :
    Q pk rest l c = (l + 1 = lineBreaks pk) := by unfold Q; simp [h]

/-- **`cursorOf` is `cursorAt`** at an offset that does not split a `\r\n` pair. -/
lemma cursorOf_eq_cursorAt {input : String} {pre rest : List Char} (hs : input.toList = pre ++ rest)
    (hx : ¬ (pre.getLast? = some '\r' ∧ rest.head? = some '\n')) :
    cursorOf input (listByteSize pre) = cursorAt pre := by
  unfold cursorOf
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  let Inv : String.Pos.Raw × Nat × Nat → Prop := fun st =>
    ∃ pk mid, pre = pk ++ mid ∧ listByteSize pk = st.1.byteIdx ∧ Q pk (mid ++ rest) st.2.1 st.2.2
  let μ : String.Pos.Raw × Nat × Nat → Nat := fun st => listByteSize pre - st.1.byteIdx
  generalize hr : forIn (m := Id) (List.range' 0 [:listByteSize pre].size) _ _ = r
  refine (fun (h : Inv r.run ∧ μ r.run = 0) => ?_) (forIn_inv Inv μ _ ?_ _ _ r
    ⟨[], pre, rfl, rfl, by unfold Q; simp [cursorAt, lineBreaks, lineBreaksRev, stripBOM, colOf, colRev]⟩
    (by simp [μ, Std.Legacy.Range.size]) hr)
  · obtain ⟨⟨pk, mid, hp, hb, hq⟩, hm⟩ := h
    have hmid : mid = [] := by
      match mid, hp with
      | [], _ => rfl
      | c :: m, hp =>
        have := Char.utf8Size_pos c
        simp only [μ, hp, listByteSize_append, listByteSize, ← hb] at hm; omega
    subst hmid
    simp only [List.append_nil] at hp; subst hp
    simp only [List.nil_append] at hq
    rw [Q_neg hx] at hq
    exact hq
  · rintro _ ⟨p, line, col⟩ ⟨pk, mid, hp, hb, hq⟩
    dsimp only at hb hq ⊢
    by_cases hlt : p.byteIdx < listByteSize pre
    · simp only [hlt, ↓reduceIte]
      match mid, hp, hq with
      | [], hp, _ => simp only [List.append_nil] at hp; rw [hp, hb] at hlt; omega
      | c :: m, hp, hq =>
        have hin : input.toList = pk ++ c :: (m ++ rest) := by rw [hs, hp]; simp
        have hget : String.Pos.Raw.get input p = c := by
          have := utf8GetAux_at_boundary pk c (m ++ rest) 0
          rw [show p = ⟨p.byteIdx⟩ from rfl, get_eq_utf8GetAux, hin, ← hb]; simpa using this
        have hnext : (String.Pos.Raw.next input p).byteIdx = listByteSize (pk ++ [c]) := by
          rw [show p = ⟨p.byteIdx⟩ from rfl, next_byteIdx]
          rw [show (⟨p.byteIdx⟩ : String.Pos.Raw) = p from rfl, hget, listByteSize_append, hb]
          simp [listByteSize]
        have hget? : String.Pos.Raw.get? input (String.Pos.Raw.next input p) = (m ++ rest).head? := by
          have := utf8GetAux?_at_boundary (pk ++ [c]) (m ++ rest) 0
          rw [show String.Pos.Raw.next input p = ⟨(String.Pos.Raw.next input p).byteIdx⟩ from rfl, hnext]
          show String.Pos.Raw.utf8GetAux? input.toList 0 _ = _
          rw [hin]; simpa using this
        have hmu : μ (String.Pos.Raw.next input p, line, col) ≤ μ (p, line, col) - 1 := by
          have := Char.utf8Size_pos c
          simp only [μ, hnext, listByteSize_append, listByteSize, hb]; omega
        have hpre : pre = (pk ++ [c]) ++ m := by rw [hp]; simp
        have key : ∀ l' c', Q (pk ++ [c]) (m ++ rest) l' c' →
            ∃ b', (pure (ForInStep.yield (String.Pos.Raw.next input p, l', c')) : Id _) = pure (.yield b') ∧
              Inv b' ∧ μ b' ≤ μ (p, line, col) - 1 :=
          fun l' c' hq' => ⟨_, rfl, ⟨pk ++ [c], m, hpre, hnext.symm, hq'⟩, hmu⟩
        rw [hget, hget?]
        by_cases h1 : (c == '\r' && (m ++ rest).head? == some '\n') = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨rfl, h1⟩ := h1
          refine key _ _ ?_
          rw [Q_neg (by simp)] at hq
          rw [Q_pos ⟨by simp, h1⟩, lineBreaks_snoc]
          simp only [cursorAt, Prod.mk.injEq] at hq
          simp [hq.1]; omega
        · simp only [h1]
          have hnx : ¬ ((pk ++ [c]).getLast? = some '\r' ∧ (m ++ rest).head? = some '\n') := by
            rintro ⟨ha, hb'⟩; exact h1 (by simp at ha; simp [ha, hb'])
          by_cases h2 : (c == '\n' || c == '\r') = true
          · simp only [h2, ↓reduceIte]
            refine key _ _ ?_
            rw [Q_neg hnx, cursorAt, stripBOM_snoc (fun _ => by rintro rfl; simp at h2), colOf_snoc, h2,
              lineBreaks_snoc]
            simp only [Prod.mk.injEq]
            by_cases hc : c = '\r'
            · subst hc
              rw [Q_neg (by simp)] at hq
              simp only [cursorAt, Prod.mk.injEq] at hq
              simp [hq.1]; omega
            · have hc' : c = '\n' := by simpa [hc] using h2
              subst hc'
              by_cases hl : pk.getLast? = some '\r'
              · rw [Q_pos ⟨hl, rfl⟩] at hq; simp [hl]; omega
              · rw [Q_neg (fun h => hl h.1)] at hq
                simp only [cursorAt, Prod.mk.injEq] at hq
                simp [hl, hq.1]; omega
          · simp only [h2]
            have hcn : c ≠ '\n' := by rintro rfl; simp at h2
            have hcr : c ≠ '\r' := by rintro rfl; simp at h2
            rw [Q_neg (fun h => hcn (by simpa using h.2))] at hq
            simp only [cursorAt, Prod.mk.injEq] at hq
            have hnx' : ¬ ((pk ++ [c]).getLast? = some '\r' ∧ (m ++ rest).head? = some '\n') := by
              rintro ⟨ha, -⟩; simp at ha; exact hcr ha
            by_cases h3 : (p.byteIdx == 0 && c == '\uFEFF') = true
            · simp only [h3, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at h3
              obtain ⟨h0, rfl⟩ := h3
              have hpk : pk = [] := by
                match pk, hb with
                | [], _ => rfl
                | d :: _, hb => have := Char.utf8Size_pos d; simp [listByteSize] at hb; omega
              subst hpk
              refine key _ _ ?_
              rw [Q_neg hnx']
              simp [cursorAt, stripBOM, colOf, colRev, hq.1, lineBreaks, lineBreaksRev]
            · simp only [h3]
              refine key _ _ ?_
              rw [Q_neg hnx', cursorAt, stripBOM_snoc (fun hpk hc => h3 (by subst hpk; simp [listByteSize] at hb; simp [← hb, hc])),
                colOf_snoc, lineBreaks_snoc]
              simp [h2, hcn, hcr, hq.1, hq.2]
    · simp only [hlt, ↓reduceIte]
      exact ⟨_, rfl, ⟨pk, mid, hp, hb, hq⟩, by simp only [μ]; omega⟩

/-- **The recomputed cursor is the scanner's** at every state of a scan. -/
lemma cursorOf_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    cursorOf input s.offset = (s.line, s.col) := by
  obtain ⟨pre, rest, hs, ho, hx, hc⟩ := cursor_of_prefix path
  rw [← ho, cursorOf_eq_cursorAt hs hx, hc]

/-- `rewind`'s line and column are `cursorOf` at its offset. -/
lemma rewind_cursorOf {i : String} {s s₀ : ScannerState} (h : rewind i s = some s₀) :
    (s₀.line, s₀.col) = cursorOf i s₀.offset := by
  unfold rewind at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨off, -, rfl⟩ := h
      rfl

/-- **`rewind`'s cursor is the scanner's** wherever a state of the scan has its offset. -/
lemma rewind_cursor_of_prefix {i : String} {s s₀ t : ScannerState} (h : rewind i s = some s₀)
    (path : ScanPrefix i t) (ho : t.offset = s₀.offset) : (s₀.line, s₀.col) = (t.line, t.col) := by
  rw [rewind_cursorOf h, ← ho, cursorOf_of_prefix path]

/-- info: 'L4YAML.Tests.Guards.CursorReplayAgreement.cursorOf_of_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cursorOf_of_prefix

/-- info: 'L4YAML.Tests.Guards.CursorReplayAgreement.rewind_cursor_of_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rewind_cursor_of_prefix

/-- info: 'L4YAML.Proofs.CursorReplay.cursor_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms L4YAML.Proofs.CursorReplay.cursor_of_prefix

end L4YAML.Tests.Guards.CursorReplayAgreement
