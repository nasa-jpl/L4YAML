import Tests.Guards.Proofs.PlainKeyPieces
import Tests.AdversarialInstantiation.OwedSideTie
import Tests.AdversarialInstantiation.PlainHeadRows
/-! Item 1023, the pricing step: what each column of `P1023R.cols` says of the constant it reads.  `_iff`: at a step
the column is the constant, both ways.  `key_sound`: every key `P1023R.keyRests` reads is a grammar derivation, so a
key built with a false conclusion refutes the stated constant at that step (`_refuted`); no key built shows nothing
(the reader builds one-line plain keys only).  `_row`: the constant gives the column. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected L4YAML.Tests.Guards.PlainLoopFacts
open L4YAML.Tests.Guards.PlainKeyPieces
open Tests.AdversarialInstantiation.P1021R (at_ structB lineB endB qSavedB)
open Tests.AdversarialInstantiation.P1023R
namespace Tests.AdversarialInstantiation.P1023T
variable {i : String} {s s' p : ScannerState} {c : Char}

/-! ## The step -/

/-- a step whose column `plainAtB` is true is the `plain` arm's -/
lemma at_of_row (hs : scanNextToken s = .ok (some s')) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (h : plainAtB p c = true) : Arm.plain.At p c s' := by
  obtain ⟨p', c', hp', harm⟩ := L4YAML.Tests.Guards.PositionalStepProofs.step_arms hs
  rw [hp] at hp'; cases hp'
  simp only [plainAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h7, h1⟩, h2⟩, h3⟩ := h
  rcases harm with hx | hx | hx | ⟨-, hc⟩
  · rw [hx] at h1; simp [noneB] at h1
  · rw [hx] at h2; simp [noneB] at h2
  · rw [hx] at h3; simp [noneB] at h3
  · exact ⟨by revert h1; unfold noneB; split <;> simp_all, h7, hc⟩

section Iff
variable (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s')
include hp hat
lemma kept_iff : keptB p s' = true ↔ KeptPlain s s' :=
  ⟨fun h p' c' hp' _ => by rw [hp] at hp'; cases hp'; simpa [keptB] using h,
   fun h => by simpa [keptB] using h p c hp hat⟩
lemma across_iff (ha : p.simpleKeyAllowed = true) (hfl : p.inFlow = false) : acrossB p s' = true ↔ AcrossPlain s s' :=
  ⟨fun h p' c' hp' _ _ _ => by rw [hp] at hp'; cases hp'; exact of_decide_eq_true h,
   fun h => decide_eq_true (h p c hp hat ha hfl)⟩
lemma possible_iff (ha : p.simpleKeyAllowed = true) (hfl : p.inFlow = false) :
    s'.simpleKey.possible = true ↔ PossiblePlain s s' :=
  ⟨fun h p' c' hp' _ _ _ => by rw [hp] at hp'; cases hp'; exact h, fun h => h p c hp hat ha hfl⟩
lemma col_iff : colB i s p = true ↔ ColPlain i s s' :=
  ⟨fun h p' c' hp' _ => by rw [hp] at hp'; cases hp'; simpa [colB] using h,
   fun h => by simpa [colB] using h p c hp hat⟩
lemma allowed_iff : p.simpleKeyAllowed = true ↔ AllowedPlain s s' :=
  ⟨fun h p' c' hp' _ => by rw [hp] at hp'; cases hp'; exact h, fun h => h p c hp hat⟩
lemma noStruct_iff (hs : scanNextToken s = .ok (some s')) : structB p c = true ↔ NoStructPlain s s' :=
  ⟨fun h p' c' _ hp' _ => by rw [hp] at hp'; cases hp'; unfold structB at h; split at h <;> simp_all,
   fun h => by simp [structB, h p c hs hp hat]⟩
end Iff

lemma flowStop_iff : flowStopB i s s' = true ↔ FlowStop i s s' := decide_eq_true_iff
lemma concl_iff : conclB i s s' = true ↔
    (keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col) := decide_eq_true_iff
/-- a character `cpB` rejects is not `CP`'s -/
lemma not_cp_of_row {r : List Char} {col : Nat} (h : cpB c = false) : ¬ Hd CP ⟨c :: r, col⟩ := by
  rintro ⟨ch, r', col', he, -, -, h1, h2, h3, h4, h5, h6⟩
  cases he
  simp [cpB, h1, h2, h3, h4, h5, h6] at h

/-! ## The reader's keys are the grammar's -/

lemma whites (cs : List Char) (col : Nat) : ∃ col', GStar SSWhite ⟨cs, col⟩ ⟨cs.dropWhile blankB, col'⟩ := by
  induction cs generalizing col with
  | nil => exact ⟨col, .nil _⟩
  | cons x r ih =>
    by_cases hx : blankB x = true
    · obtain ⟨col', h⟩ := ih (col + 1)
      refine ⟨col', ?_⟩
      rw [List.dropWhile_cons_of_pos hx]
      have hw : SSWhite ⟨x :: r, col⟩ ⟨r, col + 1⟩ := by
        simp only [blankB, Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl
        · exact .space _ _
        · exact .tab _ _
      exact .cons _ _ _ hw h
    · rw [List.dropWhile_cons_of_neg hx]; exact ⟨col, .nil _⟩

lemma entry_sound {k : YamlContext} {cs t : List Char} (h : entry k cs = some t) (col : Nat) :
    ∃ col', SNbNsPlainInLineEntry k ⟨cs, col⟩ ⟨t, col'⟩ := by
  unfold entry at h
  split at h
  · cases h
  · rename_i ch r
    split at h
    · rename_i hc; subst hc; cases h; exact ⟨col + 1, .hash _ _ _ (.mk _ _)⟩
    · obtain ⟨c1, hw⟩ := whites (ch :: r) col
      split at h
      · cases h
      · rename_i x t' hd
        rw [hd] at hw
        split at h
        · rename_i hs; cases h
          exact ⟨c1 + 1, .mk _ _ _ _ hw (.safe _ _ _ _ hs.1 hs.2.1 hs.2.2)⟩
        · split at h
          · cases h
          · split at h
            · rename_i hs; cases h; obtain ⟨rfl, hs⟩ := hs
              exact ⟨c1 + 1, .mk _ _ _ _ hw (.colonSafe _ ' ' _ _ _ hs)⟩
            · cases h

lemma ends_sound {k : YamlContext} : ∀ (n : Nat) (cs m : List Char), m ∈ ends k n cs → ∀ col,
    ∃ col', GStar (SNbNsPlainInLineEntry k) ⟨cs, col⟩ ⟨m, col'⟩ := by
  intro n
  induction n with
  | zero => intro cs m h col; simp only [ends, List.mem_singleton] at h; subst h; exact ⟨col, .nil _⟩
  | succ n ih =>
    intro cs m h col
    simp only [ends, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨col, .nil _⟩
    · cases he : entry k cs with
      | none => simp [he] at h
      | some t =>
        simp only [he, Option.map_some, Option.getD_some] at h
        obtain ⟨c1, h1⟩ := entry_sound he col
        obtain ⟨c2, h2⟩ := ih t m h c1
        exact ⟨c2, .cons _ _ _ h1 h2⟩

lemma first_sound {k : YamlContext} {cs t : List Char} (h : first k cs = some t) (col : Nat) :
    SNsPlainFirst k ⟨cs, col⟩ ⟨t, col + 1⟩ := by
  unfold first at h
  split at h
  · cases h
  · split at h
    · rename_i hs; cases h; exact .nonIndicator _ _ _ _ hs.1 hs.2
    · split at h
      · cases h
      · split at h
        · rename_i hs; cases h
          obtain ⟨hd | hd | hd, hs⟩ := hs <;> subst hd
          · exact .dashSafe _ _ _ _ hs
          · exact .colonSafe _ _ _ _ hs
          · exact .questionSafe _ _ _ _ hs
        · cases h

/-- **Every key the reader builds is a one-line plain key of the grammar**, blanks allowed in front of its `:`. -/
lemma key_sound {k : YamlContext} {cs r : List Char} (h : r ∈ keyRests k cs) (col : Nat) :
    ∃ m col', SNsPlainOneLine k ⟨cs, col⟩ m ∧ GOpt SSeparateInLine m ⟨':' :: r, col'⟩ := by
  simp only [keyRests, List.mem_filterMap] at h
  obtain ⟨m, hm, hr⟩ := h
  cases hf : first k cs with
  | none => simp [hf] at hm
  | some t =>
    simp only [hf, Option.map_some, Option.getD_some] at hm
    obtain ⟨c1, h1⟩ := ends_sound _ _ _ hm (col + 1)
    obtain ⟨c2, h2⟩ := whites m c1
    split at hr
    · rename_i x r' hd
      split at hr
      · rename_i hx; subst hx; cases hr
        rw [hd] at h2
        refine ⟨⟨m, c1⟩, c2, .mk _ _ _ _ (first_sound hf col) h1, ?_⟩
        cases h2 with
        | nil => exact .none _
        | cons _ _ _ a b => exact .some _ _ (.whites _ _ (.mk _ _ _ a b))
      · cases hr
    · cases hr

/-- a key the reader builds in `blockKey` is an implicit key at the content character -/
lemma implicitKey_of_mem {r : List Char} (h : r ∈ keyRests .blockKey (at_ i s).chars) :
    ∃ col, TImplicitKey (skipSep (surf i s)) ⟨':' :: r, col⟩ [] := by
  obtain ⟨m, col', h1, h2⟩ := key_sound h (skipSep (surf i s)).col
  exact ⟨col', .yamlKey _ _ _ h1 h2⟩

/-! ## What a built key refutes -/

/-- **THE REFUTER.**  A key built with a blank, a break or the end behind its `:`, and `KeySavedE`'s conclusion false:
the stated constant is false at the step. -/
lemma keySavedE_refuted (hk : keyE (at_ i s).chars = true) (hc : conclB i s s' = false) : ¬ KeySavedE i s s' := fun h => by
  simp only [keyE, List.any_eq_true] at hk
  obtain ⟨r, hr, hce⟩ := hk
  obtain ⟨col, hkey⟩ := implicitKey_of_mem hr
  have := concl_iff.2 (h _ _ r col hkey rfl hce)
  simp [hc] at this
/-- the control: `KeySaved` as item 1009 stated it, at a key built to any `:` -/
lemma keySaved_refuted (hk : keyAny (at_ i s).chars = true) (hc : conclB i s s' = false) : ¬ KeySaved i s s' := fun h => by
  simp only [keyAny, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hk
  obtain ⟨r, hr⟩ := hk
  obtain ⟨col, hkey⟩ := implicitKey_of_mem hr
  have := concl_iff.2 (h _ _ r col hkey rfl)
  simp [hc] at this
/-- behind a property: `QuotedPropPrice.KeySaved` at a key built to any `:` -/
lemma propKey_refuted (hk : keyAny (at_ i s).chars = true) (hc : qSavedB i s s' = false) :
    ¬ L4YAML.Tests.Guards.QuotedPropPrice.KeySaved i s s' := fun h => by
  simp only [keyAny, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hk
  obtain ⟨r, hr⟩ := hk
  obtain ⟨col, hkey⟩ := implicitKey_of_mem hr
  have := h _ _ r col hkey rfl
  simp [qSavedB, L4YAML.Tests.Guards.QuotedPropPrice.KeyCol, at_] at hc this
  exact absurd this.2 (hc this.1)
/-- behind a property, corrected: a key built with a blank, a break or the end behind its `:` -/
lemma propKeyE_refuted (hk : keyE (at_ i s).chars = true) (hc : qSavedB i s s' = false) : ¬ PropKeySavedE i s s' := fun h => by
  simp only [keyE, List.any_eq_true] at hk
  obtain ⟨r, hr, hce⟩ := hk
  obtain ⟨col, hkey⟩ := implicitKey_of_mem hr
  have := h _ _ r col hkey rfl hce
  simp [qSavedB, L4YAML.Tests.Guards.QuotedPropPrice.KeyCol, at_] at hc this
  exact absurd this.2 (hc this.1)
/-- inside flow: a key built and the line moved refutes `FlowStaysOnLine` at the step -/
lemma flowStays_refuted (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hk : keyF (at_ i s).chars = true)
    (hl : lineB p s' = false) : ¬ FlowStaysOnLine i s s' := fun h => by
  simp only [keyF, List.any_eq_true] at hk
  obtain ⟨r, hr, hce⟩ := hk
  obtain ⟨m, col, h1, h2⟩ := key_sound hr (skipSep (surf i s)).col
  have := h p c m _ r col hp h1 h2 rfl hce
  simp [lineB, this] at hl
/-- inside flow: a key built and no key possible on the line refutes `FlowKeySaved` at the step -/
lemma flowKey_refuted (hk : keyF (at_ i s).chars = true) (hc : keyOk s' = false) : ¬ FlowKeySaved i s s' := fun h => by
  simp only [keyF, List.any_eq_true] at hk
  obtain ⟨r, hr, hce⟩ := hk
  obtain ⟨m, col, h1, h2⟩ := key_sound hr (skipSep (surf i s)).col
  simp [h m _ r col h1 h2 rfl hce] at hc
/-- `FlowEndNoEntry` gives the column `endB` where its two hypotheses are read true -/
lemma flowEnd_row (h : FlowEndNoEntry i s s') (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hs : structB p c = true) (hl : lineB p s' = true) : endB i s s' = true := by
  obtain ⟨g, h1, h2, -⟩ := h p c hp (by unfold structB at hs; split at hs <;> simp_all) (by simpa [lineB] using hl)
  obtain ⟨ch, m, h3, h4⟩ := oneLine_mid h1
  obtain ⟨w, h5, h6⟩ := whites_mid h2
  have ha : (at_ i s).chars = (ch :: m ++ w) ++ (surf i s').chars := by
    show (skipSep (surf i s)).chars = _; rw [h3, h5]; simp
  have hpos : 0 < (ch :: m ++ w).length := by simp
  have hn : NoBreak (ch :: m ++ w) := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h4 x hx
    · exact h6 x hx
  unfold endB; rw [ha]
  generalize ch :: m ++ w = l at hn hpos ⊢
  dsimp only
  have hl : (l ++ (surf i s').chars).length - (surf i s').chars.length = l.length := by simp
  rw [hl, List.drop_left, List.take_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, List.length_append, beq_self_eq_true,
    and_true]
  exact ⟨by omega, fun x hx => by simpa using hn x hx⟩

/-! ## `Hd CP` and `PlainP` -/

open Tests.AdversarialInstantiation.P1023H in
/-- the row twin of `Hd PlainP`, both ways -/
lemma hd_iff {q : SurfPos} : P1023H.hdB q = true ↔ Hd P1023H.PlainP q := by
  obtain ⟨cs, col⟩ := q
  cases cs with
  | nil => exact ⟨fun h => by simp [P1023H.hdB] at h, fun ⟨_, _, _, h, _⟩ => by cases h⟩
  | cons a r =>
    exact ⟨fun h => ⟨a, r, col, rfl, of_decide_eq_true h⟩, fun ⟨_, _, _, h, hp⟩ => by cases h; exact decide_eq_true hp⟩

/-- `CP` is `PlainP` and its four exclusions: what `Hd CP` asks beyond the replacement -/
lemma cp_iff {ch : Char} {r : List Char} :
    CP ch r ↔ P1023H.PlainP ch r ∧ ch ≠ '-' ∧ ch ≠ '.' ∧ ch ≠ '?' ∧ ch ≠ ':' := by
  unfold CP P1023H.PlainP
  exact ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨a, b, c, f⟩, d, e, g, h⟩, fun ⟨⟨a, b, c, f⟩, d, e, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- the replacement is the weaker statement -/
lemma plainHead_of_cp {q : SurfPos} (h : Hd CP q) : Hd P1023H.PlainP q := by
  obtain ⟨ch, r, col, he, hc⟩ := h
  exact ⟨ch, r, col, he, (cp_iff.1 hc).1⟩

/-! ## The plain arm and the document marker -/

/-- the row twin of "the plain arm takes `p` at `c` somewhere", both ways -/
lemma arm_iff : P1023H.armB p c = true ↔ ∃ s', Arm.plain.At p c s' := by
  unfold P1023H.armB
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h7⟩, h⟩ := h
    have h0' : scanNextToken_dispatchStructural p c = .ok none := by split at h0 <;> simp_all
    cases hd : scanNextToken_dispatchContent (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf p) c with
    | ok x => exact ⟨x, h0', h7, hd⟩
    | error e => rw [hd] at h; simp at h
  · rintro ⟨s', h0, h7, hd⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by rw [h0], h7⟩, by rw [hd]⟩

lemma follow_iff {r : List Char} : P1023H.followB r = true ↔ isMarkerFollower r := by
  cases r with
  | nil => simp [P1023H.followB, isMarkerFollower]
  | cons a _ =>
    simp [P1023H.followB, isMarkerFollower, isWhiteSpaceProp, isLineBreakProp, isSpaceProp, isTabProp, isLineFeedProp,
      isCarriageReturnProp, or_assoc]

/-- the row twin of the library's `SCForbidden`, both ways -/
lemma mark_iff {q : SurfPos} : P1023H.markB q = true ↔ SCForbidden q := by
  constructor
  · intro h
    unfold P1023H.markB at h
    split at h
    · exact .directivesEnd _ (follow_iff.1 h)
    · exact .documentEnd _ (follow_iff.1 h)
    · simp at h
  · rintro (⟨r, h⟩ | ⟨r, h⟩) <;> simp [P1023H.markB, follow_iff.2 h]

/-- `MarkerFree` is the column, both ways -/
lemma markerFree_iff : P1023H.markB (skipSep (surf i s)) = false ↔ P1023H.MarkerFree i s := by
  unfold P1023H.MarkerFree
  rw [← mark_iff]; simp

end Tests.AdversarialInstantiation.P1023T
