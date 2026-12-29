module

public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML

/-!
# Item 961: `SideAheadRest` at two accepted inputs, at `Prop` level

No mirror of item 957 is used: every fact is the library's own definition, read at
the scan's own states (`stateAt`), a decidable fact by `native_decide`, the rest by proof.
-/

namespace Tests.AdversarialInstantiation.P961
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover

def in1 : String := "a: &x\n  !t\n&y !u b: c"
def in2 : String := "a: &x !t\n!u &y b: c"

/-- The state behind `n` steps of the scan. -/
def stateAt (input : String) : Nat → ScannerState
  | 0 => scanSeed input
  | n + 1 => match scanNextToken (stateAt input n) with
    | .ok (some s) => s
    | _ => stateAt input n

/-- The preprocessed state and character of step `n`. -/
def pre (input : String) (n : Nat) : ScannerState × Char :=
  match scanNextToken_preprocess (stateAt input n) with
  | .ok (some pc) => pc
  | _ => (stateAt input n, ' ')

def stepOk (i : String) (n : Nat) : Bool :=
  match scanNextToken (stateAt i n) with | .ok (some _) => true | _ => false
def preOk (i : String) (n : Nat) : Bool :=
  match scanNextToken_preprocess (stateAt i n) with | .ok (some _) => true | _ => false
def flowNo (i : String) (n : Nat) : Bool :=
  match scanNextToken_dispatchFlowIndicators (adOf (pre i n).1) (pre i n).2 with
  | .ok (some _) => false | _ => true
def blockNone (i : String) (n : Nat) : Bool :=
  match scanNextToken_dispatchBlockIndicators (adOf (pre i n).1) (pre i n).2 with
  | .ok none => true | _ => false
def noMarker (i : String) (n : Nat) : Bool :=
  !atDocumentStart (pre i n).1 && !atDocumentEnd (pre i n).1

lemma step_eq (i : String) (n : Nat) (h : stepOk i n = true) :
    scanNextToken (stateAt i n) = .ok (some (stateAt i (n + 1))) := by
  unfold stepOk at h
  cases hs : scanNextToken (stateAt i n) with
  | error e => simp [hs] at h
  | ok o => cases o with
    | none => simp [hs] at h
    | some s => simp [stateAt, hs]

lemma pre_eq (i : String) (n : Nat) (h : preOk i n = true) :
    scanNextToken_preprocess (stateAt i n) = .ok (some (pre i n)) := by
  unfold preOk at h
  cases hs : scanNextToken_preprocess (stateAt i n) with
  | error e => simp [hs] at h
  | ok o => cases o with
    | none => simp [hs] at h
    | some s => simp [pre, hs]

lemma pre_inj {i : String} {n : Nat} (h : preOk i n = true) {p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess (stateAt i n) = .ok (some (p, c))) :
    p = (pre i n).1 ∧ c = (pre i n).2 := by
  rw [pre_eq i n h] at hp
  have e : pre i n = (p, c) := by simpa using hp
  rw [e]; exact ⟨rfl, rfl⟩

lemma step_inj {i : String} {n : Nat} (h : stepOk i n = true) {s : ScannerState}
    (hs : scanNextToken (stateAt i n) = .ok (some s)) : s = stateAt i (n + 1) := by
  rw [step_eq i n h] at hs
  simpa using hs.symm

lemma prefix_of (i : String) : ∀ n, (∀ k, k < n → stepOk i k = true) → ScanPrefix i (stateAt i n)
  | 0, _ => .seed
  | n + 1, h => .step (prefix_of i n fun k hk => h k (by omega)) (step_eq i n (h n (by omega)))

/-- The step is the content dispatch's, off `step_kind`. -/
lemma content_step (i : String) (n : Nat) (hs : stepOk i n = true) (hp : preOk i n = true)
    (h1 : flowNo i n = true) (h2 : blockNone i n = true) (h3 : noMarker i n = true)
    (h4 : (pre i n).2 ≠ '%') : ContentStep (pre i n).1 (stateAt i (n + 1)) (pre i n).2 := by
  obtain ⟨p, c, hp', h⟩ := step_kind (step_eq i n hs)
  obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
  rcases h with ⟨hc, -⟩ | hm | ⟨-, hf⟩ | ⟨-, -, hi⟩ | ⟨-, -, hcs⟩
  · exact absurd hc h4
  · unfold noMarker at h3
    rcases hm with ⟨hm, -⟩ | ⟨hm, -⟩ <;> simp [hm] at h3
  · unfold flowNo at h1; rw [hf] at h1; cases h1
  · unfold blockNone at h2; rw [hi] at h2; cases h2
  · exact hcs

/-- The step is the block indicators', off `step_kind`. -/
lemma indicator_step (i : String) (n : Nat) (hs : stepOk i n = true) (hp : preOk i n = true)
    (h1 : flowNo i n = true) (h2 : blockNone i n = false) (h3 : noMarker i n = true)
    (h4 : (pre i n).2 ≠ '%') : IndicatorStep (pre i n).1 (stateAt i (n + 1)) (pre i n).2 := by
  obtain ⟨p, c, hp', h⟩ := step_kind (step_eq i n hs)
  obtain ⟨rfl, rfl⟩ := pre_inj hp hp'
  rcases h with ⟨hc, -⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, hb, -⟩
  · exact absurd hc h4
  · unfold noMarker at h3
    rcases hm with ⟨hm, -⟩ | ⟨hm, -⟩ <;> simp [hm] at h3
  · unfold flowNo at h1; rw [hf] at h1; cases h1
  · exact hi
  · unfold blockNone at h2; rw [hb] at h2; cases h2


/-! ## Decidable facts of the three steps `s5 → s6 → s7 → s8` -/

def lastProp (s : ScannerState) : Option Bool := s.tokens.back?.map fun t => t.val.isNodeProperty

def isPh : YamlToken → Bool
  | .placeholder => true
  | _ => false

/-- `PropFull`, decided on the token list. -/
def fullB (l : List (Positioned YamlToken)) : Bool :=
  match l.reverse with
  | t₂ :: r => t₂.val.isNodeProperty &&
      (match r.dropWhile (fun t => isPh t.val) with
        | t₁ :: _ => t₁.val.isNodeProperty
        | [] => false)
  | [] => false

lemma propFull_of_fullB {s : ScannerState} (h : fullB s.tokens.toList = true) : PropFull s := by
  unfold fullB at h
  cases hr : s.tokens.toList.reverse with
  | nil => simp [hr] at h
  | cons t₂ r =>
    rw [hr] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h2, h⟩ := h
    cases hd : r.dropWhile (fun t => isPh t.val) with
    | nil => simp [hd] at h
    | cons t₁ rest =>
      rw [hd] at h
      refine ⟨rest.reverse, t₁, (r.takeWhile (fun t => isPh t.val)).reverse, t₂, ?_, h, h2, ?_⟩
      · have e : s.tokens.toList = (t₂ :: r).reverse := by rw [← hr, List.reverse_reverse]
        have er : r = r.takeWhile (fun t => isPh t.val) ++ t₁ :: rest := by
          rw [← hd, List.takeWhile_append_dropWhile]
        rw [e, List.reverse_cons]
        have e2 : r.reverse = rest.reverse ++ t₁ :: (r.takeWhile (fun t => isPh t.val)).reverse := by
          conv => lhs; rw [er]
          simp
        rw [e2]; simp
      · intro m hm
        have ha := List.all_takeWhile (p := fun t : Positioned YamlToken => isPh t.val) (l := r)
        have := List.all_eq_true.mp ha m (List.mem_reverse.mp hm)
        revert this
        cases m.val <;> simp [isPh]

/-- `PropRunFull`, decided on the token list (item 1010). -/
def runB (l : List (Positioned YamlToken)) : Bool :=
  match l.reverse with
  | t₂ :: t₁ :: _ => t₂.val.isNodeProperty && t₁.val.isNodeProperty
  | _ => false

lemma runB_of_full {s : ScannerState} (h : PropRunFull s) : runB s.tokens.toList = true := by
  obtain ⟨ts, t₁, t₂, h, h1, h2⟩ := h
  simp [runB, h, h1, h2]

/-- The step's property repeats the kind of the last token (item 1010). -/
def sameB (s : ScannerState) (c : Char) : Bool :=
  match s.tokens.back? with
  | some t => (c == '&' && t.val.isAnchorProperty) || (c == '!' && t.val.isTagProperty)
  | none => false

structure Facts (i : String) : Prop where
  ok : ∀ k, k < 8 → stepOk i k = true
  pk : ∀ k, k < 8 → preOk i k = true
  fl : ∀ k, k < 8 → flowNo i k = true
  nm : ∀ k, k < 8 → noMarker i k = true
  b5 : blockNone i 5 = true
  b6 : blockNone i 6 = true
  b7 : blockNone i 7 = false
  c5 : (pre i 5).2 = '&' ∨ (pre i 5).2 = '!'
  c6 : (pre i 6).2 = 'b'
  c7 : (pre i 7).2 = ':'
  f5 : (stateAt i 5).flowLevel = 0
  f6 : (stateAt i 6).flowLevel = 0
  ivl5 : (pre i 5).1.implicitValueLine ≠ some (pre i 5).1.line
  ska5 : (pre i 5).1.simpleKeyAllowed = false
  line6 : (stateAt i 6).line = (pre i 5).1.line
  lv5 : levelsOf (pre i 5).1 = [FrameLevel.map 0]
  col5 : (pre i 5).1.col = (stateAt i 5).col + 1
  col5' : (stateAt i 5).col ≠ 0
  last5 : lastProp (stateAt i 5) = some true
  full5 : fullB (stateAt i 5).tokens.toList = true
  line5' : ¬ (stateAt i 5).line < (pre i 5).1.line
  off5 : (pre i 5).1.offset ≠ (stateAt i 5).offset
  run5 : runB (stateAt i 5).tokens.toList = false
  same5 : sameB (stateAt i 5) (pre i 5).2 = false
  in5 : (stateAt i 5).input = i
  inp5 : (pre i 5).1.input = i
  ascii : i.toList.all (fun c => c.utf8Size == 1) = true
  drop5 : i.toList.drop (stateAt i 5).offset = ' ' :: i.toList.drop (pre i 5).1.offset
  -- the scalar's step
  ska7 : (stateAt i 7).simpleKeyAllowed = false
  last6 : lastProp (stateAt i 6) = some true
  line7 : (stateAt i 7).line = (pre i 6).1.line
  line6' : ¬ (stateAt i 6).line < (pre i 6).1.line
  col6 : (stateAt i 6).col ≠ 0
  off6 : (pre i 6).1.offset ≠ (stateAt i 6).offset
  -- the `:`'s step
  lv7 : levelsOf (stateAt i 7) = [FrameLevel.map 0]
  kcol7 : (stateAt i 7).simpleKey.pos.col = 0
  last7 : lastProp (stateAt i 7) = some false
  koff7 : (pre i 7).1.simpleKey.pos.offset ≠ (pre i 7).1.offset
  kposs7 : (pre i 7).1.simpleKey.possible = true
  ekl7 : (pre i 7).1.explicitKeyLine = none

lemma facts1 : Facts in1 := by
  constructor <;> native_decide

lemma facts2 : Facts in2 := by
  constructor <;> native_decide

lemma parses1 : ∃ docs, parseYaml in1 = .ok docs := by
  cases h : parseYaml in1 with
  | ok d => exact ⟨d, rfl⟩
  | error e =>
    have : (match parseYaml in1 with | .ok _ => true | .error _ => false) = true := by native_decide
    rw [h] at this; cases this

lemma parses2 : ∃ docs, parseYaml in2 = .ok docs := by
  cases h : parseYaml in2 with
  | ok d => exact ⟨d, rfl⟩
  | error e =>
    have : (match parseYaml in2 with | .ok _ => true | .error _ => false) = true := by native_decide
    rw [h] at this; cases this


/-! ## The side at `(s5, s6)` -/

lemma lbs_len : ∀ l : List Char, l.all (fun c => c.utf8Size == 1) = true → listByteSize l = l.length
  | [], _ => rfl
  | c :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [listByteSize, List.length_cons, h.1, lbs_len l h.2]; omega

lemma drop_of_prefix {l pr r : List Char} {n : Nat} (ha : l.all (fun c => c.utf8Size == 1) = true)
    (h : l = pr ++ r) (hn : listByteSize pr = n) : r = l.drop n := by
  have hp : pr.all (fun c => c.utf8Size == 1) = true := by
    rw [h, List.all_append, Bool.and_eq_true] at ha; exact ha.1
  rw [lbs_len pr hp] at hn
  rw [h, ← hn, List.drop_left]

section
variable {i : String} (F : Facts i)
include F

lemma pfx5 : ScanPrefix i (stateAt i 5) := prefix_of i 5 fun k hk => F.ok k (by omega)

lemma notValue : ¬ PropValueStep (stateAt i 5) (stateAt i 6) := by
  rintro ⟨p, c, hp, -, -, hv, -⟩
  obtain ⟨rfl, rfl⟩ := pre_inj (F.pk 5 (by omega)) hp
  exact F.ivl5 hv

lemma notSeq : ¬ PropSeqStep (stateAt i 5) (stateAt i 6) := by
  rintro ⟨p, c, hp, -, -, hs, -⟩
  obtain ⟨rfl, rfl⟩ := pre_inj (F.pk 5 (by omega)) hp
  rw [F.ska5] at hs; cases hs

lemma whiteRun5 : KeyWhiteRun (stateAt i 5) (pre i 5).1 := by
  obtain ⟨sp, hc⟩ := corr_of_prefix (pfx5 F)
  have hx : ∃ sp', ScannerSurfCorr (pre i 5).1 sp' :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hc (pre i 5).1 (pre i 5).2
      (pre_eq i 5 (F.pk 5 (by omega)))
  obtain ⟨sp', hc'⟩ := hx
  obtain ⟨pr, he, hb⟩ := hc.input_prefix
  obtain ⟨pr', he', hb'⟩ := hc'.input_prefix
  rw [F.in5] at he
  rw [F.inp5] at he'
  have h1 := drop_of_prefix F.ascii he hb
  have h2 := drop_of_prefix F.ascii he' hb'
  have e1 : sp = ⟨' ' :: sp'.chars, sp.col⟩ := by
    cases sp; simp only [SurfPos.mk.injEq, and_true]; rw [h2, ← F.drop5]; exact h1
  have e2 : sp' = ⟨sp'.chars, sp.col + 1⟩ := by
    cases sp'; simp only [SurfPos.mk.injEq, true_and]; rw [hc.col_eq]; rw [← F.col5]; exact hc'.col_eq
  refine ⟨sp, sp', sp, hc, hc', ?_, .inl ⟨rfl, by rw [hc.col_eq]; exact F.col5'⟩⟩
  rw [e1]; conv => rhs; rw [e2]
  exact .cons _ _ _ (.space _ _) (.nil _)

lemma notEntry5 : ¬ EntryLast (stateAt i 5) := by
  rintro ⟨t, ht, h⟩
  have := F.last5
  unfold lastProp at this
  rw [ht] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rcases h with h | h | ⟨h, -⟩ <;> rw [h] at this <;> cases this

lemma content5 : ContentStep (pre i 5).1 (stateAt i 6) (pre i 5).2 :=
  content_step i 5 (F.ok 5 (by omega)) (F.pk 5 (by omega)) (F.fl 5 (by omega)) F.b5 (F.nm 5 (by omega))
    (by rcases F.c5 with h | h <;> rw [h] <;> decide)

/-- `PropRunOwed` is refuted at `s5` (item 1010): the landing is across a white on the run's line, the last
two tokens are not both properties, and the last property is of the other kind. -/
lemma notRunOwed5 : ¬ PropRunOwed (stateAt i 5) (pre i 5).1 (pre i 5).2 := by
  rintro (h | h | h | h | ⟨hc, t, ht, ha⟩ | ⟨hc, t, ht, ha⟩)
  · exact F.line5' h
  · exact F.col5' h
  · exact F.off5 h
  · have := F.run5; rw [runB_of_full h] at this; cases this
  · have := F.same5; simp [sameB, ht, hc, ha] at this
  · have := F.same5; simp [sameB, ht, hc, ha] at this

/-- Premise 5 of the side, restated (item 1010): `KeyOwed` holds and `PropRunOwed` is REFUTED.  Before the
flip the second conjunct read `PropStepClear → PropRunOwed` and held by `PropFull`. -/
lemma premise5 : ∀ s_prep c, scanNextToken_preprocess (stateAt i 5) = .ok (some (s_prep, c)) →
    ContentStep s_prep (stateAt i 6) c → c = '&' ∨ c = '!' →
    KeyOwed ⟨i.toList, 0⟩ (stateAt i 5) s_prep (stateAt i 6) c ∧ ¬ PropRunOwed (stateAt i 5) s_prep c := by
  intro p c hp _ hc
  obtain ⟨rfl, rfl⟩ := pre_inj (F.pk 5 (by omega)) hp
  have hcol : (pre i 5).1.col ≠ 0 := by rw [F.col5]; omega
  refine ⟨.inr (.inr ⟨fun hs => ?_, .inr ⟨F.line6, .inr (.inl ⟨?_, ?_, .inl (.inr (.inr (.inl
    ⟨whiteRun5 F, fun _ he _ => absurd he (notEntry5 F)⟩)))⟩)⟩⟩),
    notRunOwed5 F⟩
  · rcases hc with h | h
    · exact hs.1 h
    · exact hs.2.2.1 h
  · rintro ⟨ks, h⟩
    rw [F.lv5] at h
    injection h with h _
    exact hcol (by injection h with h _; exact h.symm)
  · rintro ⟨ks, h⟩
    rw [F.lv5] at h
    injection h with h _
    injection h with _ h; cases h

lemma content6 : ContentStep (pre i 6).1 (stateAt i 7) (pre i 6).2 :=
  content_step i 6 (F.ok 6 (by omega)) (F.pk 6 (by omega)) (F.fl 6 (by omega)) F.b6 (F.nm 6 (by omega))
    (by rw [F.c6]; decide)

lemma propLast6 : PropLast (stateAt i 6) := by
  have := F.last6
  unfold lastProp at this
  cases h : (stateAt i 6).tokens.back? with
  | none => rw [h] at this; cases this
  | some t => rw [h] at this; exact ⟨t, h, by simpa using this⟩

lemma notOwed6 : ¬ PropOwed (stateAt i 6) (pre i 6).1 (stateAt i 7) (pre i 6).2 := by
  unfold PropOwed
  rw [F.c6]
  rintro (h | h | h | h | h | h | h | h | h)
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · exact h F.line7
  · exact F.line6' h
  · exact F.col6 h
  · exact F.off6 h

lemma indicator7 : IndicatorStep (pre i 7).1 (stateAt i 8) ':' := by
  have := indicator_step i 7 (F.ok 7 (by omega)) (F.pk 7 (by omega)) (F.fl 7 (by omega)) F.b7
    (F.nm 7 (by omega)) (by rw [F.c7]; decide)
  rwa [F.c7] at this

lemma notKeyFrames7 (pr : Bool) : ¬ TKeyFrames0 pr ⟨i.toList, 0⟩ (stateAt i 7) := by
  rintro ⟨-, h⟩
  have := h _ _ F.lv7
  rw [F.kcol7] at this
  exact Nat.lt_irrefl _ this

lemma notStayTrue7 : ¬ TKeyStay0 true ⟨i.toList, 0⟩ (stateAt i 7) := by
  rintro ⟨ks, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpr⟩, -⟩
  obtain ⟨-, -, -, -, -, -, ⟨t, ht, hv⟩, -⟩ := hpr rfl
  have := F.last7
  unfold lastProp at this
  rw [ht] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this] at hv; cases hv

/-- **The conclusion at `s6` is the key's state at `s7`**: `PropAheadFree` there holds iff
`TKeyStay0 false` holds behind the scalar. -/
lemma ahead_iff : PropAheadFree ⟨i.toList, 0⟩ (stateAt i 6) ↔ TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7) := by
  constructor
  · intro h
    have hck := h _ _ _ (pre_eq i 6 (F.pk 6 (by omega))) (content6 F) (step_eq i 6 (F.ok 6 (by omega)))
      F.ska7 (propLast6 F) (notOwed6 F)
    have hp7 : scanNextToken_preprocess (stateAt i 7) = .ok (some ((pre i 7).1, ':')) := by
      rw [← F.c7]; exact pre_eq i 7 (F.pk 7 (by omega))
    rcases hck _ _ hp7 (indicator7 F) with ⟨pr, h⟩ | ⟨pr, h⟩ | h | h | ⟨l, h, -⟩
    · exact absurd h (notKeyFrames7 F pr)
    · cases pr
      · exact h
      · exact absurd h (notStayTrue7 F)
    · exact absurd h F.koff7
    · rw [F.kposs7] at h; cases h
    · rw [F.ekl7] at h; cases h
  · intro h p c s' _ _ hok _ _ _ _ _ _ _
    obtain rfl := step_inj (F.ok 6 (by omega)) hok
    exact .inr (.inl ⟨false, h⟩)

/-- The side's fifth premise at this step, as `SideAheadRest` states it. -/
def SidePremise (i : String) : Prop :=
  ∀ s_prep c, scanNextToken_preprocess (stateAt i 5) = .ok (some (s_prep, c)) →
    ContentStep s_prep (stateAt i 6) c → c = '&' ∨ c = '!' →
    KeyOwed ⟨i.toList, 0⟩ (stateAt i 5) s_prep (stateAt i 6) c ∧
      (PropStepClear i (stateAt i 5) → PropRunOwed (stateAt i 5) s_prep c)

/-- **The side at this step**, restated (item 1010): with the fold's three invariants at `s5` and the side's
fifth premise, the side gives the key's state at `s7`.  Before the flip the premise was proved here
(`premise5`, by `PropFull`); now it is refuted where the run is clear (`side_not_asked`). -/
lemma side_gives (S : SideAheadRest i) (hD : Depth0 ⟨i.toList, 0⟩ (stateAt i 5))
    (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 5)) (hK : PropColonKey ⟨i.toList, 0⟩ (stateAt i 5))
    (hP : SidePremise i) : TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7) :=
  (ahead_iff F).mp (S _ _ ⟨step_eq i 5 (F.ok 5 (by omega)), F.f5, pfx5 F, hD, hT, hK⟩ F.f6 (notValue F)
    (notSeq F) hP)

/-- The side's statement fails at the input iff, at this step, the invariants and the premise hold and the
key's state does not (item 1010: the premise is now a hypothesis). -/
lemma side_fails_of (hD : Depth0 ⟨i.toList, 0⟩ (stateAt i 5)) (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 5))
    (hK : PropColonKey ⟨i.toList, 0⟩ (stateAt i 5)) (hP : SidePremise i)
    (hn : ¬ TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7)) : ¬ SideAheadRest i :=
  fun S => hn (side_gives F S hD hT hK hP)

end

/-! ## The run is clear at `s5`: the first property's step (`s4 → s5`) is not `KeyOwed` -/

structure Facts4 (i : String) : Prop where
  b4 : blockNone i 4 = true
  c4 : (pre i 4).2 = '&' ∨ (pre i 4).2 = '!'
  f4 : (stateAt i 4).flowLevel = 0
  line5 : (stateAt i 5).line = (pre i 4).1.line
  lv4 : levelsOf (pre i 4).1 = [FrameLevel.map 0]
  col4 : (pre i 4).1.col = 0
  in4 : (stateAt i 4).input = i
  inp4 : (pre i 4).1.input = i
  notab : i.toList.contains '\t' = false
  head4 : (i.toList.drop (stateAt i 4).offset).head? = some '\n'
  ne4 : i.toList.drop (stateAt i 4).offset ≠ i.toList.drop (pre i 4).1.offset

lemma facts4_1 : Facts4 in1 := by constructor <;> native_decide
lemma facts4_2 : Facts4 in2 := by constructor <;> native_decide

lemma gstar_suffix {a b : SurfPos} (h : GStar SSWhite a b) : b.chars <:+ a.chars := by
  induction h with
  | nil s => exact List.suffix_refl _
  | cons s₁ s₂ s₃ hw _ ih =>
    cases hw <;> exact ih.trans (List.suffix_cons _ _)

section
variable {i : String} (F : Facts i) (G : Facts4 i)
include F G

lemma notWhiteRun4 : ¬ KeyWhiteRun (stateAt i 4) (pre i 4).1 := by
  rintro ⟨sa, sb, sl, hc, hc', hg, h⟩
  obtain ⟨pr, he, hb⟩ := hc.input_prefix
  obtain ⟨pr', he', hb'⟩ := hc'.input_prefix
  rw [G.in4] at he
  rw [G.inp4] at he'
  have h1 := drop_of_prefix F.ascii he hb
  have h2 := drop_of_prefix F.ascii he' hb'
  rcases h with ⟨rfl, -⟩ | ⟨-, hsuf, sa', sb', hg1, hw, hhead, -⟩
  · cases hg with
    | nil => exact G.ne4 (by rw [← h1, ← h2])
    | cons _ m _ hw _ =>
      have := G.head4
      rw [← h1] at this
      cases hw <;> simp at this
  · have hm : '\t' ∈ sa'.chars := by
      cases hx : sa'.chars with
      | nil => rw [hx] at hhead; cases hhead
      | cons x xs => rw [hx] at hhead; simp at hhead; simp [hhead]
    have h3 : '\t' ∈ i.toList := by
      have := ((gstar_suffix hg1).trans hsuf).subset hm
      rw [he]; exact List.mem_append_right _ this
    have := G.notab
    simp at this
    exact this h3

lemma notKeyOwed4 : ¬ KeyOwed ⟨i.toList, 0⟩ (stateAt i 4) (pre i 4).1 (stateAt i 5) (pre i 4).2 := by
  have hc : (pre i 4).2 ≠ '|' ∧ (pre i 4).2 ≠ '>' := by
    rcases G.c4 with h | h <;> rw [h] <;> decide
  rintro (h | h | ⟨-, h | ⟨-, (⟨-, h⟩ | ⟨h, -⟩ | ⟨⟨ks, h⟩, -⟩)⟩⟩)
  · exact hc.1 h
  · exact hc.2 h
  · exact h G.line5
  · exact notWhiteRun4 F G h
  · exact h ⟨[], by rw [G.lv4, G.col4]⟩
  · rw [G.lv4] at h
    injection h with h _
    injection h with _ h; cases h

/-- The run behind the first property of the key is clear: `PropStepClear` at `s5`. -/
lemma clear5 : PropStepClear i (stateAt i 5) :=
  .first (prefix_of i 4 fun k hk => F.ok k (by omega)) (step_eq i 4 (F.ok 4 (by omega))) G.f4
    (pre_eq i 4 (F.pk 4 (by omega)))
    (content_step i 4 (F.ok 4 (by omega)) (F.pk 4 (by omega)) (F.fl 4 (by omega)) G.b4 (F.nm 4 (by omega))
      (by rcases G.c4 with h | h <;> rw [h] <;> decide)) G.c4 (notKeyOwed4 F G)

/-- **The side is not asked at this step** (item 1010; before the flip its premise held, by `PropFull`):
the run is clear and `PropRunOwed` is refuted. -/
lemma side_not_asked : ¬ SidePremise i :=
  fun h => notRunOwed5 F ((h _ _ (pre_eq i 5 (F.pk 5 (by omega))) (content5 F) F.c5).2 (clear5 F G))

end

/-! ## Item 961, part 1: what the fold's producers give at these steps

`TKeyStay0 false` at `s7` is neither proved nor refuted.  What falls out: `PropColonKey` at `s5`
(its `ColonKey` side is vacuous: no `:` is next), `PropKey` at `s5` off the frames at `s4`
(`propAhead_of_prop`), and `TKeyStay0 false` at `s7` off `PropKey` at `s6` (`colonKey_of_propKey`).
The step between, `PropKey s5 → PropKey s6`, has `propKey_of_propKey` as its one producer, and that
lemma's other disjunct, `PropRunOwed`, held here by `PropFull` until item 1010 narrowed it to `PropRunFull`;
now it is refuted (`notRunOwed5`) and the producer speaks (`producer_speaks`, `stay7`). -/

section
variable {i : String} (F : Facts i)
include F

/-- `PropColonKey` at `s5`, decided: its `ColonKey` side asks nothing where no `:` is next. -/
lemma propColonKey5 : PropColonKey ⟨i.toList, 0⟩ (stateAt i 5) := by
  refine .inr fun p s'' hp _ => ?_
  have h := (pre_inj (F.pk 5 (by omega)) hp).2
  rcases F.c5 with h' | h' <;> rw [h'] at h <;> cases h

/-- The key's state at `s5`, off the frames at `s4`. -/
lemma propKey5 (G : Facts4 i) (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 4)) :
    PropKey ⟨i.toList, 0⟩ (stateAt i 5) :=
  (propAhead_of_prop hT G.f4 (pre_eq i 4 (F.pk 4 (by omega)))
    (content_step i 4 (F.ok 4 (by omega)) (F.pk 4 (by omega)) (F.fl 4 (by omega)) G.b4 (F.nm 4 (by omega))
      (by rcases G.c4 with h | h <;> rw [h] <;> decide))
    (step_eq i 4 (F.ok 4 (by omega))) G.c4).resolve_right (notKeyOwed4 F G)

/-- The key's state behind the scalar, off the key's state behind its second property. -/
lemma stay7_of_propKey6 (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 6))
    (hK : PropKey ⟨i.toList, 0⟩ (stateAt i 6)) : TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7) := by
  refine (ahead_iff F).mp fun p c s' hp hcs hok _ _ hno => ?_
  exact (colonKey_of_propKey hT hK F.f6 hp hcs hok).resolve_right hno

/-- **What is missing is one producer**: with the frames at `s4` and `s6`, the key's state behind
the scalar follows from the step `PropKey s5 → PropKey s6`. -/
lemma stay7_of_producer (G : Facts4 i) (hT4 : TFrames0 ⟨i.toList, 0⟩ (stateAt i 4))
    (hT6 : TFrames0 ⟨i.toList, 0⟩ (stateAt i 6))
    (hB : PropKey ⟨i.toList, 0⟩ (stateAt i 5) → PropKey ⟨i.toList, 0⟩ (stateAt i 6)) :
    TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7) :=
  stay7_of_propKey6 F hT6 (hB (propKey5 F G hT4))

/-- The one producer of that step speaks here (item 1010; it was silent by `PropFull` before the flip): its
other disjunct, `PropRunOwed`, is refuted, the run's two properties not being adjacent tokens. -/
lemma producer_speaks (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 5)) (hK : PropKey ⟨i.toList, 0⟩ (stateAt i 5)) :
    PropKey ⟨i.toList, 0⟩ (stateAt i 6) :=
  (propKey_of_propKey hT hK F.f5 (pre_eq i 5 (F.pk 5 (by omega))) (content5 F)
    (step_eq i 5 (F.ok 5 (by omega))) F.c5).resolve_right (notRunOwed5 F)

/-- The key's state behind the scalar, off the frames at `s4`, `s5` and `s6` alone (item 1010). -/
lemma stay7 (G : Facts4 i) (hT4 : TFrames0 ⟨i.toList, 0⟩ (stateAt i 4))
    (hT5 : TFrames0 ⟨i.toList, 0⟩ (stateAt i 5)) (hT6 : TFrames0 ⟨i.toList, 0⟩ (stateAt i 6)) :
    TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7) :=
  stay7_of_producer F G hT4 hT6 (producer_speaks F hT5)

end

/-! ## The two inputs -/

lemma in1_clear : PropStepClear in1 (stateAt in1 5) := clear5 facts1 facts4_1
lemma in2_clear : PropStepClear in2 (stateAt in2 5) := clear5 facts2 facts4_2
lemma in1_propColonKey5 : PropColonKey ⟨in1.toList, 0⟩ (stateAt in1 5) := propColonKey5 facts1
lemma in2_propColonKey5 : PropColonKey ⟨in2.toList, 0⟩ (stateAt in2 5) := propColonKey5 facts2
lemma in1_stay7_of_producer : TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 4) → TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 6) →
    (PropKey ⟨in1.toList, 0⟩ (stateAt in1 5) → PropKey ⟨in1.toList, 0⟩ (stateAt in1 6)) →
    TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 7) := stay7_of_producer facts1 facts4_1
lemma in2_stay7_of_producer : TFrames0 ⟨in2.toList, 0⟩ (stateAt in2 4) → TFrames0 ⟨in2.toList, 0⟩ (stateAt in2 6) →
    (PropKey ⟨in2.toList, 0⟩ (stateAt in2 5) → PropKey ⟨in2.toList, 0⟩ (stateAt in2 6)) →
    TKeyStay0 false ⟨in2.toList, 0⟩ (stateAt in2 7) := stay7_of_producer facts2 facts4_2
lemma in1_producer_speaks : TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 5) → PropKey ⟨in1.toList, 0⟩ (stateAt in1 5) →
    PropKey ⟨in1.toList, 0⟩ (stateAt in1 6) := producer_speaks facts1
lemma in2_producer_speaks : TFrames0 ⟨in2.toList, 0⟩ (stateAt in2 5) → PropKey ⟨in2.toList, 0⟩ (stateAt in2 5) →
    PropKey ⟨in2.toList, 0⟩ (stateAt in2 6) := producer_speaks facts2
lemma in1_stay7 : TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 4) → TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 5) →
    TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 6) → TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 7) :=
  stay7 facts1 facts4_1
lemma in2_stay7 : TFrames0 ⟨in2.toList, 0⟩ (stateAt in2 4) → TFrames0 ⟨in2.toList, 0⟩ (stateAt in2 5) →
    TFrames0 ⟨in2.toList, 0⟩ (stateAt in2 6) → TKeyStay0 false ⟨in2.toList, 0⟩ (stateAt in2 7) :=
  stay7 facts2 facts4_2
lemma in1_ahead_iff : PropAheadFree ⟨in1.toList, 0⟩ (stateAt in1 6) ↔ TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 7) :=
  ahead_iff facts1
lemma in2_ahead_iff : PropAheadFree ⟨in2.toList, 0⟩ (stateAt in2 6) ↔ TKeyStay0 false ⟨in2.toList, 0⟩ (stateAt in2 7) :=
  ahead_iff facts2
lemma in1_side_not_asked : ¬ SidePremise in1 := side_not_asked facts1 facts4_1
lemma in2_side_not_asked : ¬ SidePremise in2 := side_not_asked facts2 facts4_2

#print axioms premise5
#print axioms ahead_iff
#print axioms notRunOwed5
#print axioms side_not_asked
#print axioms side_gives
#print axioms side_fails_of
#print axioms clear5
#print axioms in1_side_not_asked
#print axioms in2_side_not_asked
#print axioms in1_clear
#print axioms in2_clear
#print axioms in1_ahead_iff
#print axioms in2_ahead_iff
#print axioms stay7_of_producer
#print axioms in2_propColonKey5
#print axioms in1_propColonKey5
#print axioms in1_stay7_of_producer
#print axioms in2_stay7_of_producer
#print axioms in1_producer_speaks
#print axioms in2_producer_speaks
#print axioms in1_stay7
#print axioms in2_stay7
#print axioms parses1
#print axioms parses2
end Tests.AdversarialInstantiation.P961
