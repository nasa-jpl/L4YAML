module

public import Tests.AdversarialInstantiation.SavedOnLineRows
public meta import Tests.AdversarialInstantiation.SavedOnLineRows
import all Tests.AdversarialInstantiation.AheadRestCheck

/-!
# Item 994: the candidate stop of `SideCloseKeyRest` at item 992's eight accepted inputs

Part 1 is the side's own walk (item 957's `arms`, the `closeKeyRest` row) and item 992's row on the
eight accepted inputs, the control and the two refused kin: a SEARCH reading on Boolean mirrors, not
a proof.  Part 2 is Lean at input 1.
-/

namespace Tests.AdversarialInstantiation.P994
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover

def ctx : String := "- &x b: &y\n  "
def accepted : List String :=
  ["&x !t [c]: d", "&x !t {c: d}: e", "&x !t [c] : d", "&x !t [[c]]: d",
   "!t &x [c]: d", "!t &x {c: d}: e", "!t &x [c] : d", "!t &x [[c]]: d"].map (ctx ++ ·)
def control : String := ctx ++ "!u [c]: d"
def kin : List String := [ctx ++ "&x !t [c]:\n  d", ctx ++ "!t &x [c]:\n  d"]

/-- Per input: accepted?, the walk's `closeKeyRest` rows (item 957), item 992's row. -/
def reading (r : String) : Bool × List String × List String :=
  (P869.cls r == 0, (P957.arms r).filter (P957.sideOf · == "closeKeyRest"), SavedOnLineRows.unsavedRows r)

/-- The first read was an `#eval` of this list; the pin is the second.  `STOP`: the side is asked at
the base close and no decider of the mirror clears it.  The control has no `closeKeyRest` row. -/
def expectedReading : List (Bool × List String × List String) :=
  let stop := ["closeKeyRest | STOP"]
  let tag := ["owed | no PropOpenOwed disjunct | last tag | MEMBER: the `:` PASSES"]
  let anchor := ["owed | no PropOpenOwed disjunct | last anchor | MEMBER: the `:` PASSES"]
  [(true, stop, tag), (true, stop, tag), (true, stop, tag), (true, stop, tag),
   (true, stop, anchor), (true, stop, anchor), (true, stop, anchor), (true, stop, anchor),
   (true, [], ["not owed | no PropOpenOwed disjunct | last tag | MEMBER: the `:` PASSES"]),
   (false, stop, tag), (false, stop, anchor)]

#guard (accepted ++ [control] ++ kin).map reading == expectedReading

/-! ## Part 2: Lean at the candidate (the proof part; 150-line halt)

`P961.stateAt i k` is the state behind `k` steps, `P961.pre i k` its landing and character.  State 6
is behind the key's first property, 7 behind its second (the open's park), `n` behind the base close.

The statements relied on, from source (`StreamBridge.lean`, `TraceSidePrice.lean`,
`CloseKeyLineRows.lean`):

```lean
def SideCloseKeyRest (input : String) : Prop :=
  ∀ sc s', CloseStep input sc s' → KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input sc →
    PropColonKey ⟨input.toList, 0⟩ s'

def PropColonKey (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  PropKey sp_start sc ∨ ColonKey sp_start sc

def PropKey (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  TKeyFrames0 true sp_start sc ∨ TKeyStay0 true sp_start sc

def ColonKey (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∀ s_prep s'' : ScannerState, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) →
    IndicatorStep s_prep s'' ':' →
    (∃ pr, TKeyFrames0 pr sp_start sc) ∨ (∃ pr, TKeyStay0 pr sp_start sc) ∨
      s_prep.simpleKey.pos.offset = s_prep.offset ∨ s_prep.simpleKey.possible = false ∨
      ∃ l, s_prep.explicitKeyLine = some l ∧ l ≠ s_prep.line ∧ s_prep.simpleKey.pos.line = l

def TKeyFrames0 (pr : Bool) (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  TKeyFramesOn pr (pendLevels sc) sp_start sc ∧
    ∀ l ks, levelsOf sc = l :: ks → l.width < sc.simpleKey.pos.col

def TKeyStay0 (pr : Bool) (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ ks, TKeyFramesOn pr (ks.map (markPend sc.indents sc.pendingKeys)) sp_start sc ∧
    (levelsOf sc = FrameLevel.map sc.simpleKey.pos.col :: ks ∨
      levelsOf sc = FrameLevel.seq sc.simpleKey.pos.col :: FrameLevel.map sc.simpleKey.pos.col :: ks)

def Owed (input : String) (p : ScannerState) : Prop :=
  ∃ sc0 c, ScanPrefix input sc0 ∧ sc0.flowLevel = 0 ∧
    scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ KeyOpenOwed input sc0 p ∧
    ∃ s1, scanNextToken sc0 = .ok (some s1) ∧ 1 ≤ s1.flowLevel

def KeyOpenOwed (input : String) (sc s_prep : ScannerState) : Prop :=
  sc.directivesPresent = true ∨ (KeyOpenResidue ⟨input.toList, 0⟩ sc s_prep ∧
    (PropStepClear input sc → PropOpenOwed sc s_prep))

def KeyOpenResidue (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  (((∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∨ SeqTop s_prep) ∧
      KeyStayResidue sc s_prep) ∨
    ((¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∧ ¬ SeqTop s_prep ∧
      (KeyResidue sp_start sc s_prep ∨ (s_prep.col : Int) ≤ s_prep.currentIndent))

def KeyResidue (sp_start : SurfPos) (sc s_prep : ScannerState) : Prop :=
  OpenFinished sp_start sc ∨ (∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ sp_scan.col = 0 ∧ sc.allowDirectives = false) ∨
    (KeyWhiteRun sc s_prep ∧ CompactGuard sc s_prep) ∨
    ((s_prep.peek? = some '&' ∨ s_prep.peek? = some '!') ∧ PropLast sc ∧
      ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks)

inductive PropStepClear (input : String) : ScannerState → Prop where
  | first {sc0 s_prep sc : ScannerState} {c : Char} : ScanPrefix input sc0 → scanNextToken sc0 = .ok (some sc) →
      sc0.flowLevel = 0 → scanNextToken_preprocess sc0 = .ok (some (s_prep, c)) → ContentStep s_prep sc c →
      (c = '&' ∨ c = '!') → ¬ KeyOwed ⟨input.toList, 0⟩ sc0 s_prep sc c → PropStepClear input sc
  | more {sc0 s_prep sc : ScannerState} {c : Char} : PropStepClear input sc0 → ScanPrefix input sc0 →
      scanNextToken sc0 = .ok (some sc) → sc0.flowLevel = 0 →
      scanNextToken_preprocess sc0 = .ok (some (s_prep, c)) → ContentStep s_prep sc c →
      (c = '&' ∨ c = '!') → ¬ PropRunOwed sc0 s_prep c → PropStepClear input sc

def KeyOwed (sp_start : SurfPos) (sc s_prep s' : ScannerState) (c : Char) : Prop :=
  c = '|' ∨ c = '>' ∨
    (¬ SavedBody s_prep s' c ∧ (s'.line ≠ s_prep.line ∨
      (s'.line = s_prep.line ∧
        (((∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∧ KeyStayResidue sc s_prep) ∨
        ((¬ ∃ ks, levelsOf s_prep = FrameLevel.map s_prep.col :: ks) ∧ ¬ SeqTop s_prep ∧
          (KeyResidue sp_start sc s_prep ∨
            (s_prep.col : Int) ≤ s_prep.currentIndent)) ∨
        (SeqTop s_prep ∧ KeyStayResidue sc s_prep)))))

def PropRunOwed (sc s_prep : ScannerState) (c : Char) : Prop :=
  sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨
    PropFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)

def PropFull (sc : ScannerState) : Prop :=
  ∃ ts t₁ mid t₂, sc.tokens.toList = ts ++ t₁ :: (mid ++ [t₂]) ∧ t₁.val.isNodeProperty = true ∧
    t₂.val.isNodeProperty = true ∧ ∀ m ∈ mid, m.val = .placeholder

def RefusedOnLine (P : ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', Owed input p → P p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    p.simpleKey.pos.line = p.line → KeyKept q → False

def UnsavedOnLine (input : String) : Prop :=
  RefusedOnLine (fun p => p.simpleKeyAllowed = false ∧ p.implicitValueLine ≠ some p.line) input
```

Nothing here decides `SideCloseKeyRest`: `CloseStep`'s `Depth0` and the conclusion's `TKeyStay0 false`
are grammar existentials, neither derived nor refuted. -/

open P961 L4YAML.Proofs.Serialization

deriving instance DecidableEq for SimpleKeyState, IndentEntry

/-- A property's park `k` and its landing one space further, off every level's column. -/
structure Park (i : String) (k : Nat) : Prop where
  pk : preOk i k = true
  m : (levelsOf (pre i k).1).head? ≠ some (FrameLevel.map (pre i k).1.col)
  q : (levelsOf (pre i k).1).head? ≠ some (FrameLevel.seq (pre i k).1.col)
  last : lastProp (stateAt i k) = some true
  inS : (stateAt i k).input = i
  inP : (pre i k).1.input = i
  drop : i.toList.drop (stateAt i k).offset = ' ' :: i.toList.drop (pre i k).1.offset
  col : (pre i k).1.col = (stateAt i k).col + 1
  col' : (stateAt i k).col ≠ 0
  ascii : i.toList.all (fun c => c.utf8Size == 1) = true

/-- The decidable facts of the candidate: the run (6, 7), the open (7, 8), the close `n` and its `:`. -/
structure Cand (i : String) (n : Nat) : Prop where
  le : 8 ≤ n
  ok : ∀ k, k ≤ n → stepOk i k = true
  p6 : Park i 6
  p7 : Park i 7
  c6 : (pre i 6).2 = '&' ∨ (pre i 6).2 = '!'
  line7 : (stateAt i 7).line = (pre i 6).1.line
  full6 : fullB (stateAt i 6).tokens.toList = true
  offs : ∀ k, k < 7 → (stateAt i k).offset < (stateAt i 7).offset
  f7 : (stateAt i 7).flowLevel = 0
  f8 : 1 ≤ (stateAt i 8).flowLevel
  ska7 : (pre i 7).1.simpleKeyAllowed = false
  ivl7 : (pre i 7).1.implicitValueLine ≠ some (pre i 7).1.line
  pline : (pre i 7).1.simpleKey.pos.line = (pre i 7).1.line
  fn : (stateAt i n).flowLevel = 0
  keq : (stateAt i n).simpleKey = (pre i 7).1.simpleKey
  ivleq : (stateAt i n).implicitValueLine = (pre i 7).1.implicitValueLine
  indeq : (stateAt i n).indents = (pre i 7).1.indents
  doceq : (stateAt i n).docStartLine = (pre i 7).1.docStartLine
  lvn : levelsOf (stateAt i n) = [FrameLevel.map 2, FrameLevel.seq 0]
  kcoln : (stateAt i n).simpleKey.pos.col = 2
  lastn : lastProp (stateAt i n) = some false
  pkn : preOk i n = true
  fln : flowNo i n = true
  bn : blockNone i n = false
  nmn : noMarker i n = true
  cn : (pre i n).2 = ':'
  qk : (pre i n).1.simpleKey = (stateAt i n).simpleKey
  qline : (pre i n).1.line = (pre i 7).1.line
  koffn : (pre i n).1.simpleKey.pos.offset ≠ (pre i n).1.offset
  kpossn : (pre i n).1.simpleKey.possible = true
  ekln : (pre i n).1.explicitKeyLine = none

section
variable {i : String} {n : Nat} (F : Cand i n)
include F

lemma preN : scanNextToken_preprocess (stateAt i n) = .ok (some ((pre i n).1, ':')) := by
  rw [← F.cn]; exact pre_eq i n F.pkn

lemma indicatorN : IndicatorStep (pre i n).1 (stateAt i (n + 1)) ':' := by
  have := indicator_step i n (F.ok n (Nat.le_refl _)) F.pkn F.fln F.bn F.nmn (by rw [F.cn]; decide)
  rwa [F.cn] at this

/-- **`PropColonKey` at the close is `TKeyStay0 false` there**: every other disjunct is refuted. -/
lemma colonKey_iff : PropColonKey ⟨i.toList, 0⟩ (stateAt i n) ↔ TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i n) := by
  have nf : ∀ pr, ¬ TKeyFrames0 pr ⟨i.toList, 0⟩ (stateAt i n) := fun pr ⟨_, h⟩ => by
    have := h _ _ F.lvn; rw [F.kcoln] at this; exact Nat.lt_irrefl _ this
  have ns : ¬ TKeyStay0 true ⟨i.toList, 0⟩ (stateAt i n) := by
    rintro ⟨ks, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpr⟩, -⟩
    obtain ⟨-, -, -, -, -, -, ⟨t, ht, hv⟩, -⟩ := hpr rfl
    have := F.lastn; unfold lastProp at this; rw [ht] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this] at hv; cases hv
  refine ⟨fun h => ?_, fun h => .inr fun _ _ _ _ => .inr (.inl ⟨false, h⟩)⟩
  rcases h with (h | h) | h
  · exact absurd h (nf true)
  · exact absurd h ns
  · rcases h _ _ (preN F) (indicatorN F) with ⟨pr, h⟩ | ⟨pr, h⟩ | h | h | ⟨l, h, -⟩
    · exact absurd h (nf pr)
    · cases pr
      · exact h
      · exact absurd h ns
    · exact absurd h F.koffn
    · rw [F.kpossn] at h; cases h
    · rw [F.ekln] at h; cases h

end

/-- `KeyOpenResidue`'s and `KeyOwed`'s side off a level's column, at a property's park: `KeyResidue`
by `KeyWhiteRun` (one space on the park's line) and a vacuous `CompactGuard` (the last token is a
property, not an entry's). -/
lemma keyResidue {i : String} {k : Nat} (F : Park i k) (path : ScanPrefix i (stateAt i k)) :
    (¬ ∃ ks, levelsOf (pre i k).1 = FrameLevel.map (pre i k).1.col :: ks) ∧ ¬ SeqTop (pre i k).1 ∧
      KeyResidue ⟨i.toList, 0⟩ (stateAt i k) (pre i k).1 := by
  refine ⟨fun ⟨ks, h⟩ => F.m (by rw [h]; rfl), fun ⟨ks, h⟩ => F.q (by rw [h]; rfl),
    .inr (.inr (.inl ⟨?_, fun _ ⟨t, ht, h⟩ _ => ?_⟩))⟩
  · obtain ⟨sp, hc⟩ := corr_of_prefix path
    have hx : ∃ sp', ScannerSurfCorr (pre i k).1 sp' :=
      L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hc (pre i k).1 (pre i k).2
        (pre_eq i k F.pk)
    obtain ⟨sp', hc'⟩ := hx
    obtain ⟨pr, he, hb⟩ := hc.input_prefix
    obtain ⟨pr', he', hb'⟩ := hc'.input_prefix
    rw [F.inS] at he
    rw [F.inP] at he'
    have h1 := drop_of_prefix F.ascii he hb
    have h2 := drop_of_prefix F.ascii he' hb'
    have e1 : sp = ⟨' ' :: sp'.chars, sp.col⟩ := by
      cases sp; simp only [SurfPos.mk.injEq, and_true]; rw [h2, ← F.drop]; exact h1
    have e2 : sp' = ⟨sp'.chars, sp.col + 1⟩ := by
      cases sp'; simp only [SurfPos.mk.injEq, true_and]; rw [hc.col_eq]; rw [← F.col]; exact hc'.col_eq
    refine ⟨sp, sp', sp, hc, hc', ?_, .inl ⟨rfl, by rw [hc.col_eq]; exact F.col'⟩⟩
    rw [e1]; conv => rhs; rw [e2]
    exact .cons _ _ _ (.space _ _) (.nil _)
  · have := F.last
    unfold lastProp at this
    rw [ht] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rcases h with h | h | ⟨h, -⟩ <;> rw [h] at this <;> cases this

lemma next_eq {i : String} {n : Nat} {s : ScannerState} (h : scanNextToken (stateAt i n) = .ok (some s)) :
    stateAt i (n + 1) = s := by
  show (match scanNextToken (stateAt i n) with | .ok (some s) => s | _ => stateAt i n) = s
  rw [h]

lemma index_of_prefix {i : String} {s : ScannerState} (h : ScanPrefix i s) : ∃ n, s = stateAt i n := by
  induction h with
  | seed => exact ⟨0, rfl⟩
  | step _ hok ih => obtain ⟨n, rfl⟩ := ih; exact ⟨n + 1, (next_eq hok).symm⟩

lemma off_mono (i : String) (n m : Nat) (h : n ≤ m) : (stateAt i n).offset ≤ (stateAt i m).offset := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact Nat.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · refine Nat.le_trans (ih (by omega)) ?_
      show _ ≤ (match scanNextToken (stateAt i m) with | .ok (some s) => s | _ => stateAt i m).offset
      split
      · next s hs => exact Nat.le_of_lt (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ _ hs)
      · exact Nat.le_refl _
    · obtain rfl : n = m + 1 := by omega
      exact Nat.le_refl _

section
variable {i : String} {n : Nat} (F : Cand i n)
include F

/-- The scan's path enters state 7 from state 6 only. -/
lemma pred7 {s : ScannerState} (path : ScanPrefix i s)
    (hok : scanNextToken s = .ok (some (stateAt i 7))) : s = stateAt i 6 := by
  obtain ⟨k, rfl⟩ := index_of_prefix path
  have hp := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ _ hok
  have e := next_eq hok
  rcases Nat.lt_trichotomy k 6 with h | rfl | h
  · have := F.offs (k + 1) (by omega); rw [e] at this; omega
  · rfl
  · have := off_mono i 7 k (by omega); omega

lemma path7 : ScanPrefix i (stateAt i 7) := prefix_of i 7 fun k hk => F.ok k (by have := F.le; omega)

/-- `KeyOwed` at the key's second property (state 6 to 7). -/
lemma keyOwed6 : KeyOwed ⟨i.toList, 0⟩ (stateAt i 6) (pre i 6).1 (stateAt i 7) (pre i 6).2 := by
  obtain ⟨hm, hq, hr⟩ := keyResidue F.p6 (prefix_of i 6 fun k hk => F.ok k (by have := F.le; omega))
  exact .inr (.inr ⟨fun hs => F.c6.elim hs.1 hs.2.2.1, .inr ⟨F.line7, .inr (.inl ⟨hm, hq, .inl hr⟩)⟩⟩)

/-- The run is not clear at the open's park: its step is `KeyOwed`, and `PropFull` at state 6 (the
previous line's dangling property and the key's first) shuts `PropStepClear.more`. -/
lemma notClear7 : ¬ PropStepClear i (stateAt i 7) := by
  have key : ∀ s, PropStepClear i s → s = stateAt i 7 → False := by
    intro s h e
    cases h with
    | first path hok _ hp _ _ hno =>
      subst e
      obtain rfl := pred7 F path hok
      obtain ⟨rfl, rfl⟩ := pre_inj F.p6.pk hp
      exact hno (keyOwed6 F)
    | more _ path hok _ hp _ _ hno =>
      subst e
      obtain rfl := pred7 F path hok
      exact hno (.inr (.inr (.inr (.inl (propFull_of_fullB F.full6)))))
  exact fun h => key _ h rfl

/-- **`Owed` at the open's landing.** -/
lemma owed : P957.Owed i (pre i 7).1 := by
  obtain ⟨hm, hq, hr⟩ := keyResidue F.p7 (path7 F)
  exact ⟨_, _, path7 F, F.f7, pre_eq i 7 F.p7.pk,
    .inr ⟨.inr ⟨hm, hq, .inl hr⟩, fun h => absurd h (notClear7 F)⟩, _,
    step_eq i 7 (F.ok 7 (by have := F.le; omega)), F.f8⟩

/-- **`UnsavedOnLine` is false as stated at the candidate**: every hypothesis holds at the open's
landing and the close, and its conclusion is `False`. -/
lemma not_unsaved : ¬ P960.UnsavedOnLine i := fun U =>
  U _ _ _ _ (owed F) ⟨F.ska7, F.ivl7⟩ (prefix_of i n fun k hk => F.ok k (by omega)) F.fn F.keq F.ivleq
    F.indeq F.doceq (preN F) (indicatorN F) F.qk F.kpossn F.qline F.pline
    (fun l h => by rw [F.ekln] at h; cases h)

end

def in1 : String := ctx ++ "&x !t [c]: d"
lemma cand1 : Cand in1 10 := by
  constructor <;> first | (constructor <;> native_decide) | native_decide


/-- Input 1, `PropColonKey` at the close: NOT DECIDED; it is `TKeyStay0 false` there. -/
lemma in1_colonKey_iff : PropColonKey ⟨in1.toList, 0⟩ (stateAt in1 10) ↔
    TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 10) := colonKey_iff cand1
/-- Input 1, `Owed` at the open's landing: PROVED. -/
lemma in1_owed : P957.Owed in1 (pre in1 7).1 := owed cand1
/-- Input 1: `UnsavedOnLine` is false as stated. -/
lemma in1_not_unsaved : ¬ P960.UnsavedOnLine in1 := not_unsaved cand1

#print axioms colonKey_iff
#print axioms owed
#print axioms not_unsaved
#print axioms cand1
#print axioms in1_colonKey_iff
#print axioms in1_owed
#print axioms in1_not_unsaved


/-! ## Item 997: `TKeyStay0 false` and `Depth0` behind the close of input 1

Neither is decided.  What compiles: both follow from the key's state at the open's park
(`PropKey` at state 7), and the two producers of that state are silent at the key's second property.

```lean
def PropOpenOwed (sc s_prep : ScannerState) : Prop :=
  sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨ sc.simpleKey.pos.line ≠ s_prep.line

def Depth0 (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  TDepth0 sp_start sc ∧ SDepth0 sp_start sc ∧ ScanBundle sc

def ParkClear (sc : ScannerState) : Prop :=
  danglingNodePos? sc = none ∧ underIndentedFlowValuePos? sc = none
```
-/

/-- The decidable facts of the open (7 to 8), the collection (8, 9) and the close's park. -/
structure Open (i : String) : Prop where
  fl : ∀ k, k ≤ 7 → (stateAt i k).flowLevel = 0
  f9 : 1 ≤ (stateAt i 9).flowLevel
  dir7 : (stateAt i 7).directivesPresent = false
  line7 : ¬ (stateAt i 7).line < (pre i 7).1.line
  off7 : (pre i 7).1.offset ≠ (stateAt i 7).offset
  kline7 : (stateAt i 7).simpleKey.pos.line = (pre i 7).1.line
  npc : ¬ ParkClear (stateAt i 10)

section
variable {i : String} (F : Cand i 10) (G : Open i)
include F G

/-- **The frame at the park is not the producers' to give**: at the key's second property each of
`propAhead_of_prop` and `propKey_of_propKey` concludes `PropKey` at state 7 or a side, and each side
holds (`KeyOwed`; `PropRunOwed`, by `PropFull` at state 6). -/
lemma producers6 (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 6)) (hK : PropKey ⟨i.toList, 0⟩ (stateAt i 6))
    (hc : ContentStep (pre i 6).1 (stateAt i 7) (pre i 6).2) :
    ((PropKey ⟨i.toList, 0⟩ (stateAt i 7) ∨ KeyOwed ⟨i.toList, 0⟩ (stateAt i 6) (pre i 6).1 (stateAt i 7) (pre i 6).2) ∧
      (PropKey ⟨i.toList, 0⟩ (stateAt i 7) ∨ PropRunOwed (stateAt i 6) (pre i 6).1 (pre i 6).2)) ∧
    KeyOwed ⟨i.toList, 0⟩ (stateAt i 6) (pre i 6).1 (stateAt i 7) (pre i 6).2 ∧
      PropRunOwed (stateAt i 6) (pre i 6).1 (pre i 6).2 :=
  have ok := step_eq i 6 (F.ok 6 (by omega))
  ⟨⟨propAhead_of_prop hT (G.fl 6 (by omega)) (pre_eq i 6 F.p6.pk) hc ok F.c6,
    propKey_of_propKey hT hK (G.fl 6 (by omega)) (pre_eq i 6 F.p6.pk) hc ok F.c6⟩,
    keyOwed6 F, .inr (.inr (.inr (.inl (propFull_of_fullB F.full6))))⟩

/-- The S side at the block states up to the open's park. -/
lemma sdepth : ∀ k, k ≤ 7 → SDepth0 ⟨i.toList, 0⟩ (stateAt i k)
  | 0, _ => (scanSeed_depth0 i).2.2.1
  | k + 1, h => SDepth0.step (step_eq i k (F.ok k (by omega))) (G.fl k (by omega)) (G.fl (k + 1) h)
      (bundle_of_prefix (prefix_of i k fun j hj => F.ok j (by omega))) (sdepth k (by omega))

/-- **Both facts behind the close follow from the key's state at the open's park**: the open is not
on a side of `flowKeyOn_of_propKey`, the flow key's fold carries it to the close, the `:` there reads
`TKeyStay0 false`, and the close is not `ParkClear`, so it lands on `Depth0`. -/
lemma close_of_propKey7 (hK : PropKey ⟨i.toList, 0⟩ (stateAt i 7)) :
    TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 10) ∧ Depth0 ⟨i.toList, 0⟩ (stateAt i 10) := by
  have ok : ∀ k, k ≤ 10 → scanNextToken (stateAt i k) = .ok (some (stateAt i (k + 1))) :=
    fun k h => step_eq i k (F.ok k h)
  have h8 : FlowKeyOn ⟨i.toList, 0⟩ (stateAt i 8) :=
    (flowKeyOn_of_propKey hK (sdepth F G 7 (Nat.le_refl _)) (bundle_of_prefix (path7 F)) (ok 7 (by omega))
      F.f7 F.f8 (pre_eq i 7 F.p7.pk)).resolve_right fun h => by
        rcases h with h | h | h | h | h
        · rw [G.dir7] at h; cases h
        · exact G.line7 h
        · exact F.p7.col' h
        · exact G.off7 h
        · exact h G.kline7
  have h9 := (flowKeyOn_fold_step (ok 8 (by omega)) F.f8 h8).1 G.f9
  refine ⟨(colonKey_iff F).mp (.inr fun sp s'' hp hi => ?_), ?_⟩
  · rcases (flowKeyOn_fold_step (ok 9 (by omega)) G.f9 h9).2 F.fn sp s'' hp hi with h | h | h | h
    · exact .inl ⟨false, h⟩
    · exact .inr (.inl ⟨false, h⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  · obtain ⟨s_key, k, ks, s_m, -, hF, -⟩ := h9
    exact depth0_of_flowClosed_held ((flow_fold_step _ _ _ (ok 9 (by omega)) G.f9 hF.1).2 F.fn) G.npc

end

lemma open1 : Open in1 := by constructor <;> native_decide

/-- Input 1: `TKeyStay0 false` and `Depth0` behind the close, off `PropKey` at the open's park. -/
lemma in1_close_of_propKey7 : PropKey ⟨in1.toList, 0⟩ (stateAt in1 7) →
    TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 10) ∧ Depth0 ⟨in1.toList, 0⟩ (stateAt in1 10) :=
  close_of_propKey7 cand1 open1

/-- **The frame list behind the close is forced**: `TKeyStay0 false` there is `TKeyFramesOn false`
over the one list `[seq 0]` (the levels are the mapping at the key's column 2 over the sequence). -/
lemma stay10_iff {i : String} (F : Cand i 10) : TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 10) ↔
    TKeyFramesOn false ([FrameLevel.seq 0].map (markPend (stateAt i 10).indents (stateAt i 10).pendingKeys))
      ⟨i.toList, 0⟩ (stateAt i 10) := by
  refine ⟨?_, fun h => ⟨_, h, .inl (by rw [F.lvn, F.kcoln])⟩⟩
  rintro ⟨ks, h, hl | hl⟩ <;> rw [F.lvn, F.kcoln] at hl
  · injection hl with _ h2
    subst h2; exact h
  · injection hl with h1 _
    cases h1

/-- The decidable conjuncts of `TKeyFramesOn` behind the close hold: no refutation from them. -/
lemma in1_frame_conjuncts : (stateAt in1 10).simpleKey.possible = true ∧
    (stateAt in1 10).simpleKey.pos.col = 2 ∧ (stateAt in1 10).allowDirectives = false := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

#print axioms producers6
#print axioms close_of_propKey7
#print axioms in1_close_of_propKey7
#print axioms stay10_iff
#print axioms in1_frame_conjuncts



/-! ## Item 998: `SideKey`'s walk, then `PropKey` at the open's park of input 1

Part 1: the `key` rows of item 957's `arms`, a SEARCH reading on Boolean mirrors. -/

/-- Per input: accepted?, the walk's `key` rows in step order. -/
def keyReading (r : String) : Bool × List String :=
  (P869.cls r == 0, (P957.arms r).filter (P957.sideOf · == "key"))

/-- The first read was an `#eval` of this list; the pin is the second.  Rows in step order: the
first line's `&x`, `b`, `&y`; the key's first property; its second; the value `d`.  The control has
one property and no fifth row.  No `STOP`. -/
def expectedKeyReading : List (Bool × List String) :=
  let no := "key | not asked: `KeyOwed` refuted"
  let asked := "key | asked, no inherited key's `:`: no `:` next"
  let two := (true, [no, "key | not asked: `PropOwed` refuted", asked, no, asked, no])
  [two, two, two, two, two, two, two, two,
   (true, [no, "key | not asked: `PropOwed` refuted", asked, no, no])]

#guard (accepted ++ [control]).map keyReading == expectedKeyReading

/-! Part 2: Lean at input 1.  The statements relied on, from source (`StreamBridge.lean`):

```lean
def KeyEntry (sp_start : SurfPos) (sc s_prep : ScannerState) (ks : List FrameLevel) : Prop :=
  ∃ sp_block sp_prep ev_c ev, TSLYamlStream sp_start sc sp_block ev_c ev [] ∧
    ScannerSurfCorr s_prep sp_prep ∧ s_prep.simpleKey.possible = true ∧
    s_prep.simpleKey.pos.col = s_prep.col ∧ s_prep.simpleKey.pos.line = s_prep.line ∧
    (∀ sp_e ev_e, TBlockMapEntry s_prep.col sp_prep sp_e ev_e →
      TResumeFrames (TFreeStream sp_start sp_prep) (FrameLevel.map s_prep.col :: ks) sp_e (ev_c ++ ev ++ ev_e)) ∧
    ∀ e, ForbiddenFree.DocFree sc e → SForbiddenFree sp_prep e
```
-/

/-- `PropColonKey` at the open's park, by its `ColonKey` side: no `:` is handed next.  This is the
conclusion `SideKey` asks at the key's second property; it is not `PropKey`. -/
lemma in1_propColonKey7 : PropColonKey ⟨in1.toList, 0⟩ (stateAt in1 7) :=
  .inr (P287.colonKey_of_noColon (by native_decide))

/-- The surface position of a state of input `i`. -/
def posOf (i : String) (s : ScannerState) : SurfPos := ⟨i.toList.drop s.offset, s.col⟩

/-- The events of the key's run, read off its two spans. -/
def runEv (i : String) : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event :=
  anchorEvents (span (posOf i (pre i 5).1) (posOf i (stateAt i 6))) ++
    ([] ++ tagEvents (span (posOf i (pre i 6).1) (posOf i (stateAt i 7))))

lemma corr_eq {i : String} {s : ScannerState} {sp : SurfPos}
    (ha : i.toList.all (fun c => c.utf8Size == 1) = true) (hin : s.input = i)
    (hc : ScannerSurfCorr s sp) : sp = posOf i s := by
  obtain ⟨pr, he, hb⟩ := hc.input_prefix
  rw [hin] at he
  cases sp
  simp only [posOf, SurfPos.mk.injEq]
  exact ⟨drop_of_prefix ha he hb, hc.col_eq⟩

/-- The decidable facts of the key's run (5 to 6 its anchor, 6 to 7 its tag) and of its park. -/
structure Run (i : String) : Prop where
  pk5 : preOk i 5 = true
  kind : ∀ k, k < 7 → 5 ≤ k → (flowNo i k && blockNone i k && noMarker i k) = true ∧ (pre i k).2 ≠ '%' ∧
    (pre i k).1.allowDirectives = false
  c5 : (pre i 5).2 = '&'
  c6 : (pre i 6).2 = '!'
  in5 : (pre i 5).1.input = i
  free : noTriple (i.toList.drop (pre i 5).1.offset) = true
  evs : TokenEvents.goOut (stateAt i 7).tokens.toList [] =
    ((TokenEvents.goOut (stateAt i 5).tokens.toList []).1 ++ runEv i, [])
  poss : (stateAt i 7).simpleKey.possible = true
  kcol : (stateAt i 7).simpleKey.pos.col = (pre i 5).1.col
  nd : (stateAt i 7).allowDirectives = false
  nic : (stateAt i 7).needIndentCheck = false
  ska : (stateAt i 7).simpleKeyAllowed = false
  full : fullB (stateAt i 7).tokens.toList = true
  peek : (stateAt i 7).peek? = some ' '
  lv : levelsOf (stateAt i 7) = [FrameLevel.map (stateAt i 7).simpleKey.pos.col, FrameLevel.seq 0]
  mark : [FrameLevel.seq 0].map (markPend (stateAt i 7).indents (stateAt i 7).pendingKeys) = [FrameLevel.seq 0]
  koff : listByteSize (i.toList.take (pre i 5).1.offset) = (stateAt i 7).simpleKey.pos.offset

/-- The key's two property steps are the content dispatcher's. -/
lemma disp {i : String} (F : Cand i 10) (G : Run i) (k : Nat) (hk : k < 7) (hk' : 5 ≤ k)
    (hp : preOk i k = true) :
    scanNextToken_dispatchContent (pre i k).1 (pre i k).2 = .ok (stateAt i (k + 1)) := by
  obtain ⟨h, h3, h4⟩ := G.kind k hk hk'
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, -, hd⟩ := content_step i k (F.ok k (by omega)) hp h.1.1 h.1.2 h.2 h3
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hd
  exact hd

/-- **The key's state at the open's park, off the key's entry at its landing**: the run's anchor and
tag are the scanner's two steps, read as `[96]`'s anchor-first arm; the run's own shape is read off
the steps, not off `PropsShape`. -/
lemma propKey7_of_keyEntry {i : String} (F : Cand i 10) (G : Run i)
    (hE : KeyEntry ⟨i.toList, 0⟩ (stateAt i 5) (pre i 5).1 [FrameLevel.seq 0]) :
    PropKey ⟨i.toList, 0⟩ (stateAt i 7) := by
  obtain ⟨sp_block, sp5, ev_c, ev, hS, hc5, -, -, -, -, h_ent, -⟩ := hE
  have d5 := disp F G 5 (by omega) (by omega) G.pk5
  have d6 := disp F G 6 (by omega) (by omega) F.p6.pk
  rw [G.c5] at d5
  rw [G.c6] at d6
  obtain ⟨sp6, hanc, -, hc6⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchorProp_prod _ _ hc5
    ((L4YAML.Proofs.StreamAccum.preprocess_some_peek (pre_eq i 5 G.pk5)).trans (congrArg some G.c5)) d5
  obtain ⟨sp6', hc6'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hc6
    (pre i 6).1 (pre i 6).2 (pre_eq i 6 F.p6.pk)
  obtain ⟨sp7, htag, -, hc7⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tagProp_prod _ _ hc6'
    ((L4YAML.Proofs.StreamAccum.preprocess_some_peek (pre_eq i 6 F.p6.pk)).trans (congrArg some G.c6)) d6
  obtain rfl := corr_eq F.p6.ascii G.in5 hc5
  obtain rfl := corr_eq F.p6.ascii F.p6.inS hc6
  obtain rfl := corr_eq F.p6.ascii F.p6.inP hc6'
  obtain rfl := corr_eq F.p6.ascii F.p7.inS hc7
  have hsep : SSeparate 0 .blockKey (posOf i (stateAt i 6)) (posOf i (pre i 6).1) := by
    unfold posOf
    rw [F.p6.drop, F.p6.col]
    exact L4YAML.Proofs.PreprocessProduction.GStar_SSWhite_to_SSeparateInLine _ _
      (.cons _ _ _ (.space _ _) (.nil _)) (fun h => by injection h with _ h; omega)
  have hprops : TCNsProperties 0 .blockKey (posOf i (pre i 5).1) (posOf i (stateAt i 7)) (runEv i) :=
    .anchorFirst _ (posOf i (stateAt i 6)) _ _ _ ⟨hanc, rfl⟩
      (.some _ _ _ (.mk _ (posOf i (pre i 6).1) _ [] _ ⟨hsep, rfl⟩ ⟨htag, rfl⟩))
  have hnext : L4YAML.Proofs.StreamAccum.NextIsSep (stateAt i 7) := by
    unfold L4YAML.Proofs.StreamAccum.NextIsSep
    rw [G.peek]
    exact .inl rfl
  have hpl : PropLast (stateAt i 7) := by
    have := F.p7.last
    unfold lastProp at this
    cases h : (stateAt i 7).tokens.back? with
    | none => rw [h] at this; cases this
    | some t => rw [h] at this; exact ⟨t, h, by simpa using this⟩
  have b := bundle_of_prefix (path7 F)
  refine .inr ⟨[FrameLevel.seq 0], ⟨sp_block, _, posOf i (pre i 5).1, _, (pre i 5).1.col, ev_c, ev, runEv i,
    ⟨hS.stream, G.evs.trans (by simp [hS.events])⟩, hc7,
    fun sp_ind hw => .jsonKey _ _ _ _ (.propsEmpty 0 .blockKey _ _ _ hprops)
      (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw),
    .nil _, fun _ _ => hnext.gate, by rw [G.mark]; exact h_ent, fun e _ => free_of_noTriple G.free,
    G.poss, G.kcol, G.nd, b.base, b.mono,
    fun _ => ⟨⟨i.toList.take (pre i 5).1.offset, by rw [F.p7.inS]; exact (List.take_append_drop _ _).symm, G.koff⟩,
      hprops, rfl, hnext, G.nic, G.ska, hpl, .inr (.inr (propFull_of_fullB G.full))⟩⟩, .inl G.lv⟩

lemma run1 : Run in1 := by
  constructor <;> native_decide

/-- The decidable facts of the key's landing: state 5 (behind the previous line's `&y`) and its
preprocess, across the line break. -/
structure Land (i : String) : Prop where
  f5 : (stateAt i 5).flowLevel = 0
  dp : (stateAt i 5).directivesPresent = false
  col : (pre i 5).1.col ≠ 0
  lv : levelsOf (pre i 5).1 = [] ++ FrameLevel.map (pre i 5).1.col :: [FrameLevel.seq 0]
  dang : danglingNodePos? (stateAt i 5) = none
  under : underIndentedFlowValuePos? (stateAt i 5) = none
  mark : [FrameLevel.seq 0].map (markPend (pre i 5).1.indents (pre i 5).1.pendingKeys) = [FrameLevel.seq 0]
  inS : (stateAt i 5).input = i
  cols : (stateAt i 5).col ≠ (pre i 5).1.col
  nl : (i.toList.drop (stateAt i 5).offset).head? = some '\n'
  tab : '\t' ∉ i.toList

/-- **The key's entry at its landing, off the frames at the park in front**: item 625's
`keyEntryStay_of_frames0`, whose one side (`KeyWhiteRun`) is refuted: the landing is across a line
break, and the input holds no tab. -/
lemma keyEntry5_of_frames {i : String} (F : Cand i 10) (G : Run i) (L : Land i)
    (hT : TFrames0 ⟨i.toList, 0⟩ (stateAt i 5)) :
    KeyEntry ⟨i.toList, 0⟩ (stateAt i 5) (pre i 5).1 [FrameLevel.seq 0] := by
  have hp := pre_eq i 5 G.pk5
  have h : KeyEntry ⟨i.toList, 0⟩ (stateAt i 5) (pre i 5).1 ([FrameLevel.seq 0].map
      (markPend (pre i 5).1.indents (pre i 5).1.pendingKeys)) ∨ KeyStayResidue (stateAt i 5) (pre i 5).1 :=
    keyEntryStay_of_frames0 (kq := []) (c := (pre i 5).2) hT L.f5 hp (fun h => absurd h L.col) L.dp L.lv
      (fun _ => ⟨L.dang, L.under⟩) (fun sp hc => LaterColonOk.of_peek hc
        (L4YAML.Proofs.StreamAccum.preprocess_some_peek hp) (show (pre i 5).2 ≠ ':' by rw [G.c5]; decide))
  rw [L.mark] at h
  refine h.resolve_right ?_
  rintro ⟨sp, sp', sp_l, hc, hc', hw, ⟨rfl, -⟩ | ⟨-, hsuf, sa, sb, hw1, -, htab, -⟩⟩
  · cases hw with
    | nil => exact L.cols (hc.col_eq.symm.trans hc'.col_eq)
    | cons _ _ _ h1 _ =>
      obtain ⟨ch, rest, he, hch, -⟩ := L4YAML.Proofs.ScalarProduction.sswhite_head h1
      have hn := L.nl
      rw [corr_eq F.p6.ascii L.inS hc] at he
      rw [show i.toList.drop (stateAt i 5).offset = ch :: rest from he] at hn
      simp only [List.head?_cons, Option.some.injEq] at hn
      subst hn
      exact absurd hch (by decide)
  · obtain ⟨pr, he, -⟩ := hc.input_prefix
    rw [L.inS] at he
    have h1 := (L4YAML.Proofs.SurfaceSpan.gstar_suffix
      (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) hw1).trans hsuf
    exact L.tab (he ▸ List.mem_append_right _ (h1.subset (List.mem_of_mem_head? (Option.mem_def.mpr htab))))

lemma land1 : Land in1 := by
  constructor <;> native_decide

/-- Input 1: `PropKey` at the open's park, off the frames at the park behind the previous line's
`&y` (state 5). -/
lemma in1_propKey7_of_frames5 : TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 5) →
    PropKey ⟨in1.toList, 0⟩ (stateAt in1 7) :=
  fun hT => propKey7_of_keyEntry cand1 run1 (keyEntry5_of_frames cand1 run1 land1 hT)

/-- Item 911's `stayProp_of_crossed` applies at the key's first property (5 to 6): it gives the
scanner's dangling node there, not the key's state. -/
lemma in1_crossed5 : danglingNodePos? (stateAt in1 6) ≠ none ∧ FinishedLast (stateAt in1 6) :=
  stayProp_of_crossed (s := (pre in1 5).1) (c := '&')
    (by have := disp cand1 run1 5 (by omega) (by omega) run1.pk5; rwa [run1.c5] at this) (.inl rfl)
    (by native_decide) ⟨12, by native_decide, by native_decide, by native_decide⟩ (by native_decide)
    (by native_decide) (by native_decide)

#print axioms in1_propColonKey7
#print axioms corr_eq
#print axioms disp
#print axioms propKey7_of_keyEntry
#print axioms run1
#print axioms keyEntry5_of_frames
#print axioms land1
#print axioms in1_propKey7_of_frames5
#print axioms in1_crossed5

end Tests.AdversarialInstantiation.P994
