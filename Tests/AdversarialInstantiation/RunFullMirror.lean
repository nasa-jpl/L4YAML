module

public import Tests.AdversarialInstantiation.AheadRestCheck
import all Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck
public import Tests.AdversarialInstantiation.OpenSidesPrice
public meta import Tests.AdversarialInstantiation.OpenSidesPrice

/-!
# Item 1043 — the run's mirror read `PropFull` where the statement reads `PropRunFull`

Item 1010 narrowed `PropRunOwed` to `PropRunFull` (the last two tokens); `P287.propRunClearB` kept
deciding it by `fullB` (`PropFull`, placeholders skipped), so behind a property across a break the walk
asked sides the statement does not.  The mirror is corrected where it lives (`P287.runFullB`,
`P287.runFull_iff`); here: the proposition at one witness, and the population that separated the two.
Searches on Boolean mirrors, not proofs; nothing here is a payer.
-/


namespace Tests.AdversarialInstantiation.P1043
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open P961 (stateAt pre stepOk preOk flowNo blockNone noMarker step_eq pre_eq pre_inj prefix_of content_step
  runB runB_of_full sameB drop_of_prefix gstar_suffix)

/-! ### The proposition at one witness -/

public def w1 : String := "a: &y\n&x !t [a]: b"
public def w2 : String := "- &y\n  &x !t [a]: b"

/-- The decidable facts of the steps `s3 → s4` (`&x`), `s4 → s5` (`!t`), `s5 → s6` (`[`). -/
structure Facts (i : String) (n : Nat) : Prop where
  ok : ∀ k, k < n + 3 → stepOk i k = true
  pk : ∀ k, k < n + 3 → preOk i k = true
  fl : ∀ k, k < n + 2 → flowNo i k = true
  nm : ∀ k, k < n + 3 → noMarker i k = true
  b3 : blockNone i n = true
  b4 : blockNone i (n + 1) = true
  c3 : (pre i n).2 = '&' ∨ (pre i n).2 = '!'
  c4 : (pre i (n + 1)).2 = '&' ∨ (pre i (n + 1)).2 = '!'
  f3 : (stateAt i n).flowLevel = 0
  f4 : (stateAt i (n + 1)).flowLevel = 0
  f5 : (stateAt i (n + 2)).flowLevel = 0
  f6 : 1 ≤ (stateAt i (n + 3)).flowLevel
  -- the first property of the key: its step is not `KeyOwed`
  line4 : (stateAt i (n + 1)).line = (pre i n).1.line
  in3 : (stateAt i n).input = i
  inp3 : (pre i n).1.input = i
  ascii : i.toList.all (fun c => c.utf8Size == 1) = true
  notab : i.toList.contains '\t' = false
  ne3 : i.toList.drop (stateAt i n).offset ≠ i.toList.drop (pre i n).1.offset
  head3 : (i.toList.drop (stateAt i n).offset).head? = some '\n'
  -- the second: `PropRunOwed` is refuted
  line4' : ¬ (stateAt i (n + 1)).line < (pre i (n + 1)).1.line
  col4 : (stateAt i (n + 1)).col ≠ 0
  off4 : (pre i (n + 1)).1.offset ≠ (stateAt i (n + 1)).offset
  run4 : runB (stateAt i (n + 1)).tokens.toList = false
  same4 : sameB (stateAt i (n + 1)) (pre i (n + 1)).2 = false
  -- the open: `PropOpenOwed` is refuted, no directive
  dir5 : (stateAt i (n + 2)).directivesPresent = false
  line5' : ¬ (stateAt i (n + 2)).line < (pre i (n + 2)).1.line
  col5 : (stateAt i (n + 2)).col ≠ 0
  off5 : (pre i (n + 2)).1.offset ≠ (stateAt i (n + 2)).offset
  kline5 : (stateAt i (n + 2)).simpleKey.pos.line = (pre i (n + 2)).1.line
  -- what the mirror read: the open unsaved off the value's line, the three properties behind it
  ska5 : (pre i (n + 2)).1.simpleKeyAllowed = false
  ivl5 : (pre i (n + 2)).1.implicitValueLine ≠ some (pre i (n + 2)).1.line
  props : ((stateAt i (n + 2)).tokens.toList.filter (·.val.isNodeProperty)).length = 3

lemma facts1 : Facts w1 3 := by constructor <;> native_decide
lemma facts2 : Facts w2 2 := by constructor <;> native_decide

/-- How the first property's landing clears `KeyOwed`. -/
structure AtMap (i : String) (n : Nat) : Prop where
  lv3 : levelsOf (pre i n).1 = [FrameLevel.map 0]
  col3 : (pre i n).1.col = 0
lemma atMap1 : AtMap w1 3 := by constructor <;> native_decide

section
variable {i : String} {n : Nat} (F : Facts i n)
include F

lemma notWhiteRun3 : ¬ KeyWhiteRun (stateAt i n) (pre i n).1 := by
  rintro ⟨sa, sb, sl, hc, hc', hg, h⟩
  obtain ⟨pr, he, hb⟩ := hc.input_prefix
  rw [F.in3] at he
  obtain ⟨pr', he', hb'⟩ := hc'.input_prefix
  rw [F.inp3] at he'
  have h1 := drop_of_prefix F.ascii he hb
  have h2 := drop_of_prefix F.ascii he' hb'
  rcases h with ⟨rfl, -⟩ | ⟨-, hsuf, sa', sb', hg1, hw, hhead, -⟩
  · cases hg with
    | nil => exact F.ne3 (by rw [← h1, ← h2])
    | cons _ m _ hw _ =>
      have := F.head3
      rw [← h1] at this
      cases hw <;> simp at this
  · have hm : '\t' ∈ sa'.chars := by
      cases hx : sa'.chars with
      | nil => rw [hx] at hhead; cases hhead
      | cons x xs => rw [hx] at hhead; simp at hhead; simp [hhead]
    have h3 : '\t' ∈ i.toList := by
      have := ((gstar_suffix hg1).trans hsuf).subset hm
      rw [he]; exact List.mem_append_right _ this
    have := F.notab
    simp at this
    exact this h3

lemma notRunOwed4 : ¬ PropRunOwed (stateAt i (n + 1)) (pre i (n + 1)).1 (pre i (n + 1)).2 := by
  rintro (h | h | h | h | ⟨hc, t, ht, ha⟩ | ⟨hc, t, ht, ha⟩)
  · exact F.line4' h
  · exact F.col4 h
  · exact F.off4 h
  · have := F.run4; rw [runB_of_full h] at this; cases this
  · have := F.same4; simp [sameB, ht, hc, ha] at this
  · have := F.same4; simp [sameB, ht, hc, ha] at this

lemma notOpenOwed5 : ¬ PropOpenOwed (stateAt i (n + 2)) (pre i (n + 2)).1 := by
  rintro (h | h | h | h)
  · exact F.line5' h
  · exact F.col5 h
  · exact F.off5 h
  · exact h F.kline5

/-- **The open is not owed where the run behind it is clear**: the mirror's row is not the side's. -/
lemma notOwed5 (hc : PropStepClear i (stateAt i (n + 1))) : ¬ KeyOpenOwed i (stateAt i (n + 2)) (pre i (n + 2)).1 := by
  rintro (h | ⟨-, h⟩)
  · rw [F.dir5] at h; cases h
  · exact notOpenOwed5 F (h (.more hc (prefix_of i (n + 1) fun k hk => F.ok k (by omega)) (step_eq i (n + 1) (F.ok (n + 1) (by omega)))
      F.f4 (pre_eq i (n + 1) (F.pk (n + 1) (by omega)))
      (content_step i (n + 1) (F.ok (n + 1) (by omega)) (F.pk (n + 1) (by omega)) (F.fl (n + 1) (by omega)) F.b4 (F.nm (n + 1) (by omega))
        (by rcases F.c4 with h | h <;> rw [h] <;> decide)) F.c4 (notRunOwed4 F)))

/-- The first property of the key lands at a mapping level's column across a break: not `KeyOwed`. -/
lemma notKeyOwed3 (M : AtMap i n) :
    ¬ KeyOwed ⟨i.toList, 0⟩ (stateAt i n) (pre i n).1 (stateAt i (n + 1)) (pre i n).2 := by
  have hc : (pre i n).2 ≠ '|' ∧ (pre i n).2 ≠ '>' := by
    rcases F.c3 with h | h <;> rw [h] <;> decide
  rintro (h | h | ⟨-, h | ⟨-, (⟨-, h⟩ | ⟨h, -⟩ | ⟨⟨ks, h⟩, -⟩)⟩⟩)
  · exact hc.1 h
  · exact hc.2 h
  · exact h F.line4
  · exact notWhiteRun3 F h
  · exact h ⟨[], by rw [M.lv3, M.col3]⟩
  · rw [M.lv3] at h
    injection h with h _
    injection h with _ h; cases h

/-- How the first property's landing clears `KeyOwed` under a sequence level: right of it, behind a
property the scanner does not read as dangling. -/
structure AtSeq (i : String) (n : Nat) : Prop where
  lv : (levelsOf (pre i n).1).length = 1
  top : (levelsOf (pre i n).1).head? ≠ some (FrameLevel.map (pre i n).1.col)
  ind : ¬ ((pre i n).1.col : Int) ≤ (pre i n).1.currentIndent
  col : (stateAt i n).col ≠ 0
  dang : danglingNodePos? (stateAt i n) = none
  last : ((stateAt i n).tokens.back?.map fun t =>
    t.val.isNodeBody || t.val == .flowSequenceEnd || t.val == .flowMappingEnd) = some false

lemma notKeyOwed3' (S : AtSeq i n) :
    ¬ KeyOwed ⟨i.toList, 0⟩ (stateAt i n) (pre i n).1 (stateAt i (n + 1)) (pre i n).2 := by
  have hc : (pre i n).2 ≠ '|' ∧ (pre i n).2 ≠ '>' := by
    rcases F.c3 with h | h <;> rw [h] <;> decide
  have hm : ¬ ∃ ks, levelsOf (pre i n).1 = FrameLevel.map (pre i n).1.col :: ks := by
    rintro ⟨ks, h⟩; exact S.top (by rw [h]; rfl)
  rintro (h | h | ⟨-, h | ⟨-, (⟨h, -⟩ | ⟨-, -, (h | h)⟩ | ⟨⟨ks, h⟩, -⟩)⟩⟩)
  · exact hc.1 h
  · exact hc.2 h
  · exact h F.line4
  · exact hm h
  · rcases h with ⟨_, _, -, -, -, -, (⟨t, ht, hv⟩ | ⟨-, hd, -⟩)⟩ | ⟨sp, hcr, h0, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · have := S.last
      rw [ht] at this
      rcases hv with hv | hv | hv <;> simp [hv] at this
    · exact hd S.dang
    · exact S.col (by rw [← hcr.col_eq]; exact h0)
    · exact notWhiteRun3 F h
    · exact hm h
  · exact S.ind h
  · have := S.lv; rw [h] at this; simp at this

lemma clear4' (S : AtSeq i n) : PropStepClear i (stateAt i (n + 1)) :=
  .first (prefix_of i n fun k hk => F.ok k (by omega)) (step_eq i n (F.ok n (by omega))) F.f3
    (pre_eq i n (F.pk n (by omega)))
    (content_step i n (F.ok n (by omega)) (F.pk n (by omega)) (F.fl n (by omega)) F.b3 (F.nm n (by omega))
      (by rcases F.c3 with h | h <;> rw [h] <;> decide)) F.c3 (notKeyOwed3' F S)

lemma clear4 (M : AtMap i n) : PropStepClear i (stateAt i (n + 1)) :=
  .first (prefix_of i n fun k hk => F.ok k (by omega)) (step_eq i n (F.ok n (by omega))) F.f3
    (pre_eq i n (F.pk n (by omega)))
    (content_step i n (F.ok n (by omega)) (F.pk n (by omega)) (F.fl n (by omega)) F.b3 (F.nm n (by omega))
      (by rcases F.c3 with h | h <;> rw [h] <;> decide)) F.c3 (notKeyOwed3 F M)
end

/-- **`a: &y⏎&x !t [a]: b`: the open of `[a]` is not owed** — the run `&x !t` is clear (`PropRunFull` is
false behind `&y`'s reservations) and the key is saved on the open's line. -/
lemma w1_notOwed : ¬ KeyOpenOwed w1 (stateAt w1 5) (pre w1 5).1 := notOwed5 facts1 (clear4 facts1 atMap1)
lemma atSeq2 : AtSeq w2 2 := by constructor <;> native_decide
/-- **`- &y⏎  &x !t [a]: b`: the open of `[a]` is not owed** — the same run under a sequence level. -/
lemma w2_notOwed : ¬ KeyOpenOwed w2 (stateAt w2 4) (pre w2 4).1 := notOwed5 facts2 (clear4' facts2 atSeq2)

/-! ### The population that separated the mirrors -/

/-- The mirror before item 1043: the run decided by `fullB` (`PropFull`).  Kept only to pin the
divergence; it over-asks, and no later item may read a side through it. -/
public def staleRunB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) =>
    (c == '&' || c == '!') && P287.contentArmB s c && !decide (s.line < p.line) && s.col != 0 &&
      p.offset != s.offset && !P287.fullB s && !(c == '&' && P287.anchorLastB s) &&
      !(c == '!' && P287.tagLastB s)
  | _ => false

/-- 49 heads × 20 property runs × 2 flow keys × 5 tails: a flow key behind a property run, the run
behind every landing the heads leave (a property across a break among them). -/
public def aim : List String :=
  ["", "- ", "? ", "a: b\n", "a:\n  ", "a:\n- ", "- a\n- ", "- - ", "- ? ", "? - ", "--- ", "---\n", "...\n", "a\n...\n", "[a]\n", "\"a\"\n", "\"a\" ", "[a] ", "*a ", "a ", "- a\n  ", "- a: b\n  ", "a:\n  b: c\n  ", "a:\n  - b\n  ", "? a\n: ", "? a\n:\n  ", "- &y\n", "- &y\n  ", "- !u\n", "a: &y\n", "a: &y\n  ", "a:\n  - &y\n  ", "a:\n- &y\n", "- - &y\n  ", "- a: &y\n  ", "&y\n", "&y !u\n", "# c\n", " ", "\n", "- # c\n  ", "-\n  ", "-\n", "a: # c\n  ", "- b: &y\n  ", "- &y\n\n", "- &y # c\n", "- |\n a\n", "\ufeff"].flatMap fun h =>
  ["&x ", "!t ", "&x !t ", "!t &x ", "&x", "!t", "&x !t", "&x &z ", "!t !u ", "&x !t &z ", "&x  ", "&x !<t> ", "! ", "&x ! ", "!!t ", "&x\n", "&x !t\n", "&x # c\n", "&x\n ", "&x\n  "].flatMap fun p =>
  ["[a]", "{a: b}"].flatMap fun k => [": b", ":", " : b", "", ":\n  b"].map fun t => h ++ p ++ k ++ t

/-- Per side: the inputs with a stop, accepted and refused. -/
def stopsOn (rc : ScannerState → Bool) (rs : List String) : List (String × Nat × Nat) :=
  P957.sides.map fun s =>
    let st := rs.filter fun r => (P957.arms r rc).any fun l => P957.isStop l && P957.sideOf l == s
    (s, (st.filter (P869.cls · == 0)).length, (st.filter (P869.cls · != 0)).length)

#guard (aim.length, (aim.filter (P869.cls · == 0)).length) == (9800, 3273)
#guard stopsOn P287.propRunClearB aim == P957.sides.map fun s => (s, 0, 0)
#guard (stopsOn staleRunB aim).filter (fun e => e.2 != (0, 0)) == [("closeKeyRest", 224, 32)]
-- The two mirrors disagree at the witnesses: three properties, the first across a break.
#guard [w1, w2].map (fun r => ((P957.arms r staleRunB).any P957.isStop, (P957.arms r).any P957.isStop)) ==
  [(true, false), (true, false)]

-- `UnsavedOnLine`'s rows (item 1036's `uRows`) on `aim`, through the corrected mirror.
#guard P1036.uHist aim ==
  [("possible=true keyOnLine=true propLast=true | marker", 18, 72),
   ("possible=true keyOnLine=true propLast=true | NEITHER", 0, 810)]

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``w1_notOwed, ``w2_notOwed, ``P287.runFull_iff, ``P287.propRunClear_sound].mapM fun n => do
    return (n, (← Lean.collectAxioms n).toList)
  let other := fun (ax : List Lean.Name) => ax.filter fun a => !std.contains a && (a.toString.splitOn "_native").length == 1
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, other ax)}"
  unless l.all (fun (_, ax) => (other ax).isEmpty) do
    throwError "item 1043: an axiom outside the standard three and `native_decide`"

end Tests.AdversarialInstantiation.P1043
