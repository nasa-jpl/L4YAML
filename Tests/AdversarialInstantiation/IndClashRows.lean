import Tests.AdversarialInstantiation.PlainLandingRows
/-! Item 1034: `ind_clash` restated on the indicator's follower, read at a `PlainP` head before any proof.  The
restatement (`IndClashF`) and the original at `PlainP` (`P1030.IndClashP`) are read on every position of 26 inputs,
at the indentations 0 to 3 and at every indicator, by Bool twins of their hypotheses tied both ways to the
constants (`clash_iff`, `orig_iff`); the original stays refuted at `-a` (`P1030.not_indClashP`). -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open Tests.AdversarialInstantiation.P1023H (PlainP hdB)
namespace Tests.AdversarialInstantiation.P1034

/-- **The restatement, at a `PlainP` head**: behind an indentation, a block indicator (`-`, `:`, `?` before a blank
or the end) and a plain scalar's first character do not start at the same place. -/
def IndClashF : Prop := ∀ (n : Nat) (d : Char) (a s₁ : SurfPos), SIndent n a s₁ → Hd (IndP d) s₁ →
  d = '-' ∨ d = ':' ∨ d = '?' → Hd PlainP (skipSep a) → False

/-! ## The twins and their ties -/

/-- the twin of `SIndent n q ·`: the position behind `n` spaces -/
def indB : Nat → SurfPos → Option SurfPos
  | 0, q => some q
  | n + 1, ⟨' ' :: r, col⟩ => indB n ⟨r, col + 1⟩
  | _ + 1, _ => none
lemma ind_iff {n : Nat} {a s₁ : SurfPos} : indB n a = some s₁ ↔ SIndent n a s₁ := by
  induction n generalizing a with
  | zero => exact ⟨fun h => by cases h; exact .zero _, fun h => by cases h; rfl⟩
  | succ n ih =>
    obtain ⟨cs, col⟩ := a
    constructor
    · intro h
      cases cs with
      | nil => simp [indB] at h
      | cons c r =>
        by_cases hc : c = ' '
        · subst hc; exact .succ _ _ _ _ (ih.1 h)
        · simp [indB, hc] at h
    · intro h
      cases h with | succ _ _ _ _ h => exact ih.2 h

/-- the twin of `Hd (IndP d)`: the indicator `d` before a blank or the end -/
def indPB (d : Char) (q : SurfPos) : Bool := match q.chars with | c :: r => c == d && blankHead r | [] => false
lemma indP_iff {d : Char} {q : SurfPos} : indPB d q = true ↔ Hd (IndP d) q := by
  obtain ⟨cs, col⟩ := q
  cases cs with
  | nil => exact ⟨fun h => by simp [indPB] at h, fun ⟨_, _, _, h, _⟩ => by cases h⟩
  | cons c r =>
    exact ⟨fun h => ⟨c, r, col, rfl, by simpa [indPB, IndP] using h⟩,
      fun ⟨_, _, _, h, hp⟩ => by cases h; simpa [indPB, IndP] using hp⟩

/-- the twin of `GLit d q ·`: the character `d`, whatever follows -/
def litB (d : Char) (q : SurfPos) : Bool := q.chars.head? == some d
lemma lit_iff {d : Char} {q : SurfPos} : litB d q = true ↔ ∃ s₂, GLit d q s₂ := by
  obtain ⟨cs, col⟩ := q
  cases cs with
  | nil => exact ⟨fun h => by simp [litB] at h, fun ⟨_, h⟩ => by cases h⟩
  | cons c r =>
    exact ⟨fun h => by obtain rfl : c = d := by simpa [litB] using h
                       exact ⟨_, .mk _ _⟩,
      fun ⟨_, h⟩ => by cases h; simp [litB]⟩

/-- the indicator side of the restatement: the indentation, then the indicator with its follower -/
def sideB (n : Nat) (d : Char) (a : SurfPos) : Bool := (indB n a).any (indPB d)
/-- the hypotheses of the restatement, together -/
def clashB (n : Nat) (d : Char) (a : SurfPos) : Bool := sideB n d a && hdB (skipSep a)
/-- the hypotheses of the original at `PlainP`, together -/
def origB (n : Nat) (d : Char) (a : SurfPos) : Bool := (indB n a).any (litB d) && hdB (skipSep a)

lemma side_iff {n : Nat} {d : Char} {a : SurfPos} : sideB n d a = true ↔ ∃ s₁, SIndent n a s₁ ∧ Hd (IndP d) s₁ := by
  simp only [sideB, Option.any_eq_true, ind_iff, indP_iff]
lemma clash_iff {n : Nat} {d : Char} {a : SurfPos} :
    clashB n d a = true ↔ ∃ s₁, SIndent n a s₁ ∧ Hd (IndP d) s₁ ∧ Hd PlainP (skipSep a) := by
  simp only [clashB, Bool.and_eq_true, side_iff, P1023T.hd_iff]
  exact ⟨fun ⟨⟨s, h₁, h₂⟩, h₃⟩ => ⟨s, h₁, h₂, h₃⟩, fun ⟨s, h₁, h₂, h₃⟩ => ⟨⟨s, h₁, h₂⟩, h₃⟩⟩
lemma orig_iff {n : Nat} {d : Char} {a : SurfPos} :
    origB n d a = true ↔ ∃ s₁ s₂, SIndent n a s₁ ∧ GLit d s₁ s₂ ∧ Hd PlainP (skipSep a) := by
  simp only [origB, Bool.and_eq_true, Option.any_eq_true, ind_iff, lit_iff, P1023T.hd_iff]
  exact ⟨fun ⟨⟨s, h₁, s₂, h₂⟩, h₃⟩ => ⟨s, s₂, h₁, h₂, h₃⟩, fun ⟨s, s₂, h₁, h₂, h₃⟩ => ⟨⟨s, h₁, s₂, h₂⟩, h₃⟩⟩

/-- **a `true` of the twin refutes the restatement** and a `false` is an instance where it holds: the twin is the
conjunction of the restatement's hypotheses at `(n, d, a)` -/
lemma not_indClashF_of {n : Nat} {d : Char} {a : SurfPos} (hd : d = '-' ∨ d = ':' ∨ d = '?')
    (h : clashB n d a = true) : ¬ IndClashF := fun H => by
  obtain ⟨s₁, hi, hp, hq⟩ := clash_iff.1 h
  exact H n d a s₁ hi hp hd hq
/-- **a `true` of the twin of the original refutes the original at `PlainP`** -/
lemma not_indClashP_of {n : Nat} {d : Char} {a : SurfPos} (hd : d = '-' ∨ d = ':')
    (h : origB n d a = true) : ¬ P1030.IndClashP := fun H => by
  obtain ⟨s₁, s₂, hi, hl, hq⟩ := orig_iff.1 h
  exact H n d a s₁ s₂ hi hl hd hq

/-! ## The grid -/

def directed : List String := ["-a", "- a", "-\n", "-", ":a", ": a", "?a", "? a", ".a", "- - a", "- -a", "a:\n  -b",
  "  -a", "  - a", "!t -a", "!t - a", "[-a]", "[- a]"]
def pairs : List String := [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"]
/-- every position of a text: each offset from the start to the end, at its column -/
def positions : List Char → Nat → List SurfPos
  | [], col => [⟨[], col⟩]
  | c :: r, col => ⟨c :: r, col⟩ :: positions r (if c = '\n' ∨ c = '\r' then 0 else col + 1)
def grid (l : List String) : List (List SurfPos) := l.map fun t => positions t.toList 0
def depths : List Nat := [0, 1, 2, 3]
/-- per input, the instances `(position, n, d)` at which the twin reads `true` -/
def count (f : Nat → Char → SurfPos → Bool) (ds : List Char) (l : List String) : List Nat :=
  (grid l).map fun ps => (ps.flatMap fun a => depths.flatMap fun n => ds.filter fun d => f n d a).length
def total (ds : List Char) (l : List String) : Nat := ((grid l).map (·.length)).sum * depths.length * ds.length
def heads (l : List String) : List Nat := (grid l).map fun ps => (ps.filter fun a => hdB (skipSep a)).length

def three : List Char := ['-', ':', '?']
def two : List Char := ['-', ':']

/-- the restatement holds at every instance of the grid: its hypotheses never meet (0 of 1,344) -/
def rowRestated : Bool := total three directed + total three pairs == 1344 &&
  (count clashB three directed ++ count clashB three pairs).all (· == 0)
/-- the indicator side alone holds at 23 instances, so the row is not read on an empty side -/
def rowSide : Bool := count sideB three directed == [0, 1, 1, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 3, 0, 2, 0, 1] &&
  count sideB three pairs == [1, 1, 0, 0, 0, 0, 3, 2]
/-- the head side alone holds at 59 of the 112 positions -/
def rowHeads : Bool := heads directed == [2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 3, 6, 4, 2, 4, 3, 4, 4] &&
  heads pairs == [0, 1, 3, 3, 1, 1, 2, 2]
/-- the original at `PlainP` is false at 16 of 896 instances, in 9 inputs -/
def rowOriginal : Bool := total two directed + total two pairs == 896 &&
  count origB two directed == [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 3, 3, 0, 2, 0, 1, 0] &&
  count origB two pairs == [0, 1, 0, 0, 0, 0, 0, 2]
#guard rowRestated
#guard rowSide
#guard rowHeads
#guard rowOriginal

/-- the original at `PlainP`, refuted through the tied twin at `-a` (item 1030's `not_indClashP` is the same witness
built by hand) -/
lemma not_indClashP_row : ¬ P1030.IndClashP := not_indClashP_of (n := 0) (d := '-') (a := ⟨['-', 'a'], 0⟩) (.inl rfl) (by decide)

/-! ## The restatement, proved (after the rows) -/

/-- **the restatement holds at `PlainP`, for every input**: `ind_flow_clash` read at the plain head -/
lemma indClashF : IndClashF := fun _ _ _ _ hi hl hd hq => ind_flow_clash hi hl hd (hq.mono fun _ _ h => h.1)

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``ind_iff, ``indP_iff, ``lit_iff, ``side_iff, ``clash_iff, ``orig_iff, ``not_indClashF_of,
      ``not_indClashP_of, ``not_indClashP_row, ``P1030.not_indClashP, ``indClashF, ``ind_flow_clash, ``ind_clash,
      ``tails_land, ``tails_key, ``L4YAML.Tests.Guards.QuoteReadingAt.indented_opens,
      ``L4YAML.Tests.Guards.QuoteReadingAt.blockIndented_opens] do
    unless (← Lean.collectAxioms n).all (std.contains ·) do
      throwError "item 1034: {n} depends on an axiom outside the standard three"
end Tests.AdversarialInstantiation.P1034
