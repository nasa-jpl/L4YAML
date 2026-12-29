import Tests.AdversarialInstantiation.OwedSideRows
import Tests.Guards.Proofs.PlainSidesCorrected
/-! Item 1022: what the columns `P1021R.lineB` and `P1021R.endB` say of `StaysOnLine` and `EndNoEntry`, the constants
of `PlainSidesCorrected`.  `staysOnLine_of_row`: the column gives the constant at the step, so a true column is the
constant and a false one refutes nothing (the constant has two hypotheses on the grammar's key the column does not
read).  `endNoEntry_row`: the constant gives the column, so a false column refutes the constant at that step and a
true one shows nothing of its grammar relation.  Stated before the two facts are proved. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Tests.Guards.PlainSidesCorrected
open Tests.AdversarialInstantiation.P1021R
namespace Tests.AdversarialInstantiation.P1022T
variable {i : String} {s s' p : ScannerState} {c : Char}

/-- no break among the characters -/
def NoBreak (m : List Char) : Prop := ∀ ch ∈ m, ch ≠ '\n' ∧ ch ≠ '\r'

lemma staysOnLine_of_row (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h : lineB p s' = true) :
    StaysOnLine i s s' := fun p' c' _ _ _ _ hp' _ _ _ => by
  rw [hp] at hp'; cases hp'; simpa [lineB] using h

lemma safe_noBreak {k : YamlContext} {ch : Char} (h : isNsPlainSafe k ch) : ch ≠ '\n' ∧ ch ≠ '\r' := by
  have h' : isNsChar ch := by cases k <;> first | exact h | exact h.1
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> exact h'.1 (by simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp])
lemma first_mid {k : YamlContext} {a b : SurfPos} (h : SNsPlainFirst k a b) :
    ∃ ch, a.chars = ch :: b.chars ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  cases h with
  | nonIndicator ch _ _ hs => exact ⟨ch, rfl, safe_noBreak hs⟩
  | dashSafe => exact ⟨'-', rfl, by decide⟩
  | colonSafe => exact ⟨':', rfl, by decide⟩
  | questionSafe => exact ⟨'?', rfl, by decide⟩
lemma char_mid {k : YamlContext} {a b : SurfPos} (h : SNsPlainChar k a b) :
    ∃ ch, a.chars = ch :: b.chars ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  cases h with
  | safe ch _ _ hs => exact ⟨ch, rfl, safe_noBreak hs⟩
  | colonSafe => exact ⟨':', rfl, by decide⟩
lemma whites_mid {a b : SurfPos} (h : GStar SSWhite a b) : ∃ m, a.chars = m ++ b.chars ∧ NoBreak m := by
  obtain ⟨ws, h1, h2, -⟩ := GStar_SSWhite_chars' h
  exact ⟨ws, h1, fun ch hc => by
    have := h2 ch hc
    constructor <;> rintro rfl <;> revert this <;> decide⟩
lemma entry_mid {k : YamlContext} {a b : SurfPos} (h : SNbNsPlainInLineEntry k a b) :
    ∃ m, a.chars = m ++ b.chars ∧ NoBreak m := by
  cases h with
  | mk _ _ hw hc =>
    obtain ⟨m, h1, h2⟩ := whites_mid hw
    obtain ⟨ch, h3, h4⟩ := char_mid hc
    exact ⟨m ++ [ch], by simp [h1, h3], fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact h2 x hx
      · obtain rfl := List.mem_singleton.1 hx; exact h4⟩
  | hash _ hl => cases hl; exact ⟨['#'], rfl, by simp [NoBreak]⟩
lemma entries_mid {k : YamlContext} {a b : SurfPos} (h : GStar (SNbNsPlainInLineEntry k) a b) :
    ∃ m, a.chars = m ++ b.chars ∧ NoBreak m := by
  induction h with
  | nil _ => exact ⟨[], rfl, fun _ hx => by cases hx⟩
  | cons _ _ _ hx _ ih =>
    obtain ⟨m, h3, h4⟩ := ih
    obtain ⟨m', h5, h6⟩ := entry_mid hx
    exact ⟨m' ++ m, by simp [h5, h3], fun x hx => (List.mem_append.1 hx).elim (h6 x) (h4 x)⟩
/-- a one-line plain reads at least one character and no break -/
lemma oneLine_mid {k : YamlContext} {a b : SurfPos} (h : SNsPlainOneLine k a b) :
    ∃ ch m, a.chars = ch :: m ++ b.chars ∧ NoBreak (ch :: m) := by
  cases h with
  | mk _ _ hf he =>
    obtain ⟨ch, h1, h2⟩ := first_mid hf
    obtain ⟨m, h3, h4⟩ := entries_mid he
    exact ⟨ch, m, by simp [h1, h3], fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2
      · exact h4 x hx⟩

/-- `EndNoEntry` gives its column: the stop is behind the content character, no break between -/
lemma endNoEntry_row (h : EndNoEntry i s s') : endB i s s' = true := by
  obtain ⟨g, h1, h2, -⟩ := h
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
/-- the witness's shape: a false column is `¬ EndNoEntry` at that step -/
lemma not_endNoEntry_of_row (h : endB i s s' = false) : ¬ EndNoEntry i s s' := fun hE => by
  simp [endNoEntry_row hE] at h
end Tests.AdversarialInstantiation.P1022T
