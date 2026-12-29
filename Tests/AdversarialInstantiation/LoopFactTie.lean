import Tests.AdversarialInstantiation.OwedSideRows
import Tests.Guards.Proofs.PlainLoopFacts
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
open L4YAML.Tests.Guards.PlainLoopFacts
namespace Tests.AdversarialInstantiation.P1022T
variable {i : String} {s s' p : ScannerState} {c : Char}

lemma staysOnLine_of_row (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h : lineB p s' = true) :
    StaysOnLine i s s' := fun p' c' _ _ _ _ hp' _ _ _ => by
  rw [hp] at hp'; cases hp'; simpa [lineB] using h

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
/-- `EndNoEntryR` gives its column where its two hypotheses are read true: the column `EndNoEntry on the kept line`
at a step with no structural step; a false reading there refutes `EndNoEntryR`, a true one shows nothing of its
grammar relation -/
lemma endNoEntryR_row (h : EndNoEntryR i s s') (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hs : structB p c = true) (hl : lineB p s' = true) : endB i s s' = true :=
  endNoEntry_row (h p c hp (by unfold structB at hs; split at hs <;> simp_all) (by simpa [lineB] using hl))
/-- the constant gives the repair, not the converse -/
lemma endNoEntryR_of (h : EndNoEntry i s s') : EndNoEntryR i s s' := fun _ _ _ _ _ => h
end Tests.AdversarialInstantiation.P1022T
