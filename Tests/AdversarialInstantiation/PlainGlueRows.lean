import Tests.AdversarialInstantiation.PlainGlueInputs
import Tests.AdversarialInstantiation.PlainArmConclusions
import Tests.Guards.Proofs.PlainKeyPieces
/-! Item 1050: what each column of `P1050.cols` says of the constant it reads, and the rows.  Read before anything
of the item is stated or proved.

* `AllowedPlain` (columns 1 to 3): the column IS the statement's conclusion, `p.simpleKeyAllowed = true`, at the
  step (`P1023T.allowed_iff`, both ways).
* `MarkerSide` (column 4): `P1023H.markB` is `SCForbidden`, both ways (`P1023T.mark_iff`).
* `KeyStop` (columns 5 to 8): ONE way each.  A false `stopB` is `¬ KeyStop` at the step (`keyStop_refuted`: every
  key the reader builds is the grammar's).  A true `noKey` is `KeyStop` at the step, asking nothing (`keyStop_of_noKey`).
  Where a `:` on the line asks and no built key refutes, the row says "not refuted" and no more: the converse is
  that the grammar reads no key but the reader's, which is the glue itself.

Nothing of the leaf is proved here. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainLoopFacts
open Tests.AdversarialInstantiation.P1021R (at_)
open Tests.AdversarialInstantiation.P1023R (AllowedPlain keyRests colonEndB blankB)
namespace Tests.AdversarialInstantiation.P1050
variable {i : String} {s s' p : ScannerState} {c : Char}

/-! ## `AllowedPlain` as stated is false -/

lemma not_allowed_of {s : ScannerState} (h : refutes s = true) : ¬ ∀ s s', AllowedPlain s s' := fun hA => by
  unfold refutes at h
  split at h
  · rename_i p c hpre
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨s', hat⟩ := P1023T.arm_iff.1 h.1
    simp [hA s s' p c hpre hat] at h
  · cases h

/-- **`AllowedPlain` with no hypothesis on the state is FALSE**: behind the tag of `!t a` the plain arm takes `a`
and no key is allowed. -/
example : ¬ ∀ s s', AllowedPlain s s' := not_allowed_of (s := P1051.stateAt "!t a" 1) (by native_decide)
/-- the same behind an anchor, and inside flow behind a `,` -/
example : ¬ ∀ s s', AllowedPlain s s' := not_allowed_of (s := P1051.stateAt "&x a" 1) (by native_decide)

/-! ## The saved-key supplier at the head `:`: none in the tree -/

/-- `content_allowed` asks `∀ r, PlainP c r`: at `:` no proof of it exists (`PlainP ':' []` is false). -/
example : ¬ ∀ r, PlainP ':' r := fun h => absurd (h []) (by decide)
/-- `content_allowed_ns` asks `c ≠ ':'`. -/
example : ¬ ((':' : Char) ≠ ':') := fun h => h rfl
/-- the head `:` is one `PlainP` admits, in front of a character that is no blank: the supplier that would stand
(`content_allowed_ns` with `Hd PlainP (skipSep (surf i s))` for `c ≠ ':'`) is asked something there. -/
example : PlainP ':' ['a'] := by decide

/-! ## `KeyStop` -/

lemma whites_blank {a b : SurfPos} (h : GStar SSWhite a b) : ∃ w, a.chars = w ++ b.chars ∧ ∀ x ∈ w, blankB x = true := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ hx => by cases hx⟩
  | cons _ _ _ hw _ ih =>
    obtain ⟨w, h1, h2⟩ := ih
    cases hw
    · exact ⟨' ' :: w, congrArg (' ' :: ·) h1, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact h2 x hx⟩
    · exact ⟨'\t' :: w, congrArg ('\t' :: ·) h1, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact h2 x hx⟩

lemma sep_blank {a b : SurfPos} (h : GOpt SSeparateInLine a b) :
    ∃ w, a.chars = w ++ b.chars ∧ ∀ x ∈ w, blankB x = true := by
  cases h
  · exact ⟨[], rfl, fun _ hx => by cases hx⟩
  · rename_i hs
    cases hs
    · rename_i hp
      cases hp
      rename_i h1 h2
      exact whites_blank (.cons _ _ _ h1 h2)
    · exact ⟨[], rfl, fun _ hx => by cases hx⟩

lemma colonEndB_eq (r : List Char) : colonEndB r = colonEnd r := rfl

/-- **THE REFUTER.**  A key the reader builds with a blank, a break or the end behind its `:`, the scanner's stop
not in front of that `:` blanks aside: `KeyStop` is false at the step. -/
lemma keyStop_refuted (h : stopB i s s' = false) : ¬ KeyStop i s s' := fun hK => by
  simp only [stopB, List.all_eq_false, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨r, hr, hce, hne⟩ := h
  obtain ⟨col, hkey⟩ := P1023T.implicitKey_of_mem hr
  have hg := hK _ _ r col hkey rfl (by rw [← colonEndB_eq]; exact hce)
  obtain ⟨w, h1, h2⟩ := sep_blank hg
  rw [h1, List.dropWhile_append_of_pos h2] at hne
  simp [List.dropWhile, blankB] at hne

lemma noKey_spec : ∀ (w : List Char) (r : List Char), noKey (w ++ ':' :: r) = true → NoBreak w → colonEnd r = false
  | [], r, h, _ => by
    simp only [List.nil_append, noKey, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [← colonEndB_eq]; exact h.1
  | x :: w, r, h, hn => by
    simp only [List.cons_append, noKey, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hx := hn x (by simp)
    rcases h.2 with (h3 | h3) | h3
    · exact absurd h3 hx.1
    · exact absurd h3 hx.2
    · exact noKey_spec w r h3 fun y hy => hn y (by simp [hy])

/-- **Where no `:` on the line asks, `KeyStop` holds**, asking nothing: the grammar's key reads no break. -/
lemma keyStop_of_noKey (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s')
    (h : noKey (at_ i s).chars = true) : KeyStop i s s' := fun u e r col hk hu hr => by
  obtain ⟨r0, hsk, -, -, -, hst, -⟩ := plain_at path hf hpre hat
  rw [hsk] at hk
  obtain ⟨-, h7, -⟩ := hat
  obtain ⟨w, hw, hn⟩ := key_mid hk hst ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.2.2.1, h7.2.2.2.2.2.2⟩
  have hc : (at_ i s).chars = w ++ ':' :: r := by show (skipSep (surf i s)).chars = _; rw [hsk, hu] at *; exact hw
  rw [hc] at h
  rw [noKey_spec w r h hn] at hr; cases hr

/-! ## The rows -/

/-- per family, per column `[asked, false]` at members' steps then at non-members' -/
def table : List (List (List Nat)) := inputs.map fun l => (row l).1

run_cmd Lean.logInfo m!"ITEM-1050-ROWS inputs {inputs.map (·.length)} distinct {all.length}; {names.zip (row all).1}; witnesses {names.zip (row all).2}"
run_cmd Lean.logInfo m!"ITEM-1050-COLON {colon.map fun i => (i, rd i)}"

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``not_allowed_of, ``whites_blank, ``sep_blank, ``keyStop_refuted, ``noKey_spec, ``keyStop_of_noKey].mapM fun n => do
    return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-1050-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
end Tests.AdversarialInstantiation.P1050
