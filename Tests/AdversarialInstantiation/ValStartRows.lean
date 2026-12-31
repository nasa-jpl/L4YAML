import Tests.Guards.Proofs.PlainSidesCorrected
import Tests.AdversarialInstantiation.ValStartInputs
import Tests.Guards.Proofs.ValStartRight
import Tests.AdversarialInstantiation.PlainLeafReprice
/-! Item 1047: `PlainSidesCorrected.ValStartR` read before any proof, on the exact constant.  `ValStartR` is
`∀ r col, At r col` (`valStartR_iff`); a row is `At r col` compiled at every column right of 0 and at every suffix
`r` of a directed input, by cases on the constructors of the grammar and no lemma of the library.  The unrestricted
`PlainSides.ValStart` is read at column 0 of every line start (`At0`, `not_at0`).  Rows are readings: nothing here
proves `ValStartR`. -/
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
namespace Tests.AdversarialInstantiation.P1047

/-! ## The statement at one position, and its tie to the constant -/

/-- `ValStartR` at the text `r`, column `col + 1`. -/
def At (r : List Char) (col : Nat) : Prop := ∀ k y e, Val k ⟨r, col + 1⟩ y e → colonEnd r = true
/-- `ValStart` (unrestricted) at the text `r`, column 0. -/
def At0 (r : List Char) : Prop := ∀ k y e, Val k ⟨r, 0⟩ y e → colonEnd r = true

/-- **The tie**: the constant is its instances, both ways. -/
lemma valStartR_iff : ValStartR ↔ ∀ r col, At r col :=
  ⟨fun h r col k y e => h k r col y e, fun h k r col y e => h r col k y e⟩
/-- the unrestricted constant gives every instance at column 0 -/
lemma at0_of_valStart (h : ValStart) (r : List Char) : At0 r := fun k y e => h k r 0 y e

/-- `P` at every suffix of a text, the empty one included. -/
def Suf (P : List Char → Prop) : List Char → Prop
  | [] => P []
  | c :: r => P (c :: r) ∧ Suf P r
/-- `P` at every suffix of every text. -/
def All (P : List Char → Prop) : List (List Char) → Prop
  | [] => True
  | l :: ls => Suf P l ∧ All P ls

/-- the twin of the conclusion is the conclusion -/
lemma endB_eq : endB = colonEnd := rfl

/-! ## The rows right of column 0 -/

/-- no in-line separation right of column 0 at a character that is no blank -/
macro "k_sil " h:ident : tactic =>
  `(tactic| (cases $h:ident with
    | whites => have hp : GPlus SSWhite _ _ := ‹_›; cases hp; have hw : SSWhite _ _ := ‹_›; cases hw))
/-- no end of a comment at a character that is no break -/
macro "k_bc " h:ident : tactic => `(tactic| (cases $h:ident; have hb : SBBreak _ _ := ‹_›; cases hb))
macro "k_ssb " h:ident : tactic =>
  `(tactic| (cases $h:ident with
    | withSep => have hs : SSeparateInLine _ _ := ‹_›; k_sil hs
    | noSep => have hb : SBComment _ _ := ‹_›; k_bc hb))
macro "k_slc " h:ident : tactic =>
  `(tactic| (cases $h:ident with | withComment => have hs : SSBComment _ _ := ‹_›; k_ssb hs))
macro "k_sep " h:ident : tactic =>
  `(tactic| (cases $h:ident with
    | commented => have hc : SSLComments _ _ := ‹_›; k_slc hc
    | inline => have hs : SSeparateInLine _ _ := ‹_›; k_sil hs))
macro "k_opt " ho:ident hc:ident : tactic =>
  `(tactic| (cases $ho:ident with
    | none => k_slc $hc
    | some => have h : TSeq _ _ _ _ _ := ‹_›; cases h; have hl : Lift _ _ _ _ := ‹_›; have hq := hl.1; k_sep hq))
/-- **One row**: at a blank, a break or the end the instance holds by its conclusion; elsewhere no `Val` is read,
by cases on the six arms of `TBlockNode` and on the comments alternative. -/
macro "row" : tactic =>
  `(tactic| first
    | trivial
    | exact fun _ _ _ _ _ => rfl
    | (intro col k y e h
       exfalso
       cases h with
       | left _ _ _ hn =>
         cases hn with
         | blockLiteral => have hsep : SSeparate _ _ _ _ := ‹_›; k_sep hsep
         | blockFolded => have hsep : SSeparate _ _ _ _ := ‹_›; k_sep hsep
         | blockSeq => have hc : SSLComments _ _ := ‹_›; have ho : TOpt _ _ _ _ := ‹_›; k_opt ho hc
         | blockMap => have hc : SSLComments _ _ := ‹_›; have ho : TOpt _ _ _ _ := ‹_›; k_opt ho hc
         | flowInBlock => have hsep : SSeparate _ _ _ _ := ‹_›; k_sep hsep
         | emptyNode => have hc : SSLComments _ _ := ‹_›; k_slc hc
       | right _ _ _ hl => have hq := hl.1; k_slc hq))

/-- the rows of one input: every suffix, every column right of 0 -/
macro "rows_of" : tactic =>
  `(tactic| (simp only [inputs, List.getD_cons_zero, List.getD_cons_succ, Suf]
             repeat' apply And.intro
             all_goals row))
/-- `ValStartR` at every suffix of a text, at every column right of 0 -/
abbrev R (l : List Char) : Prop := Suf (fun r => ∀ col, At r col) l

lemma r00 : R (inputs.getD 0 []) := by rows_of
lemma r01 : R (inputs.getD 1 []) := by rows_of
lemma r02 : R (inputs.getD 2 []) := by rows_of
lemma r03 : R (inputs.getD 3 []) := by rows_of
lemma r04 : R (inputs.getD 4 []) := by rows_of
lemma r05 : R (inputs.getD 5 []) := by rows_of
lemma r06 : R (inputs.getD 6 []) := by rows_of
lemma r07 : R (inputs.getD 7 []) := by rows_of
lemma r08 : R (inputs.getD 8 []) := by rows_of
lemma r09 : R (inputs.getD 9 []) := by rows_of
lemma r10 : R (inputs.getD 10 []) := by rows_of
lemma r11 : R (inputs.getD 11 []) := by rows_of
lemma r12 : R (inputs.getD 12 []) := by rows_of
lemma r13 : R (inputs.getD 13 []) := by rows_of
lemma r14 : R (inputs.getD 14 []) := by rows_of
lemma r15 : R (inputs.getD 15 []) := by rows_of
lemma r16 : R (inputs.getD 16 []) := by rows_of
lemma r17 : R (inputs.getD 17 []) := by rows_of
lemma r18 : R (inputs.getD 18 []) := by rows_of
lemma r19 : R (inputs.getD 19 []) := by rows_of
lemma r20 : R (inputs.getD 20 []) := by rows_of
lemma r21 : R (inputs.getD 21 []) := by rows_of
lemma r22 : R (inputs.getD 22 []) := by rows_of
lemma r23 : R (inputs.getD 23 []) := by rows_of
lemma r24 : R (inputs.getD 24 []) := by rows_of
lemma r25 : R (inputs.getD 25 []) := by rows_of
lemma r26 : R (inputs.getD 26 []) := by rows_of
lemma r27 : R (inputs.getD 27 []) := by rows_of
lemma r28 : R (inputs.getD 28 []) := by rows_of
lemma r29 : R (inputs.getD 29 []) := by rows_of
lemma r30 : R (inputs.getD 30 []) := by rows_of
lemma r31 : R (inputs.getD 31 []) := by rows_of
lemma r32 : R (inputs.getD 32 []) := by rows_of
lemma r33 : R (inputs.getD 33 []) := by rows_of
lemma r34 : R (inputs.getD 34 []) := by rows_of
lemma r35 : R (inputs.getD 35 []) := by rows_of
lemma r36 : R (inputs.getD 36 []) := by rows_of
lemma r37 : R (inputs.getD 37 []) := by rows_of
lemma r38 : R (inputs.getD 38 []) := by rows_of
lemma r39 : R (inputs.getD 39 []) := by rows_of
lemma r40 : R (inputs.getD 40 []) := by rows_of

/-- **`ValStartR` on the directed inputs**: at every suffix of each, at every column right of 0. -/
lemma rows : All (fun r => ∀ col, At r col) inputs :=
  ⟨r00, r01, r02, r03, r04, r05, r06, r07, r08, r09, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, trivial⟩

/-! ## Column 0: the unrestricted statement -/

/-- **`ValStart` at column 0 is false wherever its conclusion is**: the start of a line is a separation, so the
comments alternative of `Val` reads nothing there (item 1019's `not_valStart`, at any text). -/
lemma not_at0 {r : List Char} (hr : colonEnd r = false) : ¬ At0 r := fun h => by
  have := h 0 ⟨r, 0⟩ [] (.right _ _ _ ⟨.startOfLine _ _ (.nil _), rfl⟩)
  simp [hr] at this
/-- at a blank, a break or the end it holds by its conclusion -/
lemma at0_of {r : List Char} (hr : colonEnd r = true) : At0 r := fun _ _ _ _ => hr

/-- `ValStart` refuted at the first input's column 0, and with it the constant -/
example : ¬ At0 ['a', ':', ' ', 'b'] := not_at0 rfl
example : ¬ ValStart := fun h => not_at0 (r := ['a', ':', ' ', 'b']) rfl (at0_of_valStart h _)

#guard (inputs.length, rowCount, col0Count) == (41, (299, 176), (57, 47))

/-! ## The hypothesis paid at two users, the users unchanged -/

open L4YAML.Tests.Guards.ValStartRight (valStartR) in
/-- the bare walk of the plain arm: `BareSides` is what is left (`MarkerSide` by item 1033, `ValStartR` by this item) -/
lemma walk_bare_plain_right (h : L4YAML.Tests.Guards.PlainKeyPieces.BareSides) :
    L4YAML.Tests.Guards.NodeWalkPrice.WalkM .bare .plain := P1033.walk_bare_plain h valStartR
open L4YAML.Tests.Guards.ValStartRight (valStartR) in
/-- item 1035's `colonVal_clash` at `PlainP`, with no hypothesis -/
lemma colonVal_clashP {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e)
    (hq : Hd P1023H.PlainP (skipSep a)) : False :=
  P1035.colonVal_clashP valStartR h hq

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let ns := [``valStartR_iff, ``at0_of_valStart, ``endB_eq, ``rows, ``not_at0, ``at0_of, ``walk_bare_plain_right,
    ``colonVal_clashP, ``L4YAML.Tests.Guards.ValStartRight.valStartR]
  let l ← ns.mapM fun n => do return (n, (← Lean.collectAxioms n).toList.filter (!std.contains ·))
  -- `walk_bare_plain_right` inherits the `native_decide` sites of item 1033's `walk_bare_plain`, and adds none
  let was := (← Lean.collectAxioms ``P1033.walk_bare_plain).toList.filter (!std.contains ·)
  Lean.logInfo m!"ITEM-1047-AXIOMS {l.map fun (_, ax) => ax.length} inherited {was.length}: {was}"
  unless l.all (fun (n, ax) => if n == ``walk_bare_plain_right then ax.all was.contains && ax.length == 29 else ax.isEmpty) do
    throwError "item 1047: a declaration depends on an axiom outside the standard three that it did not inherit"

end Tests.AdversarialInstantiation.P1047
