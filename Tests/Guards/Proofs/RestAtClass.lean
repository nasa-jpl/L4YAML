/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tests.Guards.Proofs.TailPeel
import Tests.Guards.Proofs.ScalarReadBare
import Tests.Guards.Proofs.OwedHereInd
import Tests.Guards.Proofs.BlockBareWalk
import Tests.AdversarialInstantiation.PlainHeadRows

/-!
# `Rest` at a character class, stated once (trial; the originals stay)

The stem `rest` stands at four classes with one conclusion, `skipSep b = skipSep a`: `rest_pct`, `rest_bar`,
`rest_land` (`CP`), `rest_prop`.  The trial: one lemma parametric in the class `C`, the excluded production heads
an explicit hypothesis on `C`, and the copies re-derived from it.

## Predictions (written before the hypothesis was instantiated or anything compiled)

- P1 — the hypothesis on `C` is "no document marker stands where `C` holds" (`∀ q, Hd C q → ¬ SCForbidden q`):
  the two heads `Rest` can read are `...` and `---`.
- P2 — it holds at 8 of 9 classes: `Pct`, `BarP`, `CP`, `PropP`, `Q`, `IndP (ic d)`, opener (`[`, `{`), closer
  (`]`, `}`); it is FALSE at `PlainP`, witnesses `...` and `---`.
- P3 — the parametric lemma and its class-free core: 35 lines or fewer together; the four copies it reproduces
  sum to 135 lines.
- P4 — `rest_pct` and `rest_bar` are one-line corollaries with the originals' statements; so are `rest_prop` and
  `rest_land`, the last with its marker premise unused by the corollary... or used alone: `rest_land` does not
  need `Hd CP`.
- P5 — each class instance of the hypothesis costs 6 lines or fewer; all eight 45 lines or fewer.
- P6 — the `PlainP` instance costs 0 lines of class hypothesis: the class-free core takes the marker premise the
  plain leaf already carries; of the flip's 93 lines it replaces the `rest` share only, 10 lines or fewer.
- P7 — axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
- P8 — the whole file is under the 150-line stop.

## Predictions, scored (off the build of this file)

- P1 HELD.  P2 HELD: eight instances compile; `not_free_plain` refutes the ninth at `...`.
- P3 HELD: `MarkerFree`, `rest_free`, `rest_at` are 33 lines; the copies are 44, 31, 28 and 32.
- P4 HELD: the four `example`s; `rest_land`'s corollary does not use `Hd CP`, and neither does `rest_land`
  (its `suffixes_land` takes `_hq` unused): the `CP` copy already is the class-free proof.
- P5 HELD: 13 lines for eight classes, and `free_of_ne` (6).  P6 HELD: `rest_free` takes the marker premise.
- P7 HELD (`#guard_msgs` below).  P8 HELD.

Not shown here: `rest` has ONE conclusion at every class.  `node`, `indented` and `park` do not (`node_pct` ends
in comments, `node_bar` in `BarAt`, `node_land` in `Land`, `node_ind` in `IndAt`, `node_opens` in `Opens`), so
what is read at the class would have to be a parameter too.
-/

namespace L4YAML.Tests.Guards.RestAtClass
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.QuoteReadingAt (Q)
open Tests.AdversarialInstantiation.P1023H (PlainP)

/-- The hypothesis on a class: no document marker stands where it holds. -/
def MarkerFree (C : Char → List Char → Prop) : Prop := ∀ q, Hd C q → ¬ SCForbidden q

/-- The class-free core: the rest of the stream reads separations only, where they end at no document marker. -/
lemma rest_free {a b : SurfPos} {e : List Event} (h : Rest a b e) (hm : ¬ SCForbidden (skipSep a)) :
    skipSep b = skipSep a := by
  have suf : ∀ {x y : SurfPos} {e : List Event}, TStar TLDocumentSuffix x y e → ¬ SCForbidden (skipSep x) → y = x := by
    intro x y e h hx
    cases h with
    | nil => rfl
    | cons _ _ _ _ _ hs => exact (hx (follow_marker (suffix_hd hs).1 (suffix_hd hs).2)).elim
  cases h; rename_i a₁ e₁ e₂ hs ht
  obtain rfl := suf hs hm
  clear hs
  induction ht with
  | nil => rfl
  | cons s₁ s₂ s₃ _ _ hstep _ ih =>
    have h12 : skipSep s₂ = skipSep s₁ := by
      cases hstep with
      | left _ _ _ h =>
        cases h; rename_i hp _
        cases hp; rename_i hs _
        exact (hm (follow_marker (suffix_hd hs).1 (suffix_hd hs).2)).elim
      | right _ _ _ h =>
        cases h; rename_i x _ _ hc h
        cases h; rename_i y _ _ ho hs
        have hx : skipSep x = skipSep s₁ := (gstar_slComment_skip hc.1).symm
        cases ho with
        | none => rw [suf hs (hx ▸ hm), hx]
        | some _ _ _ he => exact (hm (hx ▸ follow_marker (explicit_hd he).1 (explicit_hd he).2)).elim
    rw [ih (h12 ▸ hm), h12]

/-- **`Rest` at a class**: stated once, the excluded heads a hypothesis on the class. -/
lemma rest_at {C : Char → List Char → Prop} (hC : MarkerFree C) {a b : SurfPos} {e : List Event} (h : Rest a b e)
    (hq : Hd C (skipSep a)) : skipSep b = skipSep a := rest_free h (hC _ hq)

/-! ## The hypothesis at each class -/

/-- A class that holds at neither `-` nor `.` is marker-free. -/
lemma free_of_ne {C : Char → List Char → Prop} (h : ∀ ch r, C ch r → ch ≠ '-' ∧ ch ≠ '.') : MarkerFree C := by
  rintro q ⟨ch, r, col, rfl, hc⟩ hm
  cases hm
  · exact (h _ _ hc).1 rfl
  · exact (h _ _ hc).2 rfl

/-- The flow openers and closers: classes no lemma on the tree stands at. -/
def Opener (ch : Char) (_ : List Char) : Prop := ch = '[' ∨ ch = '{'
def Closer (ch : Char) (_ : List Char) : Prop := ch = ']' ∨ ch = '}'

lemma free_pct : MarkerFree Pct := free_of_ne fun _ _ h => by subst h; decide
lemma free_bar : MarkerFree BarP := free_of_ne fun _ _ h => by rcases h with rfl | rfl <;> decide
lemma free_prop : MarkerFree PropP := free_of_ne fun _ _ h => by rcases h with rfl | rfl <;> decide
lemma free_q : MarkerFree Q := free_of_ne fun _ _ h => by rcases h with rfl | rfl <;> decide
lemma free_opener : MarkerFree Opener := free_of_ne fun _ _ h => by rcases h with rfl | rfl <;> decide
lemma free_closer : MarkerFree Closer := free_of_ne fun _ _ h => by rcases h with rfl | rfl <;> decide
lemma free_cp : MarkerFree CP := free_of_ne fun _ _ h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- `-` and `?` in front of a blank: the `-` of a marker has a `-` behind it. -/
lemma free_ind (d : Bool) : MarkerFree (IndP (ic d)) := by
  rintro q ⟨ch, r, col, rfl, hc, hb⟩ hm
  cases hm
  · simp [blankHead] at hb
  · cases d <;> simp [ic] at hc

/-- **The hypothesis is false at `PlainP`**: `...` starts a plain scalar's class and is a document marker. -/
lemma not_free_plain : ¬ MarkerFree PlainP := fun h =>
  h ⟨['.', '.', '.'], 0⟩ ⟨_, _, _, rfl, by simp [PlainP, FlowP, PropP, isNsChar, blankHead] <;> decide⟩ (.documentEnd [] trivial)

/-! ## The copies, re-derived with their statements -/

example : ∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd Pct (skipSep a) → skipSep b = skipSep a :=
  fun h hq => rest_at free_pct h hq
example : ∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd BarP (skipSep a) → skipSep b = skipSep a :=
  fun h hq => rest_at free_bar h hq
example : ∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd PropP (skipSep a) → skipSep b = skipSep a :=
  fun h hq => rest_at free_prop h hq
example : ∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd CP (skipSep a) → ¬ SCForbidden (skipSep a) →
    skipSep b = skipSep a := fun h _ hm => rest_free h hm

/-- The statements are the originals': each original is typed by the restatement's proposition. -/
example : (∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd Pct (skipSep a) → skipSep b = skipSep a) := @rest_pct
example : (∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd BarP (skipSep a) → skipSep b = skipSep a) :=
  @ScalarReadSkeleton.rest_bar
example : (∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd PropP (skipSep a) → skipSep b = skipSep a) :=
  @TailPeel.rest_prop
example : (∀ {a b : SurfPos} {e : List Event}, Rest a b e → Hd CP (skipSep a) → ¬ SCForbidden (skipSep a) →
    skipSep b = skipSep a) := @rest_land

/-- info: 'L4YAML.Tests.Guards.RestAtClass.rest_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_at

end L4YAML.Tests.Guards.RestAtClass
