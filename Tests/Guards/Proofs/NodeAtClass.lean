/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tests.Guards.Proofs.RestAtClass

/-!
# `TBlockNode` at a character class, from one statement (trial; the originals stay)

The shape: `NodeAt C R`, a block node whose separations end at the class `C` is empty or reads `R`.

## Predictions (written after reading the six copies and `node_shape`, before anything here compiled)

- P1 — the library already holds the class-free statement, `node_shape`; the parametric lemma is its restatement
  with the property-led alternative closed by "`C` is no property": 12 lines or fewer.
- P2 — of the six conclusions, three are instances as written (`node_pct`, `node_land`, `node_opens`); `node_ind`
  and `node_peel` are instances only after their left disjunct is weakened (they drop `e = []`), and `node_peel`
  stands at `PropP`, where the hypothesis on `C` is false; `node_bar` is NOT an instance: it has no `n ≤ a.col`
  premise and its `BarAt` reads the scalar's stop, which `NodeShape` does not keep.
- P3 — `node_pct` from the parametric lemma: the lemma and the discharge together are no shorter than the copy
  (24 lines), because the copy already is `node_shape` and a discharge.
- P4 — `node_bar` with its exact proposition is not derivable from the parametric lemma.
- P5 — an `Opener` instance needs a discharge of the three `Body` alternatives, 6 lines or fewer, and keeps the
  flow node; a fresh copy would be the same lines plus the 4 of the `node_shape` split.
- P6 — axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Predictions, scored (off the build of this file)

- P1 HELD: `node_at` is 12 lines, `NodeAt` 3.  P2 HELD: three `example`s as written, two after weakening, `PropP`
  refuted for `node_at`, `node_bar` no instance (a comment: nothing to compile).
- P3 HELD: `pct_body` 19 and `node_pct'` 3 are the copy's 22 lines again; with `node_at` and `NodeAt`, 37 against 22.
  The parametric statement is NOT shorter: what a class pays is the discharge, and the discharge is the copy.
- P4 HELD.  P5 REFUTED: an `Opener` instance cannot close the mapping alternative (`[a]: b` is an implicit key);
  `Opener` is inside `CP` and reads `Land` through `node_land`, 3 lines, with no new copy.  P6 HELD.
-/

namespace L4YAML.Tests.Guards.NodeAtClass
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.QuoteReadingAt (Q Opens)

open L4YAML.Tests.Guards.RestAtClass (Opener)

/-- The shape: a block node whose separations end at `C` is empty, or reads `R`. -/
def NodeAt (C : Char → List Char → Prop) (R : Nat → YamlContext → SurfPos → SurfPos → List Event → Prop) : Prop :=
  ∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}, n ≤ a.col → TBlockNode n c a b e →
    Hd C (skipSep a) → (SSLComments a b ∧ e = []) ∨ R n c a b e

/-- **`TBlockNode` at a class**: `node_shape`, its property-led alternative closed by the class. -/
lemma node_at {C : Char → List Char → Prop} {R : Nat → YamlContext → SurfPos → SurfPos → List Event → Prop}
    (hprop : ∀ ch r, C ch r → ¬ PropP ch r)
    (hflow : ∀ {n : Nat} {c : YamlContext} {a b m₀ : SurfPos} {e : List Event}, Hd C (skipSep a) → n ≤ (skipSep a).col →
      TFlowNode n .flowOut (skipSep a) m₀ e → SSLComments m₀ b → R n c a b e)
    (hbody : ∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}, Hd C (skipSep a) →
      Body n c a.chars.length (skipSep a) b e → R n c a b e) : NodeAt C R := by
  intro n c a b e hn h hq
  rcases node_shape hn h with hc | ⟨hge, m₀, hf, hc⟩ | hb | ⟨-, P, e₁, e₂, hp, -⟩
  · exact .inl hc
  · exact .inr (hflow hq hge hf hc)
  · exact .inr (hbody hq hb)
  · exact (hq.clash (props_hd hp) fun _ _ p q => hprop _ _ p q).elim

/-! ## The six conclusions against the shape (each `example` takes the shape and returns the original's text) -/

example (h : NodeAt Pct fun _ _ _ _ _ => False) : ∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event},
    n ≤ a.col → TBlockNode n c a b e → Hd Pct (skipSep a) → SSLComments a b ∧ e = [] :=
  fun hn t hq => (h hn t hq).resolve_right id
example (h : NodeAt CP fun _ _ a b e => Land a b e) : ∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event},
    n ≤ a.col → TBlockNode n c a b e → Hd CP (skipSep a) → (SSLComments a b ∧ e = []) ∨ Land a b e :=
  fun hn t hq => h hn t hq
example (h : NodeAt Q fun n _ a _ _ => Opens n (skipSep a)) : ∀ {n : Nat} {c : YamlContext} {a b : SurfPos}
    {e : List Event}, n ≤ a.col → TBlockNode n c a b e → Hd Q (skipSep a) → (SSLComments a b ∧ e = []) ∨ Opens n (skipSep a) :=
  fun hn t hq => h hn t hq
/-- `node_ind`: an instance only after the left disjunct loses `e = []`. -/
example {d : Bool} (h : NodeAt (IndP (ic d)) fun n _ a b _ => IndAt d (skipSep a) b ∧ n ≤ (skipSep a).col + 1) :
    ∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}, n ≤ a.col → TBlockNode n c a b e →
      Hd (IndP (ic d)) (skipSep a) → SSLComments a b ∨ (IndAt d (skipSep a) b ∧ n ≤ (skipSep a).col + 1) :=
  fun hn t hq => (h hn t hq).imp (·.1) id
/-- `node_peel`: the shape fits after the same weakening, but `node_at` cannot supply it: `PropP` is a property. -/
example {x : SurfPos} (h : NodeAt PropP fun n c a m _ =>
      n ≤ (skipSep a).col ∧ ((HeadPeelBare.Behind a x ∧ ∃ e, TBlockNode n c x m e) ∨ ∃ e, KeyAt (skipSep a) m e)) :
    ∀ {n : Nat} {c : YamlContext} {a m : SurfPos} {ev : List Event}, n ≤ a.col → Hd PropP (skipSep a) →
      TBlockNode n c a m ev →
      SSLComments a m ∨ (n ≤ (skipSep a).col ∧ ((HeadPeelBare.Behind a x ∧ ∃ e, TBlockNode n c x m e) ∨ ∃ e, KeyAt (skipSep a) m e)) :=
  fun hn hq t => (h hn t hq).imp (·.1) id
example : ¬ ∀ ch r, PropP ch r → ¬ PropP ch r := fun h => h '&' [] (.inl rfl) (.inl rfl)
-- `node_bar` is no instance: it has no `n ≤ a.col`, and `BarAt` reads the scalar's stop, which `Body` does not keep.

/-- `Opener` is inside `CP`: the `[` and `{` arms read `Land`, an implicit key included (`[a]: b`). -/
example (h : NodeAt CP fun _ _ a b e => Land a b e) : NodeAt Opener fun _ _ a b e => Land a b e :=
  fun hn t hq => h hn t (hq.mono fun _ _ p => by
    rcases p with rfl | rfl <;> simp [CP, FlowP, PropP, isNsChar] <;> decide)

/-! ## `node_pct`, re-derived with its statement -/

/-- No scalar, sequence or mapping body at a `%`: the discharge `node_pct` holds inline. -/
lemma pct_body {n len : Nat} {c : YamlContext} {q b : SurfPos} {e : List Event} (hq : Hd Pct q)
    (hb : Body n c len q b e) : False := by
  rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, -, -, hi, he⟩ | ⟨k, s₂, -, -, hi, he⟩
  · exact hq.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> cases p
  · exact hq.clash (seq_head_at hi he) fun _ _ p q => by cases q.1; cases p
  · obtain ⟨m', ev', hent⟩ := map_entry_at hi he
    obtain ⟨ch, r, col, hx, rfl⟩ := hq
    rw [hx] at hent
    cases hent with
    | explicit _ _ _ _ _ _ _ _ _ hl => cases hl
    | explicitEmpty _ _ _ _ _ hl => cases hl
    | implicitKeyNode _ _ _ _ _ _ _ hk _ _ =>
      obtain ⟨_, hf, -⟩ := key_flowNode (n := 0) hk
      exact flowNode_pct hf ⟨_, _, _, rfl, rfl⟩
    | implicitKeyEmpty _ _ _ _ _ _ hk _ _ =>
      obtain ⟨_, hf, -⟩ := key_flowNode (n := 0) hk
      exact flowNode_pct hf ⟨_, _, _, rfl, rfl⟩
    | emptyKeyNode _ _ _ _ _ hl => cases hl
    | emptyKeyEmpty _ _ _ _ hl => cases hl

lemma node_pct' : NodeAt Pct fun _ _ _ _ _ => False :=
  node_at (fun _ _ p q => by rcases q with rfl | rfl <;> cases p) (fun hq _ hf _ => flowNode_pct hf hq)
    fun hq hb => pct_body hq hb

example : ∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}, n ≤ a.col → TBlockNode n c a b e →
    Hd Pct (skipSep a) → SSLComments a b ∧ e = [] := fun hn t hq => (node_pct' hn t hq).resolve_right id
example : (∀ {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}, n ≤ a.col → TBlockNode n c a b e →
    Hd Pct (skipSep a) → SSLComments a b ∧ e = []) := @node_pct

/-- info: 'L4YAML.Tests.Guards.NodeAtClass.node_pct'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms node_pct'

end L4YAML.Tests.Guards.NodeAtClass
