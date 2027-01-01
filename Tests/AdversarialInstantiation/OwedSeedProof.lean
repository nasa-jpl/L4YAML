/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.AdversarialInstantiation.OwedSeedPrice
public meta import Tests.AdversarialInstantiation.OwedSeedPrice
public import L4YAML.Proofs.GrammarEquivalence.OwedSeedPrice

/-!
# Item 942 — `SeedSurf`, `SeedHead`, `SeedMark` by their exact texts, before the proof

Rows only.  `SeedSurf` and `SeedHead` are read by the bodies of the `Prop`s of `Tests/Guards/Proofs/OwedSeedPrice.lean`,
decided: `surfAt_iff` and `headAt_iff` say so.  `SeedMark` is read by the grammar mirror (`P940.goals`), which IS NOT PROVED
EQUAL TO ITS `Prop`; its `behindMark` is the goal's (`behindMark_eq`).
-/

set_option autoImplicit false

@[expose] public section

namespace Tests.AdversarialInstantiation.P942
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Tests.Guards
open L4YAML.Tests.Guards.OwedStatement (surf parkOf propsOf)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)

abbrev seed (i : String) : ScannerState := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed i
def surfAt (i : String) : Bool :=
  let a := surf i (seed i); let b := OwedSeedPrice.behindMark i.toList; decide (a.chars = b.chars ∧ a.col = b.col)
def headAt (i : String) : Bool :=
  decide (parkOf (seed i) = .streamStart ∧ propsOf (seed i) = [] ∧ levelsOf (seed i) = [] ∧ (seed i).flowLevel = 0)

lemma surfAt_iff : OwedSeedPrice.SeedSurf ↔ ∀ i, surfAt i = true := by
  have h (a b : SurfPos) : a = b ↔ a.chars = b.chars ∧ a.col = b.col := by cases a; cases b; simp
  simp only [OwedSeedPrice.SeedSurf, surfAt, h, decide_eq_true_iff]
lemma headAt_iff : OwedSeedPrice.SeedHead ↔ ∀ i, headAt i = true := by simp [OwedSeedPrice.SeedHead, headAt]
lemma behindMark_eq : P940.behindMark = OwedSeedPrice.behindMark := rfl

/-- What item 940's inputs lack: characters of two to four bytes and at the ends of the ranges, controls, the other
breaks, long runs, two and three marks. -/
def wide : List String :=
  ["\x00", "\x01a", "\x7f", "\u0085", "\u00a0a", "\u2028", "\u2029a", "\ufffe", "\ufffda", "\ud7ff", "\ue000", "😀", "😀: a", "é: ü", "漢\n- 字",
   "\r\ra", "\r\n\r\na", "\n\r", "\n\n\n\n\n\n\n\na", "                a", "\t\t\t\ta", "# é\n# 😀\n字", "%YAML 1.2\r\n---\r\na", "%É x\n---\na",
   "--- é", "...\r\n", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "[[[[[a]]]]]", "{{a: b}: c}", "- - - - a", "&é 字",
   "!é a", "\uFEFF\uFEFF\uFEFF", "\uFEFF\uFEFF\uFEFFa", "\uFEFF\uFEFF---", "\uFEFF\uFEFF%YAML 1.2\n---"]
def wides : List String := wide ++ wide.map ("\uFEFF" ++ ·)
def listed : List String := P940.named ++ P940.marked ++ P940.refused ++ P940.refusedMarked ++ wides

/-- item 940's rows, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P940.collect
  let state ← IO.mkRef ({ category := "P942" } : Tests.TestCollector)
  check state "P942 H `SeedSurf` and `SeedHead` by their own bodies at 350 listed inputs and item 940's ten sweeps: no refuter"
    (listed.length == 350 && listed.all (fun i => surfAt i && headAt i) && P940.swept (·.all fun i => surfAt i && headAt i))
  check state "P942 M `SeedMark` by the mirror on 36 more inputs, each also behind a mark: 44 prefixes behind a mark and 44 without one, no refuter"
    (P940.goals wides == { marked := 44, bare := 44, none := 60 })
  check state "P942 W `OwedSeed` on the same 72: 52 members, no refuter; `here` holds at two non-members, each behind two marks"
    (P940.tally wides == { members := 52, others := 20, offHere := 18, apart := 2 } && P940.twoMarks wides)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P942
