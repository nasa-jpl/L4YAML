/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedLeafOrder

/-!
# `StartRest a`, split by the token in front (item 1000, PRICED)

`StartRest a` follows from two statements, generic in the content arm `a`: the stream's start is the one token in
front, or any other token `rewind` reads no width off stands last.  Neither is proved here; no leaf is paid.

**Rule 8.**  `i` is the input; `s`, `s'`, `p` are scanner states and `c` the character `p` stands at; `L₀`, `v`
project `s.tokens`.  No statement ranges over the scan's history.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartRestSplit
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)

/-- `StartRest a` where the stream's start is the one token in front. -/
def StartAtStream (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  (∃ v, s.tokens.toList = [v] ∧ v.val = .streamStart) → Field.start.Holds i s'

/-- `StartRest a` where the last token in front is not the stream's start alone. -/
def StartBehindNode (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  lastIs s (·.isNodeProperty) = false →
  (∀ L₀ v, s.tokens.toList = L₀ ++ [v] → OwedStart.indicator v.val = none ∧ (v.val = .streamStart → L₀ ≠ [])) →
  Field.start.Holds i s'

/-- **`StartRest a` from the two.** -/
lemma startRest_of_split {a : Arm} (hS : StartAtStream a) (hN : StartBehindNode a) : StartRest a := by
  intro i s s' p c m path hO h hpre ha hl hi
  by_cases hv : ∃ v, s.tokens.toList = [v] ∧ v.val = .streamStart
  · exact hS i s s' p c m path hO h hpre ha hv
  · exact hN i s s' p c m path hO h hpre ha hl fun L₀ v e =>
      ⟨hi L₀ v e, fun hs hn => hv ⟨v, by simpa [hn] using e, hs⟩⟩

/-- info: 'L4YAML.Tests.Guards.StartRestSplit.startRest_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms startRest_of_split

end L4YAML.Tests.Guards.StartRestSplit
