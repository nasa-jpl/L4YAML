module

public import Tests.AdversarialInstantiation.TokenSurfSample
import all Tests.AdversarialInstantiation.TokenSurfSample
import all Tests.AdversarialInstantiation.SlotTokenRows
public meta import Tests.AdversarialInstantiation.TokenSurfSample

/-!
# Item 988 — is the grammar's `sp_key` the saved key's position?  (item 987's step (0), `keySurf`, folded in)

Tests only; no library edit.  Item 987's prediction V0 (`keySurf` compiles in at most 30 lines and does not close
B′'s lack (1)) HELD.  Item 988's predictions, committed before its row is read:
* W1: at asked steps, a position other than the saved key's from which `[96]` properties parse up to the cursor
  exists whenever two properties stand in line in front of the cursor (the later property's own position), at
  members and non-members; without the column shadow the row is inhabited.
* W2: with the column shadow (`col = simpleKey.pos.col`) a candidate remains only where the saved key is on an
  earlier line at the cursor line's first property's column (`&x⏎&y !u b: c` shapes); none at a `kept` row.
* W3: the witness is NOT DECIDED within 60 lines (a full `TKeyFramesOn true` needs `TSLYamlStream` and the
  entry's resume frames).
* W4: `sc.input = input` on `ScanPrefix`: no lemma found by `exact?`.
-/

namespace Tests.AdversarialInstantiation.P988

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.KeySlot L4YAML.Proofs.CouplingBridge
open Tests.AdversarialInstantiation.P983

/-- (0) From `TokenSurf` and `kept_along`: on a scan prefix with the key possible and `simpleKeyAllowed = false`,
the saved key's offset is a prefix's byte size.  Read of `Kept` / `Filled` / `SlotOf` (quoted in full in
`P986.phSlot`'s docstring): the first conjunct of `Kept` at the current key, `Filled`'s size bound, and the
slot's `t.pos = k.pos`; unused: `t.val ≠ .key`, `Past k.pos s.currentPos`, the tokens behind the slot, the
stack's keys (none of them is about the slot's position). -/
lemma keySurf (hT : TokenSurf) {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (hk : sc.simpleKey.possible = true) (ha : sc.simpleKeyAllowed = false) :
    ∃ pre suf, input.toList = pre ++ suf ∧ listByteSize pre = sc.simpleKey.pos.offset := by
  obtain ⟨hs, hlt⟩ := ((kept_along path).1 hk).resolve_right (by simp [ha])
  unfold SlotOf at hs
  split at hs
  · rename_i h; simp at h; omega
  · rename_i t ts h
    have hm : t ∈ sc.tokens.toList := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
    rw [← hs.1]; exact hT path t hm
#print axioms keySurf

end Tests.AdversarialInstantiation.P988
