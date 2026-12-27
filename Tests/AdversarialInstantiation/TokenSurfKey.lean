module

public import Tests.AdversarialInstantiation.TokenSurfSample
import all Tests.AdversarialInstantiation.TokenSurfSample
import all Tests.AdversarialInstantiation.SlotTokenRows
public meta import Tests.AdversarialInstantiation.TokenSurfSample

/-!
# Item 987 — `TokenSurf` spent on B′'s first lack; `CursorSurf`; `PushAt`; the slot's token

Tests only; no library edit.  Predictions, committed before anything is compiled:
* V0: with `TokenSurf` as hypothesis, `kept_along`'s `t.pos = k.pos` gives a surface position of the input at the
  saved key's offset in at most 30 lines; this does NOT close B′'s lack (1): `TKeyFramesOn` has `sp_key` under an
  existential and ties it to the scanner by `simpleKey.pos.col = k` only, so nothing says that surface position
  is `sp_key`.  Step (0) STOPS there.
* V1 (spent only if V0 is refuted): `CursorSurf` in at most 15 lines from `corr_of_prefix`, the preprocessing
  step's correspondence and `ScannerSurfCorr.input_prefix`, given `sc.input = input` on a scan prefix.
* V2: `PushAt` as stated has no refuter among constructed non-scan states (it reads no key field).
* V3: at most 150 non-blank lines.
-/

namespace Tests.AdversarialInstantiation.P987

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

end Tests.AdversarialInstantiation.P987
