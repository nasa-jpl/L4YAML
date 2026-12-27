module

public import Tests.AdversarialInstantiation.SlotTokenRows
import all Tests.AdversarialInstantiation.SlotTokenRows
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.SlotTokenRows
public import L4YAML.Proofs.Scanner.ScannerCorrectness

/-!
# Item 986 — a measured sample on `P983.TokenSurf` over `ScanPrefix`

Rows first, then a sample; no library edit.  Predictions, committed before any row is read:
* U1: `surfB` at every token of EVERY prefix state of every scan: 0 off, members and non-members.
* U2: between consecutive states the old tokens are kept, or a placeholder is filled in place: 0 other changes.
* U3: every appended token stands at the preprocessed cursor (`s_prep`'s position); every filled placeholder
  gets a position that was already a token's or the saved key's: no third kind.
* U4: `ScanInv` lifts to `ScanPrefix` in at most 25 lines off the library's seed and step lemmas, and gives
  `t.pos.offset ≤ sc.offset` only; that the offset is a prefix's byte size does NOT follow, and the sample
  STOPS at a fact needed per token-pushing step.
* U5: `SlotOf` / `Filled` do not give "the slot's token is not a placeholder" (only `≠ .key`); a state with
  `Kept` and a placeholder at the slot is constructed in at most 25 lines.
* U6: at most 150 non-blank lines.
-/

namespace Tests.AdversarialInstantiation.P986

end Tests.AdversarialInstantiation.P986
