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

end Tests.AdversarialInstantiation.P987
