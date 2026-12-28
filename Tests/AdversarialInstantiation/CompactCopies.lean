module
import all Tests.TraceEnum.ScanSweep
public meta import Tests.TraceEnum.ScanSweep
public import Tests.AdversarialInstantiation.CompactBehindProp
public meta import Tests.AdversarialInstantiation.CompactBehindProp

/-!
# Item 977 — the copies of `BlockHead`'s text agree where it was restated

`OwedTwin.lean` is the twin.  `ScanSweep.lean` (`owedCursor`) and `OwedRestatement.lean` (`cursorF`) write the text again;
`P933.heads` is compared in row `P933 E`.  Searches at build time; the twin itself is not proved equal to the relation.
-/

namespace Tests.AdversarialInstantiation.P977

/-- states behind a property at a `-`, `?` or explicit `:`; those where `owedCursor`, then `cursorF`, reads otherwise -/
meta def copyDiff (l : List String) : Nat × Nat × Nat := l.foldl (init := (0, 0, 0)) fun r i =>
  ((P943.states i).filter (touched i)).foldl (init := r) fun (n, d, e) s =>
    let c := P868B.cursorB i s
    (n + 1, d + (c != owedCursor i s).toNat, e + (c != P943.cursorF P943.twinIs i s).toNat)

#guard copyDiff (P971.pop ++ refuters.map (·.1)) == (206, 0, 0)

end Tests.AdversarialInstantiation.P977
