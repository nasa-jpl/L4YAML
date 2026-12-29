module

public import L4YAML.Proofs.Serialization.TraceOf.Converse

@[expose] public section

/-!
# Item 1011 — what a side can be given on a successful scan: the path's next step

`IffGap.trace` asks for the trace's gap under `scan input = .ok tokens`.  A side reads a step of a
`ScanPrefix`; on a successful scan every state of the prefix has its scan (`scanLoop_of_prefix`), so no
step off it is refused (`step_ok_of_scan`).  A projection of the scan; no index.
-/

namespace Tests.AdversarialInstantiation.P1011
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- On a successful scan, the scan's loop succeeds from every state of a prefix. -/
lemma scanLoop_of_prefix {input : String} {tokens : Array (Positioned YamlToken)} {s : ScannerState}
    (h : scan input = .ok tokens) (path : ScanPrefix input s) :
    ∃ fuel, scanLoop s fuel = .ok tokens := by
  induction path with
  | seed => exact ⟨(input.utf8ByteSize + 1) * 4, h⟩
  | @step s t _ h_ok ih =>
    obtain ⟨fuel, hf⟩ := ih
    cases fuel with
    | zero => simp [scanLoop] at hf
    | succ fuel => exact ⟨fuel, by simpa only [scanLoop, h_ok] using hf⟩

/-- On a successful scan, no state of a prefix is refused. -/
lemma step_ok_of_scan {input : String} {tokens : Array (Positioned YamlToken)} {s : ScannerState}
    (h : scan input = .ok tokens) (path : ScanPrefix input s) (e : ScanError) :
    scanNextToken s ≠ .error e := by
  obtain ⟨fuel, hf⟩ := scanLoop_of_prefix h path
  intro he
  cases fuel with
  | zero => simp [scanLoop] at hf
  | succ fuel => simp [scanLoop, he] at hf

end Tests.AdversarialInstantiation.P1011
