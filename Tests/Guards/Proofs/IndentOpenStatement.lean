module

public import Tests.Guards.Proofs.ScalarReadSkeleton

/-!
# Item 1014 — the two statements `IndentBar false` is proved from

Statements only, so that the rows read the text the proof closes.  `indProp` is `docProp` at a block indicator.
The indices (Rule 8): `i` and `s`, `p` are the input and scanner states, read through `vals`, `indents` and `flowLevel`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.IndentOpen
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.DirectiveRuns (vals)

/-- The last token that is no property and no placeholder is a block indicator. -/
def indProp (L : List YamlToken) : Bool :=
  match (L.reverse.dropWhile fun t => t.isNodeProperty || t == .placeholder).head? with
  | some .value | some .blockEntry | some .key => true
  | _ => false

/-- Outside flow a level is open behind a block indicator and its properties. -/
def IndOpen : Prop := ∀ i s, ScanPrefix i s → s.flowLevel = 0 → indProp (vals s) = true → 1 < s.indents.size

/-- A preprocessing that leaves a block indicator last in front of the properties closed no level. -/
def PreInd : Prop := ∀ s p c, scanNextToken_preprocess s = .ok (some (p, c)) → indProp (vals p) = true →
  indProp (vals s) = true ∧ p.indents.size = s.indents.size

end L4YAML.Tests.Guards.IndentOpen
