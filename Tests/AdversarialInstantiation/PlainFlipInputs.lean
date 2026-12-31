module

public import Tests.AdversarialInstantiation.PlainHeadRows
public meta import Tests.AdversarialInstantiation.PlainHeadRows

/-! Item 1048: the directed inputs of the flip `CP` → `PlainP`, and at which of their positions a statement at `PlainP`
asks more than the one at `CP`.  Read on twins tied both ways (`P1023T.hd_iff`, `P1023T.mark_iff`, `PlainFlipRows.old_iff`). -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1048
open L4YAML L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open Tests.AdversarialInstantiation.P1023H (hdB markB)

/-- the head is `CP`'s already: there the statement at `CP` is the reading -/
def oldB (q : SurfPos) : Bool := hdB q && q.chars.head?.all fun c => c != '-' && c != '.' && c != '?' && c != ':'

def singles : List String := ["-a", "...", "---", "- a", "?a", ":a", "a", "a ", "%", "\uFEFF", "!t a", "&x a", "*a", ""]
def pairs : List String := [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"]
def others : List String := [": [a\n\t#\n ]", "[\t-a,\t:a ]", "a\r-b", "a\r\n-b", "-a\r\n", "- &y\n  &x !t a: b",
  "- &y\n  &x !t a:b"]

/-- every position of a text, its end included, at its column -/
def positions : List Char → Nat → List SurfPos
  | [], col => [⟨[], col⟩]
  | c :: r, col => ⟨c :: r, col⟩ :: positions r (if c = '\n' ∨ c = '\r' then 0 else col + 1)

/-- `[a PlainP head, a CP head, a document marker]` where the separations end, at the front of the text -/
def front (t : String) : List Bool :=
  let q := skipSep ⟨t.toList, 0⟩
  [hdB q, oldB q, markB q]
/-- over every position: `[positions, PlainP heads, CP heads, PlainP heads at a document marker]` -/
def over (t : String) : List Nat :=
  let ps := (positions t.toList 0).map skipSep
  [ps.length, (ps.filter hdB).length, (ps.filter oldB).length, (ps.filter fun q => hdB q && markB q).length]

def rowSingles : Bool := singles.map front == [[true, false, false], [true, false, true], [true, false, true],
  [false, false, false], [true, false, false], [true, false, false], [true, true, false], [true, true, false],
  [false, false, false], [false, false, false], [false, false, false], [false, false, false], [true, true, false],
  [false, false, false]]
def rowPairs : Bool := pairs.map front == [[false, false, false], [true, false, false], [true, true, false],
  [true, true, false], [true, true, false], [true, true, false], [false, false, false], [false, false, false]]
def rowOver : Bool := (singles ++ pairs ++ others).map over == [[3, 2, 1, 0], [4, 3, 0, 1], [4, 2, 0, 1], [4, 2, 2, 0],
  [3, 2, 1, 0], [3, 2, 1, 0], [2, 1, 1, 0], [3, 1, 1, 0], [2, 0, 0, 0], [2, 0, 0, 0], [5, 3, 3, 0], [5, 3, 3, 0],
  [3, 2, 2, 0], [1, 0, 0, 0],
  [2, 0, 0, 0], [3, 1, 0, 0], [4, 3, 3, 0], [4, 3, 3, 0], [2, 1, 1, 0], [3, 1, 1, 0], [6, 2, 2, 0], [5, 2, 0, 0],
  [11, 9, 9, 0], [11, 10, 6, 0], [5, 4, 2, 0], [6, 5, 2, 0], [5, 2, 1, 0], [18, 7, 7, 0], [17, 7, 6, 0]]
#guard rowSingles
#guard rowPairs
#guard rowOver

end Tests.AdversarialInstantiation.P1048
