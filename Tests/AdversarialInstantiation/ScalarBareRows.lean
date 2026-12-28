module

public import Tests.AdversarialInstantiation.ScalarSkeletonRows
public meta import Tests.AdversarialInstantiation.ScalarSkeletonRows

/-!
# Item 1008 — `SepsBar` rowed at an arbitrary position, before its proof

Rows only.  `SepsBar` quantifies over every position `b`, not only the ones the head's readings end at.  For every
state of a scan, in or out of flow, every suffix of the input is taken as `b` under three columns (its own, 0, its own
plus one); where the separations at `b` end at `|` or `>`, the open levels' tails and the rest of the stream are read
from `b` by the search `P868B` / `Tests.TraceEnum`.  A reading that reaches the end refutes `SepsBar`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1008
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.TraceOf (skipSep)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open Tests.AdversarialInstantiation.P930 (steps)

/-- every suffix of the input with its own column -/
def suffixes (i : String) : List SurfPos := Id.run do
  let mut out : List SurfPos := []
  let mut col := 0
  let mut cs := i.toList
  for _ in List.range (cs.length + 1) do
    out := ⟨cs, col⟩ :: out
    match cs with
    | [] => pure ()
    | c :: r =>
      col := if c == '\n' then 0 else col + 1
      cs := r
  return out.reverse

/-- the positions tried: every suffix under its own column, column 0 and one more than its own -/
def positions (i : String) : List SurfPos :=
  ((suffixes i).flatMap fun b => [b, ⟨b.chars, 0⟩, ⟨b.chars, b.col + 1⟩]).eraseDups

def names : List String :=
  ["states", "positions at a bar", "of them not an end of the head's readings", "of them in flow", "SepsBar false"]

/-- The counters `names` of one input. -/
def row (i : String) : List Nat := Id.run do
  let (st, last) := steps i
  let bs := (positions i).filter fun b => (skipSep b).chars.head?.any fun c => c == '|' || c == '>'
  let mut t := [0, 0, 0, 0, 0]
  for s in st.map (·.1) ++ [last] do
    let ends := if s.flowLevel == 0 then ((P868B.blockHead i s (surf i s)).map (·.1)).eraseDups else []
    let bad := bs.filter fun b =>
      (Tests.TraceEnum.tseq (P868B.tails i s (levelsOf s)) P868B.rest b).any fun (fin, _) => fin.chars.isEmpty
    t := t.zipWith (· + ·) [1, bs.length, (bs.filter (!ends.contains ·)).length,
      if s.flowLevel == 0 then 0 else bs.length, bad.length]
  return t

def tally (rows : List String) : List Nat := rows.foldl (fun t i => t.zipWith (· + ·) (row i)) [0, 0, 0, 0, 0]

/-- the inputs with a position that refutes `SepsBar` -/
def witness (rows : List String) (n : Nat := 5) : List String := (rows.filter fun i => (row i).getD 4 0 != 0).take n

/-- Directed at the tails: open sequence and mapping levels, a `?` with no `:` yet, flow, then a scalar at the columns
a tail's entry could stand at, and what follows. -/
def directed : List String :=
  ["", "- a\n", "k: v\n", "- - a\n", "k:\n  j: v\n", "? a\n", "- k: v\n", "- ? a\n", "k:\n- a\n", "[a, ", "{a: ", "--- a\n", "a\n...\n",
   "? - a\n", "k: [a]\n"].flatMap fun f =>
    ["", " ", "  ", "- ", "  - ", ": ", "j: ", "  j: ", "? ", "# c\n", "\t"].flatMap fun g =>
      ["|", ">-", "|1"].flatMap fun h => ["", "\n", "\n a\n", "\n  a\nb: c\n", "\n...\n", "\n--- |\n a\n"].map fun b => f ++ g ++ h ++ b

/-- every tenth directed input: the population the collector reads -/
def sample : List String := (directed.zipIdx.filter fun (_, k) => k % 10 == 0).map (·.1)

end Tests.AdversarialInstantiation.P1008
