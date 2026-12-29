module

public import Tests.AdversarialInstantiation.ScalarSkeletonRows
public meta import Tests.AdversarialInstantiation.ScalarSkeletonRows
public import Tests.Guards.Proofs.IndentOpenStatement

/-!
# Item 1014 — the rows of `IndOpen` and `PreInd`, before their proof

Every state of a scan, the one it stops at included, on member and non-member inputs.  `IndOpen` is read outside flow.
`PreInd` is read wherever the preprocessing succeeds: where the scanner then takes the step, where it takes none, and at
states no scan reaches (a reached state with the indentation check armed, the column moved, or a `?` appended).
A measurement, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1014
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns (vals)
open L4YAML.Tests.Guards.IndentOpen (indProp)
open Tests.AdversarialInstantiation.P930 (steps)

/-- `IndOpen` at a state outside flow: states, hypothesis true, statement false, hypothesis false, of those with one
level at most; then inside flow, where the statement says nothing: hypothesis true, of those with one level at most. -/
def openRow (s : ScannerState) : List Nat :=
  let h := indProp (vals s)
  let low := s.indents.size ≤ 1
  if s.flowLevel == 0 then [1, h.toNat, (h && low).toNat, (!h).toNat, (!h && low).toNat, 0, 0]
  else [0, 0, 0, 0, 0, h.toNat, (h && low).toNat]

/-- `PreInd` at a state: preprocessing succeeds, hypothesis true, statement false, hypothesis false, of those a level
closed, of those the indicator reading lost with no level closed. -/
def preRow (s : ScannerState) : List Nat :=
  match scanNextToken_preprocess s with
  | .ok (some (p, _)) =>
    let h := indProp (vals p)
    let same := p.indents.size == s.indents.size
    [1, h.toNat, (h && !(indProp (vals s) && same)).toNat, (!h).toNat, (!h && !same).toNat,
      (!h && same && indProp (vals s)).toNat]
  | _ => [0, 0, 0, 0, 0, 0]

/-- States no scan reaches, made from a reached one. -/
def unreached (s : ScannerState) : List ScannerState :=
  let armed := [{ s with needIndentCheck := true }, { s with needIndentCheck := true, col := 0 },
    { s with needIndentCheck := true, col := s.col + 2 }]
  let key := armed.filterMap fun x => x.tokens.back?.map fun t => { x with tokens := x.tokens.push { t with val := .key } }
  armed ++ key

def add (a b : List Nat) : List Nat := a.zipWith (· + ·) b

/-- Rows 0, 1: `openRow` on non-member and member inputs.  Rows 2 to 7: `preRow` where a step is taken, where none is
taken, and at unreached states, each on non-member then member inputs. -/
def table (rows : List String) : List (List Nat) := Id.run do
  let z7 := List.replicate 7 0
  let z6 := List.replicate 6 0
  let mut t : Array (List Nat) := #[z7, z7, z6, z6, z6, z6, z6, z6]
  for i in rows do
    let (st, last) := steps i
    let mem := (!(Tests.TraceEnum.traces i).isEmpty).toNat
    for s in st.map (·.1) ++ [last] do
      t := t.modify mem (add (openRow s))
      let stepped := match scanNextToken s with | .ok (some _) => true | _ => false
      t := t.modify ((if stepped then 2 else 4) + mem) (add (preRow s))
      for x in unreached s do t := t.modify (6 + mem) (add (preRow x))
  return t.toList

/-- the inputs with a false row of either statement -/
def witness (rows : List String) (n : Nat := 5) : List String :=
  (rows.filter fun i =>
    let (st, last) := steps i
    (st.map (·.1) ++ [last]).any fun s => (openRow s).getD 2 0 != 0 || (s :: unreached s).any fun x => (preRow x).getD 2 0 != 0).take n

/-- Directed at a scan that stops behind an indicator and its properties, and at a dedent there. -/
def directedStop : List String :=
  ["- ", "? ", "k: ", "k:\n  ", "- - ", "? a\n: ", "- k: ", "k:\n- ", "k:\n  j:\n    ", "- - a\n  - ", "[a]: ", "- [a,\n", "--- ",
   "- a\n  - ", "- \"a\": "].flatMap fun f =>
    ["", "&x ", "!t ", "&x !t ", "&x\n", "&x\n ", "&x\n  ", "&x\n    ", "&x\n!t ", "&x # c\n", "&x\t", "&x\n\t", "&x &y ", "!t !u "].flatMap fun p =>
      ["", "@", "`a", "%x", "\"a", "'a", "*", "&", "!<", "|9x", ">0", "]", "}", ",", "- a", "? a", ": a", "a: b", "a\n", "...\n", "---\n", "\t- a",
       "[a", "{a: ", "# c", "\n", "*x\n"].map fun t => f ++ p ++ t

def sample : List String := (directedStop.zipIdx.filter fun (_, k) => k % 20 == 0).map (·.1)

end Tests.AdversarialInstantiation.P1014
