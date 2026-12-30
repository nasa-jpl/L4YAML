module

public import Tests.AdversarialInstantiation.PlainHeadAtCollect
public meta import Tests.AdversarialInstantiation.PlainHeadAtCollect
public import Tests.AdversarialInstantiation.KeyLine
public meta import Tests.AdversarialInstantiation.KeyLine

/-! Item 1030: the saved-key facts of the plain step and `content_allowed`'s conclusion, read on the scanner's own
constants at every plain step of `P930.steps` (`plainAtB` and the step give `Arm.plain.At`: `P1023T.at_of_row`).
`Cursor` is not read: the `content_allowed` column drops it, so 0 false there says the statement holds on the row
and a false step says nothing.  Measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1030
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1023R (plainAtB cpB)
open Tests.AdversarialInstantiation.P1023H (PlainP)
open Tests.AdversarialInstantiation.P1021 (pairs)
open Tests.AdversarialInstantiation.P1022 (members others none_)
open Tests.AdversarialInstantiation.P1029 (bare prop cols flows rejected)

def names : List String := ["0 plain steps", "1 the head is one `CP` excludes", "2 `AllowedPlain` false",
  "3 `PossiblePlain` asked (allowed, outside flow)", "4 `PossiblePlain` false", "5 asked, `SavedAt` false at the preprocessed state",
  "6 `content_allowed` less `Cursor` asked", "7 of them no key allowed", "8 allowed false, outside flow",
  "9 allowed false, inside flow"]
def nCols : Nat := 10

/-- one input's columns `names`, and the input where a column is positive -/
def read (i : String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate nCols 0
  for (s, s') in (steps i).1 do
    if let .ok (some (p, c)) := scanNextToken_preprocess s then
      if plainAtB p c then
        let asked := p.simpleKeyAllowed && !p.inFlow
        let ca := s.flowLevel == 0 && (propsOf s).isEmpty && !p.directivesPresent &&
          surf i p == skipSep (surf i s) && decide (PlainP c [])
        let fs := [true, !cpB c, !p.simpleKeyAllowed, asked, asked && !s'.simpleKey.possible,
          asked && !decide (P1026L.SavedAt p), ca, ca && !p.simpleKeyAllowed, !p.simpleKeyAllowed && !p.inFlow,
          !p.simpleKeyAllowed && p.inFlow]
        t := t.zipWith (fun n (b : Bool) => n + b.toNat) fs.toArray
  return t.toList
def sums (rows : List String) : List Nat := (rows.map read).foldl (List.zipWith (· + ·)) (List.replicate nCols 0)
/-- the inputs of a list where column `k` is positive -/
def wit (k : Nat) (rows : List String) : List String := rows.filter fun i => (read i).getD k 0 > 0

/-- `-`, `:`, `.` in front of each class of character `PlainP` admits behind them -/
def heads : List String := ["-", ":", "."].flatMap fun h => ["a", "-", ":", ".", "?", "%", "&", "!", "*", "\"", "'", "|", ">", "@", "`", ",", "[", "]", "{", "}", "#"].map (h ++ ·)

def main (args : List String) : IO Unit := do
  for (n, l) in [("bare", bare), ("prop", prop), ("cols", cols), ("flows", flows), ("rejected", rejected), ("pairs", pairs),
      ("members", members), ("others", others), ("none", none_), ("f1023", P1023.flows), ("x1023", P1023.extras), ("heads", heads)] do
    IO.println s!"{n} {l.length} {sums l} allowedFalse {wit 2 l} possFalse {wit 4 l} caFalse {wit 7 l}"
    if args.contains "each" then for i in l do IO.println s!"   {i.quote} {read i}"
  for j in List.range (args.length / 2) do
    let pop := P1015R.popOf (args.getD (2 * j + 1) "0").toNat! (args.getD (2 * j) "new")
    let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ =>
      (sums x, [2, 4, 5, 7].map fun k => ((wit k x).foldl (fun a b => if a == "" || b.length < a.length then b else a) ""))).map (·.get)
    let r := (rs.map (·.1)).foldl (List.zipWith (· + ·)) (List.replicate nCols 0)
    let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a) (List.replicate 4 "")
    IO.println s!"pop {(args.drop (2 * j)).take 2} {pop.length} inputs: {r}; shortest witnesses of 2,4,5,7: {w.map (·.quote)}"

/-- the pinned rows: columns `names` summed over a list -/
def rowBare : Bool := sums bare == [6, 5, 0, 6, 0, 0, 3, 0, 0, 0]
def rowProp : Bool := sums prop == [8, 8, 8, 0, 0, 0, 0, 0, 8, 0]
def rowCols : Bool := sums cols == [10, 8, 0, 10, 0, 0, 5, 0, 0, 0]
def rowFlow : Bool := sums flows == [7, 6, 0, 0, 0, 0, 0, 0, 0, 0]
def rowPairs : Bool := sums pairs == [7, 2, 0, 7, 0, 0, 5, 0, 0, 0]
def rowHeads : Bool := sums heads == [63, 63, 0, 63, 0, 0, 21, 0, 0, 0]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1029.collect
  let state ← IO.mkRef ({ category := "P1030" } : Tests.TestCollector)
  check state "P1030 B the margin: 6 plain steps, 5 at a head `CP` excludes; a key allowed at all, possible behind all 6, saved at all" rowBare
  check state "P1030 P behind a property: 8 plain steps, no key allowed at any (`AllowedPlain` false), `PossiblePlain` not asked" rowProp
  check state "P1030 C at a non-zero column: 10 plain steps, a key allowed at all, possible behind all 10" rowCols
  check state "P1030 F inside flow: 7 plain steps, a key allowed at all, `PossiblePlain` not asked" rowFlow
  check state "P1030 Q the four pairs: 7 plain steps, a key allowed and possible at all" rowPairs
  check state "P1030 H `-`, `:`, `.` before each of 21 characters: 63 plain steps, a key allowed and possible at all; `content_allowed` asked at the 21 of `.`, false at 0" rowHeads
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P1030
