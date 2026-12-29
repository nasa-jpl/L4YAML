module

public import Tests.AdversarialInstantiation.KeyRestateRows
public import Tests.SuiteRunner.Meta
public meta import Tests.AdversarialInstantiation.KeyRestateRows
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P1004 Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1011

/-! Item 1011's rows on the refused inputs of the large populations: `lake exe keyrestatesweep histr two`.  Read by hand, twice; not a gate. -/

def popOf : String → List String
  | "pop2" => P918.pop2 | "pop3" => P918.pop 3 | "p926" => P926.pop | "flow" => P928.flowPop
  | "deep" => P948.deep | "p901" => P901.pop 5 | "p901f" => P901.popF 5
  | "two" => two | "pinned" => pinned
  | _ => []

/-- A population or, with `e:` in front, its inputs that hold `!t` with the undeclared handle `!e!t` in its place
(`d:`: behind a doubled `%TAG`; `s:`: in front of `---⏎!e!x c`; the scan succeeds, the parser refuses). -/
def popE (p : String) : List String :=
  let q := popOf (p.drop 2).toString
  if p.startsWith "e:" then (q.filter fun r => (r.splitOn "!t").length > 1).map (·.replace "!t" "!e!t")
  else if p.startsWith "d:" then q.map ("%TAG ! a\n%TAG ! a\n---\n" ++ ·)
  else if p.startsWith "s:" then q.map (· ++ "\n---\n!e!x c")
  else popOf p

/-- The inputs of the suite's cases under `dir/src`. -/
def suitePop (dir : String) : IO (List String) := do
  let mut out : List String := []
  for e in (← System.FilePath.readDir (dir ++ "/src")).insertionSort (fun a b => a.path.toString < b.path.toString) do
    if e.path.extension == some "yaml" then
      for tc in Tests.SuiteRunner.parseTestFile (e.path.fileStem.getD "") (← IO.FS.readFile e.path) do
        out := out ++ [Tests.SuiteRunner.unescapeTestYaml tc.yaml]
  return out

public def main (args : List String) : IO Unit := do
  match args with
  | ["suite", dir] =>
    let rs ← suitePop dir
    IO.println s!"sizes suite {sizes rs}"
    for (l, n) in histM rs do IO.println s!"histm suite {n} {l}"
    IO.println s!"examples suite {repr ((rs.filter fun r => (P1004.rows r).any fun l => (l.splitOn "refuted-levels").length > 1).take 6)}"
  | ["histe", pop] =>
    for (l, n) in histE (popE pop) do IO.println s!"histe {pop} {n} {l}"
  | ["suitee", dir] =>
    for (l, n) in histE (← suitePop dir) do IO.println s!"histe suite {n} {l}"
  | ["dump", pop] =>
    for r in popE pop do IO.println (String.join (r.toUTF8.toList.map fun b => String.ofList (Nat.toDigits 16 b.toNat |> fun ds => if ds.length < 2 then '0' :: ds else ds)))
  | ["dumpsuite", dir] =>
    for r in (← suitePop dir) do IO.println (String.join (r.toUTF8.toList.map fun b => String.ofList (Nat.toDigits 16 b.toNat |> fun ds => if ds.length < 2 then '0' :: ds else ds)))
  | ["histdoom", pop] =>
    for (l, n) in histDoom (popE pop) do IO.println s!"histdoom {pop} {n} {l}"
  | ["suitedoom", dir] =>
    for (l, n) in histDoom (← suitePop dir) do IO.println s!"histdoom suite {n} {l}"
  | ["histm", pop] =>
    for (l, n) in histM (popE pop) do IO.println s!"histm {pop} {n} {l}"
  | ["histr", pop] =>
    for (l, n) in histR (popE pop) do IO.println s!"histr {pop} {n} {l}"
  | ["histd", pop] =>
    for (l, n) in histD (popE pop) do IO.println s!"histd {pop} {n} {l}"
  | ["histf", pop] =>
    for (l, n) in histF (popE pop) do IO.println s!"histf {pop} {n} {l}"
  | ["sizes", pop] => IO.println s!"sizes {pop} {sizes (popE pop)}"
  | ["examples", pop, k, pat] => IO.println s!"examples {pop} {k} {repr (examplesR k pat 4 (popE pop))}"
  | _ => IO.println "keyrestatesweep histr POP | histd POP | histf POP | sizes POP | examples POP scan|parse PATTERN"
