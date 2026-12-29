module

public import Tests.AdversarialInstantiation.KeyDoomSkeleton
public import Tests.SuiteRunner.Meta
public meta import Tests.AdversarialInstantiation.KeyDoomSkeleton
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P1004 Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1011
open Tests.AdversarialInstantiation.PKeyDoom L4YAML L4YAML.Scanner

/-! The skeleton's pieces decided at every step of a scan: `lake exe keydoomsweep hist POP`.  A search, read by hand, twice; not a gate. -/

def popOf : String → List String
  | "pop2" => P918.pop2 | "pop3" => P918.pop 3 | "p926" => P926.pop | "flow" => P928.flowPop
  | "deep" => P948.deep | "p901" => P901.pop 5 | "p901f" => P901.popF 5
  | "two" => two | "pinned" => pinned
  | _ => []

/-- The four separating pairs and doomed inputs by the refusal that ends them. -/
def pairs : List String :=
  [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::",
   "- a\n&x", "- a\n&x ", "- a\n&x b", "- a\n&x b ", "- a\n&x :", "- a\n&x ::", "- a\n&x b: c", "- a\n&x\nb", "- a\n&x b\nc",
   "- a\n&x [b]: c", "- a\n&x [b,\nc]: d", "- a\n&x [b]", "- a\n&x [b\n]", "- a\n&x !t\n- b", "- a\n&x\n...", "- a\n&x |\n b\n", "- a\n&x ? b",
   "- a\n&x [? b : c]", "- a\n&x {b: c}: d", "- a\n&x *y", "- a\n&x 'b\n c'", "- a\n&x 'b\n c': d", "- a\n&x b\n : c", "- a\n&x \"b\" : c",
   "- - a\n  &x b", "k:\n  - a\n  &x b\nc: d", "k:\n- a\n&x b: c", "- [\n&x a]", "[\n- a\n&x b]", "- a\n&x ]", "- a\n&x - b"]

/-- One input's verdicts: per step the stated pieces decided, and item 1004's `refuted-levels` rows off doom. -/
def verdicts (r : String) : List String := Id.run do
  let mut s := scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  let rws := P1004.rows r
  let mut i := 0
  let mut any := false
  while fuel > 0 do
    fuel := fuel - 1
    if decide (Doom s) then any := true
    match scanNextToken s with
    | .ok (some t) =>
      match scanNextToken_preprocess s with
      | .ok (some (p, c)) =>
        if decide (AtSeqProp p c) then out := out ++ [if decide (Doom t) then "est" else "EST-FAIL"]
      | _ => pure ()
      if decide (Doom s) then out := out ++ [if decide (Doom t) then "kept" else "PRES-FAIL"]
      if ((rws.getD i "").splitOn "refuted-levels").length > 1 then
        out := out ++ [if decide (Doom t) then "refuted-levels in doom" else "refuted-levels OFF DOOM"]
      i := i + 1
      s := t
    | .ok none =>
      if decide (Doom s) then
        out := out ++ [match scanLoop s 1 with | .ok _ => "END-FAIL" | .error e => "end: " ++ (((toString (repr e)).splitOn " ").getD 0 "").replace "L4YAML.ScanError." ""]
      fuel := 0
    | .error e =>
      if decide (Doom s) then
        out := out ++ ["step: " ++ (((toString (repr e)).splitOn " ").getD 0 "").replace "L4YAML.ScanError." ""]
      fuel := 0
  let k := P869.cls r
  return (out ++ [if any then (if k == 2 then "input doomed" else "INPUT DOOMED, SCAN OK") else "input clear"]).map (s!"cls {k} | " ++ ·)

def histK (rs : List String) : List (String × Nat) :=
  let ls := rs.flatMap verdicts
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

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
  | ["hist", pop] => for (l, n) in histK (popOf pop) do IO.println s!"hist {pop} {n} {l}"
  | ["suite", dir] => for (l, n) in histK (← suitePop dir) do IO.println s!"hist suite {n} {l}"
  | ["pairs"] => for r in pairs do IO.println s!"{repr r} {(verdicts r).map fun l => (l.splitOn " | ").getD 1 ""} cls {P869.cls r}"
  | ["bad", pop] =>
    IO.println (repr (((popOf pop).filter fun r => (verdicts r).any fun l => (l.splitOn "FAIL").length > 1 || (l.splitOn "OFF DOOM").length > 1 || (l.splitOn "SCAN OK").length > 1).take 12))
  | _ => IO.println "keydoomsweep hist POP | suite DIR | pairs | bad POP"
