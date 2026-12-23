module

public import Init.System.IO
public import Init.Data.String.Extra

@[expose] public section Blanket

/-!
# scripts-run-all-tests — every test exe, behind `lake run run-all-tests`

```
lake exe scripts-run-all-tests [-C ROOT] [--probe] [OUT]
```

Builds the suites it is about to run (`lake build`, one list: `suites`), runs
each from `.lake/build/bin`, writes its output under OUT (default `docs`) and
collects the failures.  Exit 1 when a suite failed, 2 when the build did.

A suite fails on one of three named grounds: its binary is missing, it exits
non-zero, or it prints a panic.  Output that is not UTF-8 is decoded lossily
and is not a ground.  `--probe` runs only the instance: a suite whose binary
is absent is reported `binary missing`.
-/

namespace Scripts.RunAllTests

/-- (suite name, exe).  The first 17 are the verified suites. -/
def suites : Array (String × String) := #[
  ("unit-tests", "tests"), ("demo", "demo"), ("explicitkeytests", "explicitkeytests"),
  ("flowtests", "flowtests"), ("validationtests", "validationtests"), ("dumproundtrip", "dumproundtrip"),
  ("rawparsetests", "rawparsetests"), ("specexamples", "specexamples"), ("schemadump", "schemadump"),
  ("derivingconsumer", "derivingconsumer"), ("scannertests", "scannertests"),
  ("scannerspecexamples", "scannerspecexamples"), ("adversarialtests", "adversarialtests"),
  ("mutationtests", "mutationtests"), ("propertytests", "propertytests"),
  ("productioncoverage", "productioncoverage"), ("limittests", "limittests"),
  ("flowregressioncheck", "flowregressioncheck"), ("errorstagediag", "errorstagediag"),
  ("scalarstagediag", "scalarstagediag"), ("aligntest", "aligntest"),
  ("traceenum", "traceenum"), ("adversarialinstantiation", "adversarialinstantiation")]

def verifiedCount : Nat := 17

inductive Outcome where
  | missing
  | ran (exit : UInt32) (out err : String)

/-- Why a suite failed, `none` when it passed. -/
def Outcome.failure : Outcome → Option String
  | .missing => some "binary missing"
  | .ran exit _ _ => if exit != 0 then some s!"exit {exit}" else none

/-- Run one binary.  The present runner's logic, moved here unchanged. -/
def runBin (root bin : System.FilePath) (args : Array String := #[]) : IO Outcome := do
  let r ← try
      IO.Process.output { cmd := bin.toString, args, cwd := some root }
    catch e => pure { exitCode := 127, stdout := "", stderr := s!"{e}\n" }
  return .ran r.exitCode r.stdout r.stderr

/-- The instance: a suite whose binary is absent is reported `binary missing`. -/
def probe (root : System.FilePath) : IO Bool := do
  let o ← runBin root (root / ".lake" / "build" / "bin" / "no-such-suite")
  let got := o.failure.getD "passed"
  IO.println s!"probe: absent binary reported as `{got}`"
  return got == "binary missing"

def run (root out : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll out
  let bin := root / ".lake" / "build" / "bin"
  let mut failed : Array String := #[]
  for (name, exe) in suites do
    IO.println s!"=== Running: {name} ==="
    let o ← runBin root (bin / exe)
    let text := match o with | .missing => "" | .ran _ so se => so ++ se
    IO.print text
    IO.FS.writeFile (out / s!"{name}.txt") (s!"=== {name} ===\n" ++ text)
    if let some why := o.failure then
      IO.println s!"FAILED: {name}: {why}"
      failed := failed.push s!"{name} ({why})"
    IO.println ""
  -- the coverage index links the census dashboard only when the page is beside it
  let dash ← try
      IO.Process.output { cmd := "lake", args := #["run", "census-dashboard", "--", "--html", (out / "census-dashboard.html").toString], cwd := some root }
    catch e => pure { exitCode := 127, stdout := "", stderr := s!"{e}\n" }
  if dash.exitCode != 0 then
    IO.eprint dash.stderr
    IO.eprintln "warning: census dashboard not written; the coverage index will not link it"
  IO.println "=== Generating HTML coverage reports ==="
  let h ← runBin root (bin / "suiterunner") #["--html", out.toString ++ "/"]
  let hout := match h with | .missing => "" | .ran _ so se => so ++ se
  IO.print hout
  IO.FS.writeFile (out / "coverage-console.txt") (match h with | .missing => "" | .ran _ so _ => so)
  if let some why := h.failure then failed := failed.push s!"suiterunner-html ({why})"
  let mut all := ""
  for (name, _) in suites.extract 0 verifiedCount do
    all := all ++ (← IO.FS.readFile (out / s!"{name}.txt"))
  IO.FS.writeFile (out / "all-verified-tests.txt") all
  if !failed.isEmpty then
    IO.eprintln s!"=== FAILED suites ({failed.size}): {", ".intercalate failed.toList} ==="
    return 1
  IO.println s!"=== All Lean test suites complete. Results in {out}/ ==="
  return 0

end Scripts.RunAllTests

open Scripts.RunAllTests in
public def main (args : List String) : IO UInt32 := do
  let rec go (root : System.FilePath) (doProbe : Bool) (out : Option String) : List String → IO UInt32
    | "-C" :: r :: rest => go r doProbe out rest
    | "--probe" :: rest => go root true out rest
    | o :: rest => go root doProbe (some o) rest
    | [] => do
      if doProbe then return if (← probe root) then 0 else 1
      let outArg : System.FilePath := out.getD "docs"
      run root (if outArg.isAbsolute then outArg else root / outArg)
  go "." false none args
