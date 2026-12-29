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
each from `suite/.lake/build/bin`, writes its output under OUT (default `docs`) and
collects the failures.  Exit 1 when a suite failed, 2 when the build did.

A suite fails on one of three named grounds: its binary is missing, it exits
non-zero, or it prints a panic.  Output that is not UTF-8 is decoded lossily
and is not a ground.  `--probe` runs only the runner's own instances (`probe`).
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

/-- A line a Lean binary prints when it panics. -/
def isPanicLine (l : String) : Bool :=
  l.startsWith "PANIC at " || l.startsWith "Error: index out of bounds"

/-- Why a suite failed, `none` when it passed. -/
def Outcome.failure : Outcome → Option String
  | .missing => some "binary missing"
  | .ran exit out err =>
    if exit != 0 then some s!"exit {exit}"
    else if ((out ++ err).splitOn "\n").any isPanicLine then some "panicked"
    else none

/-- Bytes as text: UTF-8 when valid, else every non-ASCII byte as U+FFFD. -/
def decode (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => String.ofList (b.toList.map fun c => if c < 128 then Char.ofNat c.toNat else '\uFFFD')

/-- Run one binary.  An absent one is not spawned: the forked child would exit
through the runner's pending standard output and write it into the pipe. -/
def runBin (root bin : System.FilePath) (args : Array String := #[]) : IO Outcome := do
  unless ← bin.pathExists do return .missing
  (← IO.getStdout).flush
  let child ← IO.Process.spawn
    { cmd := bin.toString, args, cwd := some root, stdin := .null, stdout := .piped, stderr := .piped }
  let err ← IO.asTask child.stderr.readBinToEnd Task.Priority.dedicated
  let out ← child.stdout.readBinToEnd
  let err ← IO.ofExcept err.get
  return .ran (← child.wait) (decode out) (decode err)

/-- The file Lake links an executable to (`NAME.exe` on Windows). -/
def exeFile (name : String) : String :=
  if System.FilePath.exeExtension.isEmpty then name else s!"{name}.{System.FilePath.exeExtension}"

/-- `lake build` of every binary `run` spawns; the list cannot drift from `suites`. -/
def build (root : System.FilePath) : IO Bool := do
  let exes := suites.map (·.2) ++ #["suiterunner"]
  IO.println s!"=== Building {exes.size} test binaries ==="
  (← IO.getStdout).flush
  let child ← IO.Process.spawn { cmd := "lake", args := #["-d", "suite", "build", "L4YAML/tryparse"] ++ exes, cwd := some root }
  return (← child.wait) == 0

/-- The instances.  A suite whose binary is absent is reported `binary missing`;
where `/bin/sh` exists, output that is not UTF-8 is no failure, a printed panic
is one, and so is a non-zero exit. -/
def probe (root : System.FilePath) : IO Bool := do
  let mut ok := true
  let rows : Array (String × System.FilePath × Array String × String) := #[
    ("absent binary", root / "suite" / ".lake" / "build" / "bin" / "no-such-suite", #[], "binary missing"),
    ("non-UTF-8 output, exit 0", "/bin/sh", #["-c", "printf 'a\\377\\376b\\n'; printf '\\303' >&2"], "passed"),
    ("panic line, exit 0", "/bin/sh", #["-c", "echo 'Error: index out of bounds' >&2"], "panicked"),
    ("PANIC line, exit 0", "/bin/sh", #["-c", "echo 'PANIC at f M:1:2: x'"], "panicked"),
    ("the word inside a line, exit 0", "/bin/sh", #["-c", "echo 'no PANIC at all'"], "passed"),
    ("exit 3", "/bin/sh", #["-c", "exit 3"], "exit 3")]
  for (what, bin, args, want) in rows do
    if bin.toString == "/bin/sh" && !(← bin.pathExists) then
      IO.println s!"probe: {what}: skipped (no /bin/sh)"
      continue
    let got := (← runBin root bin args).failure.getD "passed"
    let verdict := if got == want then "ok" else s!"WRONG, expected `{want}`"
    IO.println s!"probe: {what}: reported `{got}` ({verdict})"
    if got != want then ok := false
  return ok

def run (root out : System.FilePath) : IO UInt32 := do
  unless ← build root do
    IO.eprintln "=== FAILED: lake build of the test binaries ==="
    return 2
  IO.FS.createDirAll out
  let bin := root / "suite" / ".lake" / "build" / "bin"
  let mut failed : Array String := #[]
  for (name, exe) in suites do
    IO.println s!"=== Running: {name} ==="
    let o ← runBin root (bin / exeFile exe)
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
  let h ← runBin root (bin / exeFile "suiterunner") #["--html", out.toString ++ "/"]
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
      -- absolute: a child is spawned with `cwd := root`, which would re-read a relative path
      let root ← IO.FS.realPath root
      if doProbe then return if (← probe root) then 0 else 1
      let outArg : System.FilePath := out.getD "docs"
      run root (if outArg.isAbsolute then outArg else root / outArg)
  go "." false none args
