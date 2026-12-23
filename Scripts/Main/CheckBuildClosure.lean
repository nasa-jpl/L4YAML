module

public import Scripts.Lean.BuildClosure

@[expose] public section Blanket

/-!
# scripts-check-build-closure — the no-unbuilt-file gate (item 882)

```
lake run check-build-closure          -- `lake build`, the allow-listed targets, then:
lake exe scripts-check-build-closure [-C ROOT] --decl … --decl …
```

See `Scripts.Lean.BuildClosure`.  The `--decl`s are Lake's own targets; run it
through `lake run`.
-/

open Scripts.Lean.ImportClosure Scripts.Lean.BuildClosure

namespace Scripts.CheckBuildClosure

def usage : String :=
"usage: lake run check-build-closure
       lake exe scripts-check-build-closure [-C ROOT] [--targets] --decl SPEC ...

Every tracked .lean file of the package (not doc/, not lakefile.lean) is in the
.olean-header closure of a default target, or allow-listed against a named
non-default target that builds it, or on the shrink-only known-unbuilt list;
every root of every lean_lib is reached.

options:
  -C, --root DIR   repository root (default: .)
  --decl SPEC      one Lake target: lib|exe `|` 0|1 (default) `|` NAME `|` SRCDIR `|` one:M,tree:M
  --targets        print the allow-listed targets, one per line, and exit
  -h, --help       print this help and exit

exit status: 0 green, 1 violations, 2 usage or I/O error."

def headerImports (root m : String) : IO (Option (Array String)) := do
  let olean : System.FilePath := (root : System.FilePath) / oleanDir / (pathOf m ++ ".olean")
  if !(← olean.pathExists) then return none
  let (data, _) ← Lean.readModuleData olean
  return some (data.imports.map (·.module.toString))

def run (root : String) (decls : List Decl) : IO UInt32 := do
  let git ← IO.Process.output { cmd := "git", args := #["ls-files", "-z", "*.lean"], cwd := some root }
  if git.exitCode != 0 then
    IO.eprintln s!"scripts-check-build-closure: git ls-files failed: {git.stderr}"; return 2
  let files := (git.stdout.splitOn "\x00").filter (· != "")
  let findings ← judge (headerImports root) files decls
  if findings.isEmpty then
    let n := (files.filter (!excluded ·)).length
    IO.println s!"OK: {n} tracked .lean files; {allowed.length} built by an allow-listed target, {knownUnbuilt.length} known unbuilt (max {maxKnownUnbuilt}); {(decls.filter (·.isLib)).length} lean_libs, every root reached"
    return 0
  for l in findings do IO.println l
  IO.eprintln s!"error: {findings.size} build-closure violations"
  return 1

partial def parse : List String → String → List Decl → Except String (String × List Decl)
  | [], r, ds => .ok (r, ds.reverse)
  | "-C" :: d :: rest, _, ds | "--root" :: d :: rest, _, ds => parse rest d ds
  | "--decl" :: s :: rest, r, ds =>
    match Decl.parse s with
    | some d => parse rest r (d :: ds)
    | none => .error s!"bad --decl `{s}`"
  | a :: _, _, _ => .error s!"unknown argument `{a}`"

end Scripts.CheckBuildClosure

open Scripts.CheckBuildClosure Scripts.Lean.BuildClosure in
public def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then IO.println usage; return 0
  if args.contains "--targets" then
    for t in (allowed.map (·.target)).eraseDups do IO.println t
    return 0
  match parse args "." [] with
  | .error m => IO.eprintln s!"scripts-check-build-closure: {m}\n{usage}"; return 2
  | .ok (_, []) => IO.eprintln s!"scripts-check-build-closure: no --decl; run `lake run check-build-closure`"; return 2
  | .ok (root, decls) => run root decls
