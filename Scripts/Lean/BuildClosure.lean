module

public import Scripts.Lean.ImportClosure
public meta import Scripts.Lean.ImportClosure

@[expose] public section Blanket

/-!
# Scripts.Lean.BuildClosure — every tracked `.lean` file is built by a default target

`check-import-closure` asks only whether `L4YAML/**` is reached.  This gate asks
it of every tracked `.lean` file of the package, and of every root of every
`lean_lib`: a root of a non-default library that no default target imports is
compiled by nothing (`Tests.AdversarialInstantiation.FoldStep`, item 869, was
one; item 882).

The targets are Lake's own (`lake run check-build-closure` reads the workspace
and passes each `lean_lib` / `lean_exe` as a `--decl`), and the imports are the
`.olean` headers of the build the script runs first, not a reading of the
sources.  What is still text: the two lists below.

* `allowed` — files outside the default targets that a named non-default target
  builds.  The gate builds that target and requires the file in its header
  closure.
* `knownUnbuilt` — files no target builds.  Shrink-only (`maxKnownUnbuilt`); an
  entry that is reached, or gone, must be removed.
-/

namespace Scripts.Lean.BuildClosure

open Scripts.Lean.ImportClosure

/-- One `lean_lib` or `lean_exe` of the package, as Lake declares it. -/
structure Decl where
  isLib : Bool
  isDefault : Bool
  name : String
  srcDir : String
  /-- Modules the target builds: a library's `one` globs, an exe's root. -/
  roots : List String
  /-- Module prefixes of a library's `submodules` / `andSubmodules` globs. -/
  trees : List String := []
deriving Repr, BEq

/-- `lib|1|NAME|SRCDIR|one:A,tree:B` (the form the Lake script passes). -/
def Decl.parse (s : String) : Option Decl :=
  match s.splitOn "|" with
  | [k, d, name, srcDir, spec] =>
    let parts := (spec.splitOn ",").filter (· != "")
    let pick (tag : String) := parts.filterMap fun p =>
      if p.startsWith tag then some (p.drop tag.length).toString else none
    if (k == "lib" || k == "exe") && (d == "0" || d == "1") then
      some { isLib := k == "lib", isDefault := d == "1", name, srcDir,
             roots := pick "one:", trees := pick "tree:" }
    else none
  | _ => none

#guard Decl.parse "lib|0|Tests.X|.|one:Tests.X,one:Tests.X.Y" ==
  some { isLib := true, isDefault := false, name := "Tests.X", srcDir := ".", roots := ["Tests.X", "Tests.X.Y"] }
#guard Decl.parse "exe|1|collect-stats|tools|one:CollectStats" ==
  some { isLib := false, isDefault := true, name := "collect-stats", srcDir := "tools", roots := ["CollectStats"] }
#guard Decl.parse "exe|2|x|.|one:X" == none

/-- A file outside the default targets, the non-default target that builds it,
and the CI step that builds that target. -/
structure Allowed where
  file : String
  target : String
  ciStep : String

def allowed : List Allowed := [
  ⟨"Tests/Main/Runner.lean", "tests", "test-coverage.yml `Build parser and test tools` (`lake build … tests …`)"⟩,
  ⟨"Demo/Runner.lean", "demo", "test-coverage.yml `Build parser and test tools` (`lake build … demo …`)"⟩,
  ⟨"Tests/LimitTests/Runner.lean", "limittests", "test-coverage.yml `Build parser and test tools` (`lake build … limittests …`)"⟩,
  ⟨"Scripts/Main/DeadCensus.lean", "scripts-dead-census", "test-coverage.yml `lake run dead-census -- --check`"⟩,
  ⟨"Scripts/Dead/Census.lean", "scripts-dead-census", "test-coverage.yml `lake run dead-census -- --check`"⟩,
  ⟨"tools/CollectStats.lean", "collect-stats", "test-coverage.yml `lake exe collect-stats --emit-lean`"⟩,
  ⟨"tools/ExtractSpecExamples.lean", "extractSpecExamples", "no CI step: built by this gate only"⟩]

/-- A file no target builds, with the reason. -/
structure Unbuilt where
  file : String
  reason : String

def knownUnbuilt : List Unbuilt := []

/-- Shrink-only: lower it with the list, never raise it. -/
def maxKnownUnbuilt : Nat := 0

#guard knownUnbuilt.length ≤ maxKnownUnbuilt
#guard maxKnownUnbuilt ≤ 0

/-- Tracked paths the gate does not judge: the Lake configuration itself and
the `doc/` package, which has its own `lakefile.toml` and its own CI build. -/
def excluded (p : String) : Bool :=
  p == "lakefile.lean" || p == "suite/lakefile.lean" || p.startsWith "doc/"

/-- The source path of module `m` under `srcDir`. -/
def srcOf (srcDir m : String) : String :=
  (if srcDir == "." || srcDir == "" then "" else srcDir ++ "/") ++ pathOf m ++ ".lean"

/-- The module of tracked file `p`.  Under a source directory `d` of some target it is
the path below `d` when a target with that `srcDir` roots it there, or when no
target of the package directory names a module `d.…`; otherwise (a directory that
is both a `srcDir` and a module prefix, as `Tests/`) it is the path from the
package directory. -/
def moduleIn (decls : List Decl) (p : String) : String :=
  let dirs := (decls.map (·.srcDir)).eraseDups.filter fun d => d != "." && d != ""
  match dirs.find? fun d => p.startsWith (d ++ "/") with
  | none => moduleOf p
  | some d =>
    let bare := moduleOf (p.drop (d.length + 1)).toString
    let pre := moduleOf (d ++ ".lean") ++ "."
    let rooted := decls.any fun x => x.srcDir == d && x.roots.contains bare
    let shared := decls.any fun x => (x.srcDir == "." || x.srcDir == "") &&
      (x.roots ++ x.trees).any (·.startsWith pre)
    if rooted || !shared then bare else moduleOf p

-- A directory that is a `srcDir` of one target and a module prefix of another.
#guard [moduleIn [{ isLib := false, isDefault := true, name := "x", srcDir := "T", roots := ["X"] },
      { isLib := true, isDefault := true, name := "T.A", srcDir := ".", roots := ["T.A"] }],
    moduleIn [{ isLib := false, isDefault := true, name := "x", srcDir := "tools", roots := ["X"] }]].map
    (fun f => ["T/X.lean", "T/A.lean", "T/A/B.lean", "tools/Y.lean", "U/V.lean"].map f) ==
  [["X", "T.A", "T.A.B", "tools.Y", "U.V"], ["T.X", "T.A", "T.A.B", "Y", "U.V"]]

/-- The modules `d` builds before imports: its roots, and every tracked file
strictly under one of its trees (`andSubmodules` passes the parent as a root). -/
def Decl.seeds (d : Decl) (mods : List String) : List String :=
  d.roots ++ mods.filter fun m => d.trees.any fun t => m.startsWith (t ++ ".")

-- A `submodules` glob does not build its parent module.
#guard ({ isLib := true, isDefault := true, name := "X", srcDir := ".", roots := [], trees := ["X"] } : Decl).seeds
  ["X", "X.A", "XY"] == ["X.A"]

/-- Closure of `seeds` over `imports`, following only modules of the package
(`own`); `none` = no header.  Returns (reached, reached without a header). -/
partial def reach {M : Type → Type} [Monad M] (imports : String → M (Option (Array String)))
    (own : String → Bool) (frontier : List String) (seen missing : Array String := #[])
    : M (Array String × Array String) := do
  match frontier with
  | [] => pure (seen, missing)
  | m :: rest =>
    if seen.contains m then reach imports own rest seen missing
    else
      match ← imports m with
      | none => reach imports own rest (seen.push m) (missing.push m)
      | some imps => reach imports own (imps.toList.filter own ++ rest) (seen.push m) missing

/-- The gate's judgement, pure in the file list, the declarations and the
import function. -/
def judge {M : Type → Type} [Monad M] (imports : String → M (Option (Array String)))
    (files : List String) (decls : List Decl)
    (allowed : List Allowed := allowed) (known : List Unbuilt := knownUnbuilt) :
    M (Array String) := do
  let files := files.filter (!excluded ·)
  let mods := files.map (moduleIn decls)
  let own := fun m => mods.contains m
  let seedsOf := fun (ds : List Decl) => ds.flatMap (·.seeds mods)
  let (built, noHeader) ← reach imports own (seedsOf (decls.filter (·.isDefault)))
  let mut out : Array String := #[]
  for m in noHeader do
    out := out.push s!"missing header (reached from a default target, no .olean; run `lake build`): {m}"
  -- per allow-listed target, its own closure
  let mut viaTarget : List (String × Array String) := []
  for t in (allowed.map (·.target)).eraseDups do
    match decls.find? (·.name == t) with
    | none => out := out.push s!"allow-list names a target Lake does not declare: {t}"
    | some d =>
      if d.isDefault then out := out.push s!"allow-list target is a default target, drop its entries: {t}"
      let (r, miss) ← reach imports own (d.seeds mods)
      for m in miss do
        if !built.contains m then
          out := out.push s!"missing header (reached from `{t}`, no .olean; run `lake build {t}`): {m}"
      viaTarget := (t, r) :: viaTarget
  let viaAllowed := fun (m : String) => allowed.any fun a =>
    (viaTarget.find? (·.1 == a.target)).any (·.2.contains m)
  -- every root of every library
  for d in decls.filter (·.isLib) do
    for r in d.roots do
      if !built.contains r && !viaAllowed r then
        out := out.push s!"unreached root `{r}` of lean_lib `{d.name}`: no default target imports it, so nothing compiles it"
  -- every tracked file
  for (p, m) in files.zip mods do
    if built.contains m then
      if allowed.any (·.file == p) then
        out := out.push s!"allow-list entry is built by a default target, remove it: {p}"
      if known.any (·.file == p) then
        out := out.push s!"known-unbuilt entry is built by a default target, remove it: {p}"
    else if let some a := allowed.find? (·.file == p) then
      if !(viaTarget.find? (·.1 == a.target)).any (·.2.contains m) then
        out := out.push s!"allow-listed file is not in the closure of its target `{a.target}`: {p}"
    else if !known.any (·.file == p) then
      if !(decls.any fun d => d.isLib && d.roots.contains m) then
        out := out.push s!"unbuilt file (no default target reaches it; import it from one, or delete it): {p}"
  for a in allowed do
    if !files.contains a.file then out := out.push s!"allow-list entry names no tracked file, remove it: {a.file}"
  for u in known do
    if !files.contains u.file then out := out.push s!"known-unbuilt entry names no tracked file, remove it: {u.file}"
  return out

/-! ## Adversarial instances (item 882), over a model import table -/

private def model (tbl : List (String × List String)) (m : String) : Id (Option (Array String)) :=
  pure ((tbl.find? (·.1 == m)).map (·.2.toArray))

private def libA : Decl := { isLib := true, isDefault := false, name := "T.A", srcDir := ".", roots := ["T.A"] }
private def exeA : Decl := { isLib := false, isDefault := true, name := "a", srcDir := ".", roots := ["T.A.Runner"] }
private def tblA : List (String × List String) :=
  [("T.A", ["Init"]), ("T.A.Runner", ["T.A"]), ("T.A.Fold", ["T.A"])]

-- the library reached through its default exe: clean
#guard Id.run (judge (model tblA) ["T/A.lean", "T/A/Runner.lean"] [libA, exeA] [] []) == #[]
-- item 869's shape: a second root of the non-default library that the exe does not import
#guard Id.run (judge (model tblA) ["T/A.lean", "T/A/Runner.lean", "T/A/Fold.lean"]
    [{ libA with roots := ["T.A", "T.A.Fold"] }, exeA] [] []) ==
  #["unreached root `T.A.Fold` of lean_lib `T.A`: no default target imports it, so nothing compiles it"]
-- the same once the runner imports it: clean
#guard Id.run (judge (model [("T.A", []), ("T.A.Runner", ["T.A.Fold"]), ("T.A.Fold", ["T.A"])])
    ["T/A.lean", "T/A/Runner.lean", "T/A/Fold.lean"]
    [{ libA with roots := ["T.A", "T.A.Fold"] }, exeA] [] []) == #[]
-- a file in no target at all
#guard Id.run (judge (model tblA) ["T/A.lean", "T/A/Runner.lean", "T/Stray.lean"] [libA, exeA] [] []) ==
  #["unbuilt file (no default target reaches it; import it from one, or delete it): T/Stray.lean"]
-- the same on the known-unbuilt list: clean; once reached, the entry must go
#guard Id.run (judge (model tblA) ["T/A.lean", "T/A/Runner.lean", "T/Stray.lean"] [libA, exeA] []
    [⟨"T/Stray.lean", "no target"⟩]) == #[]
#guard Id.run (judge (model tblA) ["T/A.lean", "T/A/Runner.lean"] [libA, exeA] []
    [⟨"T/A.lean", "no target"⟩]) == #["known-unbuilt entry is built by a default target, remove it: T/A.lean"]
#guard Id.run (judge (model tblA) ["T/A.lean", "T/A/Runner.lean"] [libA, exeA] []
    [⟨"T/Gone.lean", "no target"⟩]) == #["known-unbuilt entry names no tracked file, remove it: T/Gone.lean"]
-- a non-default exe: its root is unbuilt unless allow-listed against that target
private def exeB : Decl := { isLib := false, isDefault := false, name := "b", srcDir := "tools", roots := ["B"] }
#guard Id.run (judge (model (("B", ["T.A"]) :: tblA)) ["T/A.lean", "T/A/Runner.lean", "tools/B.lean"]
    [libA, exeA, exeB] [] []) ==
  #["unbuilt file (no default target reaches it; import it from one, or delete it): tools/B.lean"]
#guard Id.run (judge (model (("B", ["T.A"]) :: tblA)) ["T/A.lean", "T/A/Runner.lean", "tools/B.lean"]
    [libA, exeA, exeB] [⟨"tools/B.lean", "b", "ci"⟩] []) == #[]
#guard Id.run (judge (model (("B", ["T.A"]) :: tblA)) ["T/A.lean", "T/A/Runner.lean", "tools/B.lean"]
    [libA, exeA, exeB] [⟨"tools/B.lean", "c", "ci"⟩] []) ==
  #["allow-list names a target Lake does not declare: c",
    "allow-listed file is not in the closure of its target `c`: tools/B.lean"]
-- a reached module with no header is a failure, not a pass
#guard Id.run (judge (model [("T.A.Runner", ["T.A"])]) ["T/A.lean", "T/A/Runner.lean"] [libA, exeA] [] []) ==
  #["missing header (reached from a default target, no .olean; run `lake build`): T.A"]

end Scripts.Lean.BuildClosure
