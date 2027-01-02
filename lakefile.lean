import Lake
open Lake DSL

/-- Link CTranslate2 into L4YAML binaries only on explicit request
    (`lake build -Kleancopilot=on`) — needed only if an exe/dynlib of THIS package
    imports LeanCopilot. Interactive `suggest_tactics` in the editor does NOT need
    it (LeanCopilot's own precompiled module dynlibs carry the FFI); linking it
    unconditionally gives every exe a runtime dependency on libctranslate2.so.4
    (+ GLIBCXX_3.4.30 via the pixi env), breaking them outside `pixi run`. Only
    meaningful when LeanCopilot is enabled — see the gated `require` below. -/
def leanCopilotLinkArgs : Array String :=
  if (get_config? leancopilot).isSome then
    #["-L./.lake/packages/LeanCopilot/.lake/build/lib", "-lctranslate2"]
  else
    #[]

package L4YAML where
  version := v!"0.7.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
  moreLinkArgs := leanCopilotLinkArgs

-- LeanCopilot is required only when the `L4YAML_LEANCOPILOT` environment variable is
-- set, which `pixi.toml`'s `[activation.env]` does automatically. So it is available
-- inside the pixi env (interactive proving, `pixi run`) but absent in CI, which never
-- activates pixi and thus resolves a clean, toolchain-matched dependency set (no
-- LeanCopilot / aesop / batteries pulled in one Lean minor ahead of this project's
-- pin). See README.md → "LeanCopilot". We gate on an env var, not a `-K` flag, because
-- the VS Code Lean extension forwards `lean4.serverArgs` to `lean --server` after
-- lake's `--` (so `-K` never reaches lake config) while the server does inherit the
-- process environment. `unsafeBaseIO` reads the var at configuration time (`meta if`
-- needs a pure `Bool`; the `(← IO.getEnv …)` form does not elaborate); Lake caches the
-- config, so toggling it takes `lake -R` / a server restart to re-read.
-- LeanCopilot has no `v4.37.0` tag; `v4.37.1` declares Lean v4.37.1, so update it only
-- with `lake update --keep-toolchain LeanCopilot` or Lake raises `lean-toolchain`.
meta if (unsafeBaseIO (IO.getEnv "L4YAML_LEANCOPILOT")).isSome then
require LeanCopilot from git
  "https://github.com/lean-dojo/LeanCopilot.git" @ "v4.37.1"

require importGraph from git
  "https://github.com/leanprover-community/import-graph" @ "v4.37.0"

require DocGen4 from git
  "https://github.com/leanprover/doc-gen4.git" @ "v4.37.0"


@[default_target]
lean_lib L4YAML where
  -- Ratchet: every file of this library carries a `module` header (242/242), and
  -- this makes Lake refuse a new one that does not.  It reports on the IMPORTER
  -- side too, so the test libraries that still hold legacy census files opt out
  -- with `allowNonModules` below -- see TODO/l4yaml-module-system.md for why those
  -- 48 files stay legacy.
  requiresModuleSystem := true
  -- The proof of `parse_iff_grammar` is a root of its own: `import L4YAML` does not load it.
  roots := #[`L4YAML, `L4YAML.Proofs.GrammarEquivalence]

/-! The executables below are compiled from `Tests/*.lean` as top-level modules (`srcDir`),
so this package builds no `Tests.*` module: the nested package `suite/` builds those, and
`LEAN_PATH` resolves a module's first component in one package's build directory only. -/

@[default_target]
lean_exe tryparse where
  srcDir := "Tests"
  root := `TryParse

@[default_target]
lean_exe «l4yaml-event» where
  srcDir := "Tests"
  root := `EmitEvents

@[default_target]
lean_exe «l4yaml-json» where
  srcDir := "Tests"
  root := `EmitJson

@[default_target]
lean_exe «l4yaml-event-ix» where
  srcDir := "Tests"
  root := `EmitEventsIx

@[default_target]
lean_exe «l4yaml-json-ix» where
  srcDir := "Tests"
  root := `EmitJsonIx

@[default_target]
lean_exe tryscan where
  srcDir := "Tests"
  root := `TryScan

-- l4yaml-fmt: whitespace-only column aligner for block-mapping values
-- (see L4YAML/Output/Align.lean).
@[default_target]
lean_exe «l4yaml-fmt» where
  srcDir := "Tests"
  root := `L4YamlFmt

@[default_target]
lean_exe tryroundtrip where
  srcDir := "Tests"
  root := `TryRoundTrip

@[default_target]
lean_exe trydump where
  srcDir := "Tests"
  root := `TryDump

/-! The test suite, guards, censuses, gate and test executables live in the nested
package `suite/` (`suite/lakefile.lean`), which requires this one by path: a project
that requires `L4YAML` neither sees nor builds them.  `lake -d suite build` is the full
build; `lake -d suite exe <name>` runs a test executable.  Every `lake run <name>` below
forwards to the script of the same name in `suite/`, so the gates run from the repository
root as before. -/

/-- `lake -d suite run <name> ARGS`, in the caller's working directory; the exit status is the
script's. -/
def runSuiteScript (root : System.FilePath) (name : String) (args : List String) : IO UInt32 := do
  let child ← IO.Process.spawn
    { cmd := "lake", args := #["-d", (root / "suite").toString, "run", name] ++ args.toArray }
  child.wait

script «check-scripts-lean» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-scripts-lean" args

script «check-theorem-keyword» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-theorem-keyword" args

script «check-import-closure» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-import-closure" args

script «check-build-closure» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-build-closure" args

script «check-reflection-index» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-reflection-index" args

script «check-doc-graphs» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-doc-graphs" args

script «check-closure-log» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-closure-log" args

script «check-serialization-proofs» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-serialization-proofs" args

script «docs-nav» (args) do
  runSuiteScript (← getWorkspace).root.dir "docs-nav" args

script «census-dashboard» (args) do
  runSuiteScript (← getWorkspace).root.dir "census-dashboard" args

script «pack-census» (args) do
  runSuiteScript (← getWorkspace).root.dir "pack-census" args

script «drop-sweep» (args) do
  runSuiteScript (← getWorkspace).root.dir "drop-sweep" args

script «ledger-diff» (args) do
  runSuiteScript (← getWorkspace).root.dir "ledger-diff" args

script «gen-traceof» (args) do
  runSuiteScript (← getWorkspace).root.dir "gen-traceof" args

script «punt-price» (args) do
  runSuiteScript (← getWorkspace).root.dir "punt-price" args

script «price» (args) do
  runSuiteScript (← getWorkspace).root.dir "price" args

script «restate» (args) do
  runSuiteScript (← getWorkspace).root.dir "restate" args

script «verify-spec-annotations» (args) do
  runSuiteScript (← getWorkspace).root.dir "verify-spec-annotations" args

script «cross-lang-compare» (args) do
  runSuiteScript (← getWorkspace).root.dir "cross-lang-compare" args

script «test-reports» (args) do
  runSuiteScript (← getWorkspace).root.dir "test-reports" args

script «matrix-score» (args) do
  runSuiteScript (← getWorkspace).root.dir "matrix-score" args

script «check-hygiene» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-hygiene" args

script «svg-objects» (args) do
  runSuiteScript (← getWorkspace).root.dir "svg-objects" args

script «html-merge» (args) do
  runSuiteScript (← getWorkspace).root.dir "html-merge" args

script «html-to-pdf» (args) do
  runSuiteScript (← getWorkspace).root.dir "html-to-pdf" args

script «flip-beta5» (args) do
  runSuiteScript (← getWorkspace).root.dir "flip-beta5" args

script «beta5-arms» (args) do
  runSuiteScript (← getWorkspace).root.dir "beta5-arms" args

script «beta5-map» (args) do
  runSuiteScript (← getWorkspace).root.dir "beta5-map" args

script «check-gate-vocab» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-gate-vocab" args

script «capstone-path» (args) do
  runSuiteScript (← getWorkspace).root.dir "capstone-path" args

script «dead-census» (args) do
  runSuiteScript (← getWorkspace).root.dir "dead-census" args

script «check-pack-births» (args) do
  runSuiteScript (← getWorkspace).root.dir "check-pack-births" args

script «run-all-tests» (args) do
  runSuiteScript (← getWorkspace).root.dir "run-all-tests" args
