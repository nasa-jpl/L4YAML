import Tests.AdversarialInstantiation.OwedSideAudit
import Tests.AdversarialInstantiation.LoopFactTie
/-! Item 1022: the axioms of the item's lemmas, by name; and the reading asked of the 29 modules item 1021 found
taking their states from `scanSeed` only: a `scanSeed i` state is a `ScanPrefix i` state by the constructor
`ScanPrefix.seed`, and what those modules step it by. -/
open Lean
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)
namespace Tests.AdversarialInstantiation.P1022A
open Tests.AdversarialInstantiation.P1020A Tests.AdversarialInstantiation.P1021A

/-- the seed is a scan prefix, by the constructor; it says nothing of a state stepped from it -/
lemma seed_prefix (i : String) : ScanPrefix i (scanSeed i) := .seed

/-- the 29 `scanSeed`-only modules: how many reach `scanNextToken` through the test tree without passing `P930.steps`
or `stepN`, and which do not -/
def seedSteps : CoreM (Nat × Nat × List String) := do
  let env ← getEnv
  let ms := ((← table).filter (·.2.1 == [false, true, false])).map (·.1)
  let r := reaching env [``L4YAML.Scanner.scanNextToken] [target, sources[2]!]
  let hit := ms.filter fun m => env.constants.toList.any fun (n, ci) =>
    short (modOf env n) == m && !(ci matches .thmInfo _) && r.contains n
  return (ms.length, hit.length, ms.filter (!hit.contains ·))

run_cmd Lean.Elab.Command.liftCoreM do
  let t ← seedSteps
  logInfo m!"SEED-STEPS {t}"
  unless t == (29, 28, ["Tests.Guards.Proofs.OwedSeedPrice"]) do throwError "item 1022: the seed modules' stepping moved"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let g := `L4YAML.Tests.Guards.PlainLoopFacts
  let clean := (["colon_stops", "loop_line", "safe_noBreak", "first_mid", "char_mid", "whites_mid", "entry_mid",
    "entries_mid", "oneLine_mid", "start_ne", "node_plain", "key_mid", "start_sepStop", "loop_colon", "char_not_white",
    "stop_head", "plain_at", "stays_on_line"].map fun x => g ++ Name.mkSimple x) ++
    (["staysOnLine_of_row", "endNoEntry_row", "not_endNoEntry_of_row"].map
      fun x => `Tests.AdversarialInstantiation.P1022T ++ Name.mkSimple x) ++ [``seed_prefix]
  let lib := ["end_no_entry"].map fun x => g ++ Name.mkSimple x
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← (clean ++ lib).mapM fun n => do return (n, (← collectAxioms n).toList)
  logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.filter (!std.contains ·))}"
  unless l.all (fun (n, _) => env.find? n matches some (.thmInfo _)) do throwError "item 1022: a lemma is not a lemma"
  unless (l.filter fun (n, _) => clean.contains n).all (fun (_, ax) => ax.all std.contains) do
    throwError "item 1022: a lemma depends on an axiom outside the standard three"
  -- `end_no_entry` reads the library's production of the plain scan, which carries the library's `native_decide`s
  unless (l.filter fun (n, _) => lib.contains n).all (fun (_, ax) => ax.all fun a => std.contains a ||
      ((a.toString.splitOn "L4YAML.Proofs.ScalarProduction.").length > 1 &&
        (a.toString.splitOn "._native.native_decide.").length > 1)) do
    throwError "item 1022: a lemma depends on an axiom outside the standard three and the library's ScalarProduction"
end Tests.AdversarialInstantiation.P1022A
