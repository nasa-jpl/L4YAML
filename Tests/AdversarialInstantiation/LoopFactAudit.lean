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

/-- the `scanSeed`-only modules (29 at the item, 30 on the base it landed on): how many reach `scanNextToken` through the test tree without passing `P930.steps`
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
  unless t == (30, 29, ["L4YAML.Proofs.GrammarEquivalence.OwedSeedPrice"]) do throwError "item 1022: the seed modules' stepping moved"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let g := `L4YAML.Tests.Guards.PlainLoopFacts
  let clean := (["colon_stops", "loop_line", "safe_noBreak", "first_mid", "char_mid", "whites_mid", "entry_mid",
    "entries_mid", "oneLine_mid", "start_ne", "node_plain", "key_mid", "start_sepStop", "loop_colon", "char_not_white",
    "stop_head", "plain_at", "stays_on_line", "no_key_of_line"].map fun x => g ++ Name.mkSimple x) ++
    (["staysOnLine_of_row", "endNoEntry_row", "not_endNoEntry_of_row", "endNoEntryR_row", "endNoEntryR_of"].map
      fun x => `Tests.AdversarialInstantiation.P1022T ++ Name.mkSimple x) ++ [``seed_prefix]
  let lib := ["end_no_entry", "end_no_entry_r", "key_end"].map fun x => g ++ Name.mkSimple x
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
/-! The `here × plain` leaf is `NodeWalkPrice.hereLeaf_plain_of`: four walks by the front of the state.  The bare
and the property walk hold `flowLevel = 0` in `Front.At` and `Arm.plain.At` as the walk's own hypothesis, so both
supply `stays_on_line` and `end_no_entry_r`; the two flow walks (`flowLevel ≠ 0`) supply neither. -/
section Leaf
open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.NodeWalkPrice
open L4YAML.Tests.Guards.PlainSidesCorrected L4YAML.Tests.Guards.PlainLoopFacts
variable {i : String} {s s' p : ScannerState} {c : Char}
example (path : ScanPrefix i s) (hk : Front.bare.At s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : Arm.plain.At p c s') : StaysOnLine i s s' ∧ EndNoEntryR i s s' :=
  ⟨stays_on_line path hk.1 hpre ha, end_no_entry_r path hk.1 hpre ha⟩
example (path : ScanPrefix i s) (hk : Front.prop.At s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : Arm.plain.At p c s') : StaysOnLine i s s' ∧ EndNoEntryR i s s' :=
  ⟨stays_on_line path hk.1 hpre ha, end_no_entry_r path hk.1 hpre ha⟩
example (hk : Front.flow.At s) : s.flowLevel ≠ 0 := hk.1
example (hk : Front.flowKey.At s) : s.flowLevel ≠ 0 := hk.1
end Leaf
end Tests.AdversarialInstantiation.P1022A
