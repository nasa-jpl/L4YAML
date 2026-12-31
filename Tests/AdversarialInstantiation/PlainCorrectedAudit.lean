import Tests.Guards
import Tests.AdversarialInstantiation.PlainCorrectedTie
import Tests.AdversarialInstantiation.ContentAllowedRows
import Tests.AdversarialInstantiation.ScalarPropRows
import Tests.AdversarialInstantiation.IndentOpenRows
import Tests.AdversarialInstantiation.PlainReadingClasses
import Tests.AdversarialInstantiation.PlainBlankRows
/-! Item 1019: which row functions of items 1009, 1013, 966, 1014 and 1015 evaluate the constant their entry
states.  Read off the compiled environment: a row evaluates a constant only if the constant is among those its
definition reaches, and a tie is a lemma whose statement names the constant beside a row or mirror constant. -/
open Lean
namespace Tests.AdversarialInstantiation.P1019A

/-- the test-tree constants a definition reaches -/
def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  for _ in [0:200000] do
    match todo with
    | [] => break
    | n :: r =>
      todo := r
      if !seen.contains n then
        seen := seen.insert n
        if let some ci := env.find? n then
          let us := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ ci.type.getUsedConstants
          todo := us.toList.filter (fun m => (`Tests).isPrefixOf m || (`L4YAML.Tests).isPrefixOf m) ++ todo
  return seen

/-- each row function with the constants its entry states -/
def pairs : List (Name × List Name) := [
  (`Tests.AdversarialInstantiation.P1009C.sideRow,
    [`Pick, `RouteA, `BlankDone, `KeyStop, `ValStart, `KeySaved, `LevelsCut, `KeysKept, `Behind].map
      (`L4YAML.Tests.Guards.PlainSides ++ ·)),
  (`Tests.AdversarialInstantiation.P1009B.blankRow, [`L4YAML.Tests.Guards.PlainSides.BlankDone]),
  (`Tests.AdversarialInstantiation.P1009.classRow, [`L4YAML.Tests.Guards.PlainSides.Pick]),
  (`Tests.AdversarialInstantiation.P1015R.stepRow,
    [`KeyStop, `KeySaved, `LevelsCut, `KeysKept, `Behind].map (`L4YAML.Tests.Guards.PlainSides ++ ·)),
  (`Tests.AdversarialInstantiation.P1015R.valRow, [`L4YAML.Tests.Guards.PlainSides.ValStart]),
  (`Tests.AdversarialInstantiation.P1014.openRow, [`L4YAML.Tests.Guards.IndentOpen.IndOpen]),
  (`Tests.AdversarialInstantiation.P1014.preRow, [`L4YAML.Tests.Guards.IndentOpen.PreInd]),
  (`Tests.AdversarialInstantiation.P1013.reading,
    [`PropBar, `PropCut, `IndentBar].map (`L4YAML.Tests.Guards.ScalarReadSkeleton ++ ·)),
  (`Tests.AdversarialInstantiation.P966.row,
    [`L4YAML.Tests.Guards.OwedStepFacts.content_allowed_ns, `L4YAML.Tests.Guards.OwedStepFacts.content_allowed,
     `L4YAML.Tests.Guards.OwedStatement.Cursor]),
  (`Tests.AdversarialInstantiation.P1019R.stepRow,
    [`L4YAML.Tests.Guards.PlainSides.KeySaved, `L4YAML.Tests.Guards.PlainSidesCorrected.KeySavedE,
     `L4YAML.Tests.Guards.PlainSidesCorrected.StaysOnLine, `L4YAML.Tests.Guards.PlainSidesCorrected.StopNoEntry,
     `L4YAML.Tests.Guards.PlainSidesCorrected.StopNoLine, `L4YAML.Tests.Guards.PlainSidesCorrected.EndNoEntry])]

/-- `[pairs, names found in the environment, pairs whose row reaches its constant]` and the lemmas naming a stated
constant beside a row or mirror constant -/
def audit : MetaM (List Nat × List Name) := do
  let env ← getEnv
  let ps := pairs.flatMap fun (r, cs) => cs.map fun c => (r, c)
  let found := ps.filter fun (r, c) => env.contains r && env.contains c
  let hit := ps.filter fun (r, c) => (reach env r).contains c
  let cs := (ps.map (·.2)).eraseDups
  let mut ties : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      let us := ci.type.getUsedConstants
      if us.any cs.contains && us.any fun m =>
          (`Tests.AdversarialInstantiation).isPrefixOf m || (`Tests.TraceEnum).isPrefixOf m then
        ties := ties.push n
  return ([ps.length, found.length, hit.length], ties.qsort (·.toString < ·.toString) |>.toList)

/--
info: ([31, 31, 0],
  [`Tests.AdversarialInstantiation.P1019T.keySavedE_of_row, `Tests.AdversarialInstantiation.P1019T.keySaved_of_row])
-/
#guard_msgs in
#eval audit

/-- every lemma of the item's modules, and the axioms other than the standard three among those it depends on -/
def itemAxioms : CoreM (List (Name × List Name)) := do
  let env ← getEnv
  let mods := [`Tests.Guards.Proofs.PlainSidesCorrected, `Tests.AdversarialInstantiation.PlainCorrectedRows,
    `Tests.AdversarialInstantiation.PlainCorrectedTie, `Tests.AdversarialInstantiation.PlainCorrectedCollect]
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut out : Array (Name × List Name) := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if !n.isInternalDetail then
        if let some ix := env.getModuleIdxFor? n then
          if mods.contains env.header.moduleNames[ix.toNat]! then
            out := out.push (n, (← collectAxioms n).toList.filter (!std.contains ·))
  return (out.qsort (·.1.toString < ·.1.toString)).toList

run_cmd Lean.Elab.Command.liftCoreM do
  let l ← itemAxioms
  logInfo m!"ITEM-AXIOMS {l.length} lemmas, outside the standard three: {(l.filter (!·.2.isEmpty))}; {l.map (·.1)}"
  -- 14 until item 1049 deleted `PlainSidesCorrected.valStartR_of`, vacuous on the refuted `ValStart`: 13
  unless l.length == 13 && l.all (·.2.isEmpty) do throwError "item 1019: a lemma count or an axiom moved"

end Tests.AdversarialInstantiation.P1019A
