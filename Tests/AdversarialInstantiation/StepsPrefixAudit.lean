import Tests.AdversarialInstantiation
import Tests.AdversarialInstantiation.StepsPrefix
import Tests.AdversarialInstantiation.AboveLeftPrice
import Tests.AdversarialInstantiation.AboveLeftRows
import Tests.AdversarialInstantiation.AheadRestCheck
import Tests.AdversarialInstantiation.AheadRestClasses
import Tests.AdversarialInstantiation.AheadRestNoColon
import Tests.AdversarialInstantiation.AheadRestNoColonCollect
import Tests.AdversarialInstantiation.AheadRestRefused
import Tests.AdversarialInstantiation.AheadRestSideCollect
import Tests.AdversarialInstantiation.AheadRestSideRows
import Tests.AdversarialInstantiation.AheadRestWitness
import Tests.AdversarialInstantiation.AliasRest
import Tests.AdversarialInstantiation.CloseKeyLineRows
import Tests.AdversarialInstantiation.CompactBehindProp
import Tests.AdversarialInstantiation.CompactCopies
import Tests.AdversarialInstantiation.ContentAliasPrice
import Tests.AdversarialInstantiation.ContentAllowedRows
import Tests.AdversarialInstantiation.ContentDedent
import Tests.AdversarialInstantiation.ContentLeftBuild
import Tests.AdversarialInstantiation.ContentLeftPrice
import Tests.AdversarialInstantiation.ContentPropExcess
import Tests.AdversarialInstantiation.ContentRest
import Tests.AdversarialInstantiation.ContentRestClassesPrice
import Tests.AdversarialInstantiation.ContentRestClassesRows
import Tests.AdversarialInstantiation.ContentRestPrice
import Tests.AdversarialInstantiation.ContentRestSkeleton
import Tests.AdversarialInstantiation.ContentRightPrice
import Tests.AdversarialInstantiation.ContentStayProp
import Tests.AdversarialInstantiation.ContentTransportsPrice
import Tests.AdversarialInstantiation.ContentTransportsRows
import Tests.AdversarialInstantiation.DoubleQuotedBareRows
import Tests.AdversarialInstantiation.FlowWalkPrice
import Tests.AdversarialInstantiation.FlowWalkProof
import Tests.AdversarialInstantiation.FoldStep
import Tests.AdversarialInstantiation.HeadPeelBareRows
import Tests.AdversarialInstantiation.HereBlockRows
import Tests.AdversarialInstantiation.HereDirectiveRows
import Tests.AdversarialInstantiation.IndentOpenCollect
import Tests.AdversarialInstantiation.IndentOpenRows
import Tests.AdversarialInstantiation.KeyAtSavedRows
import Tests.AdversarialInstantiation.KeyRunIndex
import Tests.AdversarialInstantiation.KeyRunRows
import Tests.AdversarialInstantiation.KeySlot
import Tests.AdversarialInstantiation.KeySlotStep
import Tests.AdversarialInstantiation.LeadingCharRows
import Tests.AdversarialInstantiation.NodeWalkRows
import Tests.AdversarialInstantiation.OnePropertyKey
import Tests.AdversarialInstantiation.OwedEmptyKey
import Tests.AdversarialInstantiation.OwedLeafCensus
import Tests.AdversarialInstantiation.OwedRestatement
import Tests.AdversarialInstantiation.OwedSeedPrice
import Tests.AdversarialInstantiation.OwedSeedProof
import Tests.AdversarialInstantiation.PerSiteRows
import Tests.AdversarialInstantiation.PlainBlankRows
import Tests.AdversarialInstantiation.PlainCorrectedCollect
import Tests.AdversarialInstantiation.PlainCorrectedRows
import Tests.AdversarialInstantiation.PlainCorrectedTie
import Tests.AdversarialInstantiation.PlainKeySharedCollect
import Tests.AdversarialInstantiation.PlainKeySharedRows
import Tests.AdversarialInstantiation.PlainReadingClasses
import Tests.AdversarialInstantiation.PlainSideRows
import Tests.AdversarialInstantiation.PlainSidesCollect
import Tests.AdversarialInstantiation.PlainWalkRows
import Tests.AdversarialInstantiation.PropAcrossLine
import Tests.AdversarialInstantiation.PropFactsRows
import Tests.AdversarialInstantiation.PropRunFullCollect
import Tests.AdversarialInstantiation.PropWalkRows
import Tests.AdversarialInstantiation.QuotedPropRows
import Tests.AdversarialInstantiation.RunCrossBody
import Tests.AdversarialInstantiation.SavedOnLineRows
import Tests.AdversarialInstantiation.ScalarBareCollect
import Tests.AdversarialInstantiation.ScalarBareRows
import Tests.AdversarialInstantiation.ScalarPropCollect
import Tests.AdversarialInstantiation.ScalarPropRows
import Tests.AdversarialInstantiation.ScalarReadRows
import Tests.AdversarialInstantiation.ScalarSkeletonRows
import Tests.AdversarialInstantiation.SingleQuotedBareRows
import Tests.AdversarialInstantiation.SlotTokenRows
import Tests.AdversarialInstantiation.SpKeyRows
import Tests.AdversarialInstantiation.StartAtStreamRows
import Tests.AdversarialInstantiation.StartRestRows
import Tests.AdversarialInstantiation.StepsPrefixCollect
import Tests.AdversarialInstantiation.StepsPrefixRows
import Tests.AdversarialInstantiation.StrictRightRows
import Tests.AdversarialInstantiation.SuffixKeyRows
import Tests.AdversarialInstantiation.TailPeelRows
import Tests.AdversarialInstantiation.TokenSurfSample
import Tests.AdversarialInstantiation.TraceSidePrice
/-! Item 1020: which landed sweeps take their scanner states from `P930.steps`, read off the compiled environment.
A row function is covered by `P1020.steps_prefix` when its definition names `P930.steps`; a definition that makes a
scanner state from an input itself (`ScannerState.mk'`, a `scanSeed`, a `stepN`) and does not reach `P930.steps` is
not.  The modules read are those this file imports: every module of `Tests/AdversarialInstantiation/` but the
executables' roots, whose root-level `main`s cannot be imported together (`CompactCopies` brings `ScanSweep`'s). -/
open Lean
namespace Tests.AdversarialInstantiation.P1020A

/-- a module of the test tree or of the `parse_iff_grammar` proof, which left it for the library on 2027-01-02 -/
def inProof (m : Name) : Bool := (`Tests).isPrefixOf m || (`L4YAML.Proofs.GrammarEquivalence).isPrefixOf m

def target : Name := `Tests.AdversarialInstantiation.P930.steps

/-- the constants that make a scanner state from an input -/
def sources : List Name := [``L4YAML.Scanner.ScannerState.mk',
  ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed, ``L4YAML.Tests.Guards.OwedStepSplit.stepN]

def modOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun ix => env.header.moduleNames[ix.toNat]!).getD .anonymous

def used (ci : ConstantInfo) : Array Name :=
  ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ ci.type.getUsedConstants

/-- the definitions of the test tree that reach one of `roots` without passing through `cut`, by the reversed use
graph -/
def reaching (env : Environment) (roots : List Name) (cut : List Name) : NameSet := Id.run do
  let mut rev : NameMap (List Name) := {}
  for (n, ci) in env.constants.toList do
    if inProof (modOf env n) && !cut.contains n then
      for u in used ci do rev := rev.insert u (n :: (rev.find? u).getD [])
  let mut seen : NameSet := {}
  let mut todo := roots
  for _ in [0:4000000] do
    match todo with
    | [] => break
    | n :: r =>
      todo := r
      if !seen.contains n then
        seen := seen.insert n
        todo := (rev.find? n).getD [] ++ todo
  return seen

def short (n : Name) : String := (n.toString.replace "Tests.AdversarialInstantiation." "").replace "Tests.AdversarialInstantiation" "(root file)"

/-- per module of `Tests/AdversarialInstantiation/`, its definitions (lemmas and compiler-made names aside) as
`(reaching P930.steps only, reaching it and a source of their own, reaching a source of their own only)`; and the
lemmas whose statement names `P930.steps` -/
def audit : CoreM (List (String × Nat × Nat × Nat) × List Name) := do
  let env ← getEnv
  let viaSteps := reaching env [target] []
  let viaOwn := reaching env sources [target]
  let all := (env.constants.toList.filter fun (n, ci) => n != target && !n.isInternalDetail &&
    !(ci matches .thmInfo _) && inProof (modOf env n)).map (·.1)
  let ms := (all.map (modOf env)).eraseDups.toArray.qsort (·.toString < ·.toString) |>.toList
  let rows := ms.map fun m =>
    let ds := all.filter (modOf env · == m)
    let c (p : Name → Bool) := (ds.filter p).length
    (short m, c (fun n => viaSteps.contains n && !viaOwn.contains n), c (fun n => viaSteps.contains n && viaOwn.contains n),
      c (fun n => !viaSteps.contains n && viaOwn.contains n))
  let ties := (env.constants.toList.filter fun (_, ci) => ci matches .thmInfo _ &&
    ci.type.getUsedConstants.contains target).map (·.1)
  return (rows, ties.toArray.qsort (·.toString < ·.toString) |>.toList)

run_cmd Lean.Elab.Command.liftCoreM do
  let (rows, t) ← audit
  let cov := rows.filter fun (_, a, b, _) => a + b > 0
  let own := rows.filter fun (_, a, b, c) => a + b == 0 && c > 0
  let none := rows.filter fun (_, a, b, c) => a + b + c == 0
  logInfo m!"READ {rows.length} modules\nCOVERED {cov.length} {cov}\nOWN {own.length} {own}\nNEITHER {none.length}\nTIES {t}"
  unless (rows.length, cov.length, own.length, none.length) == (144, 52, 36, 56) &&  -- 2027-01-02: READ 142 → 144, NEITHER 54 → 56, the census halves split off the modules that moved into the library
      t == [`Tests.AdversarialInstantiation.P1020.steps_prefix] do
    throwError "item 1020: the list of covered sweeps moved"

/-- the item's lemmas, each by name, with the axioms it depends on -/
def itemAxioms : CoreM (List (Name × List Name)) := do
  let ns := [``Tests.AdversarialInstantiation.P1020.forIn_inv, ``Tests.AdversarialInstantiation.P1020.seed_eq,
    ``Tests.AdversarialInstantiation.P1020.steps_prefix]
  ns.mapM fun n => do return (n, (← collectAxioms n).toList.toArray.qsort (·.toString < ·.toString) |>.toList)

run_cmd Lean.Elab.Command.liftCoreM do
  let l ← itemAxioms
  let env ← getEnv
  logInfo m!"ITEM-AXIOMS {l}"
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  unless l.all (fun (n, ax) => env.find? n matches some (.thmInfo _) && ax.all std.contains) do
    throwError "item 1020: a lemma is not a lemma or depends on an axiom outside the standard three"
  -- every lemma of the item's proof module is one of the three checked
  let here := env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && (`Tests.AdversarialInstantiation.P1020).isPrefixOf n &&
    modOf env n == `Tests.AdversarialInstantiation.StepsPrefix
  unless here.length == 3 do throwError "item 1020: the proof module holds {here.map (·.1)}, 3 are checked"

end Tests.AdversarialInstantiation.P1020A
