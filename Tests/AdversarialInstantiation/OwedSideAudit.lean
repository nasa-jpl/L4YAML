import Tests.AdversarialInstantiation.StepsPrefixAudit
import Tests.AdversarialInstantiation.OwedSideTie
import Tests.AdversarialInstantiation.OwedSideCollect
/-! Item 1021: the 33 modules item 1020 lists as not covered by `P1020.steps_prefix`, sorted by the source their
definitions take scanner states from, off the compiled environment; and the axioms of the item's lemmas.  The
instrument (`P1021R.row`) reads `P930.steps` only and replaces the state source of none of them. -/
open Lean
namespace Tests.AdversarialInstantiation.P1021A
open Tests.AdversarialInstantiation.P1020A

/-- every use of `stepN` in the definition is `stepN k (scanSeed i)`, the shape `stepN_seed_prefix` covers -/
def seedOnly (ci : ConstantInfo) : Bool :=
  let e := ((ci.value? (allowOpaque := true)).getD ci.type).replace fun x =>
    if x.isAppOfArity sources[2]! 2 && (x.getArg! 1).isAppOf sources[1]! then some (.lit (.natVal 0)) else none
  !(e.getUsedConstants.contains sources[2]!)

/-- per module: which of `ScannerState.mk'`, `scanSeed`, `stepN` a definition of it reaches through the test tree
without passing `P930.steps` or another of the three; and, for `stepN`, whether its own uses are all from `scanSeed` -/
def table : CoreM (List (String × List Bool × Bool)) := do
  let env ← getEnv
  let own := ((← audit).1.filter fun (_, a, b, c) => a + b == 0 && c > 0).map (·.1)
  let reach := sources.map fun r => reaching env [r] (target :: sources.filter (· != r))
  return own.map fun m =>
    let ds := env.constants.toList.filter fun (n, ci) => short (modOf env n) == m && !(ci matches .thmInfo _)
    let hit := reach.map fun r => ds.any fun (n, _) => r.contains n
    let direct := ds.filter fun (_, ci) => (used ci).contains sources[2]!
    (m, hit, hit[2]! && !direct.isEmpty && direct.all fun (_, ci) => seedOnly ci)

run_cmd Lean.Elab.Command.liftCoreM do
  let t ← table
  let of (h : List Bool) := (t.filter (·.2.1 == h)).map (·.1)
  let n (k : Nat) := (t.filter (·.2.1[k]!)).length
  let cov := (t.filter (·.2.2)).map (·.1)
  let hs := [[true, false, false], [false, true, false], [true, true, false], [false, false, true], [true, false, true],
    [false, true, true], [true, true, true], [false, false, false]]
  logInfo m!"SOURCES [mk', scanSeed, stepN] reached by {[n 0, n 1, n 2]} of {t.length}\n{hs.map fun h => (h, (of h).length, of h)}\nSTEPN-FROM-SEED {cov.length} {cov}"
  unless (t.length, [n 0, n 1, n 2], hs.map fun h => (of h).length, cov.length) == (33, [3, 30, 1], [3, 29, 0, 0, 0, 1, 0, 0], 0) do
    throwError "item 1021: the 33 modules' state sources moved"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ns := ["reached", "sel_of_at", "eqP_iff", "front_iff", "behind_iff", "cut_iff", "kept_iff", "savedE_of_row",
    "surfBar_of_rows", "stopBar_of_rows", "indentBar_of_rows", "bareFacts_row", "quotedBehind_row", "quotedSaved_of_row",
    "propFront_of_rows", "propBehind_row", "star_iff", "head_iff", "flowFacts_row", "start_row"].map
      fun x => `Tests.AdversarialInstantiation.P1021T ++ Name.mkSimple x
  let l ← ns.mapM fun n => do return (n, (← collectAxioms n).toList)
  logInfo m!"ITEM-AXIOMS {l}"
  unless l.all (fun (n, ax) => env.find? n matches some (.thmInfo _) &&
      ax.all [``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "item 1021: a lemma is not a lemma or depends on an axiom outside the standard three"
  let here := env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail && (`Tests.AdversarialInstantiation.P1021T).isPrefixOf n &&
    modOf env n == `Tests.AdversarialInstantiation.OwedSideTie
  unless here.length == ns.length do throwError "item 1021: the tie module holds {here.map (·.1)}, {ns.length} are checked"
end Tests.AdversarialInstantiation.P1021A
