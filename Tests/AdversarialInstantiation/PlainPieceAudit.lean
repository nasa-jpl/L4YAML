import Tests.AdversarialInstantiation.LoopFactAudit
import Tests.AdversarialInstantiation.PlainPieceTie
import Tests.Guards.Proofs.PlainKeyPieces
/-! Item 1023, the pricing step: the axioms of the item's ties, by name; and, off the compiled environment, which
lemmas state anything of the `plain` arm per front of `NodeWalkPrice.hereLeaf_plain_of`'s four walks, and whether
the two landed flow modules state anything of the plain scan. -/
open Lean
namespace Tests.AdversarialInstantiation.P1023A
open Tests.AdversarialInstantiation.P1020A

/-- the lemmas of the environment whose statement names every constant of `all` and one of `any`, internal names aside -/
def stating (env : Environment) (all any : List Name) : List Name :=
  ((env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail &&
    (let u := ci.type.getUsedConstants; all.all u.contains && (any.isEmpty || any.any u.contains))).map (·.1)).mergeSort
      (fun a b => a.toString ≤ b.toString)

def g : Name := `L4YAML.Tests.Guards
/-- the sides of the plain leaf: item 1015's and item 1019's constants -/
def sides : List Name := [g ++ `PlainSides.KeyStop, g ++ `PlainSides.KeySaved,
  g ++ `PlainSides.ValStart, g ++ `PlainSidesCorrected.KeySavedE, g ++ `PlainSidesCorrected.ValStartR]
def armPlain : Name := g ++ `OwedStepSplit.Arm.plain
def front (x : String) : Name := g ++ `NodeWalkPrice.Front ++ Name.mkSimple x
def scan : List Name := [``L4YAML.Scanner.scanPlainScalar, ``L4YAML.Scanner.collectPlainScalarLoop,
  ``L4YAML.Scanner.scanNextToken, ``L4YAML.Scanner.scanNextToken_preprocess, armPlain]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let bySide := stating env [] sides
  let byFront := ["bare", "prop", "flow", "flowKey"].map fun x => (x, stating env [armPlain, front x] [])
  let flowMods := [`L4YAML.Proofs.GrammarEquivalence.OwedHereFlow, `L4YAML.Proofs.Production.FlowKeyLift].map fun m =>
    let here := env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail && modOf env n == m
    (m, here.length, (here.filter fun (_, ci) => scan.any ci.type.getUsedConstants.contains).map (·.1),
      (here.filter fun (_, ci) => (scan.take 2 ++ [armPlain]).any ci.type.getUsedConstants.contains).length)
  let t := `Tests.AdversarialInstantiation.P1023T
  let k := g ++ `PlainKeyPieces
  let ns := (["at_of_row", "kept_iff", "across_iff", "possible_iff", "col_iff", "allowed_iff", "noStruct_iff",
    "flowStop_iff", "concl_iff", "not_cp_of_row", "whites", "entry_sound", "ends_sound", "first_sound", "key_sound",
    "implicitKey_of_mem", "keySavedE_refuted", "keySaved_refuted", "propKey_refuted", "propKeyE_refuted",
    "flowStays_refuted", "flowKey_refuted", "flowEnd_row", "hd_iff", "cp_iff", "plainHead_of_cp", "arm_iff", "follow_iff", "mark_iff", "markerFree_iff"].map fun x => t ++ Name.mkSimple x) ++
    (["walk_bare_plain_of", "propKeySavedE_of", "keySavedE_of_pieces", "acrossPlain_of_across", "keySavedE_of_across", "keySavedE_of_possible", "across_of_kept", "possible_of_kept", "behind_of_step",
      "colPlain_of_prefix"].map fun x => k ++ Name.mkSimple x)
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← ns.mapM fun n => do return (n, (← collectAxioms n).toList)
  logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.filter (!std.contains ·))}"
  unless l.all (fun (n, _) => env.find? n matches some (.thmInfo _)) do throwError "item 1023: a lemma is not a lemma"
  let libOnly := [k ++ `walk_bare_plain_of, k ++ `behind_of_step]
  -- `behind_of_step` cites `bundle_of_prefix`, whose step lemmas read the library's plain scan
  -- `walk_bare_plain_of` cites `plain_shared`, which reads the library's production of the plain scan
  unless l.all (fun (n, ax) => ax.all fun a => std.contains a || (libOnly.contains n &&
      (a.toString.splitOn "L4YAML.Proofs.").length > 1 && (a.toString.splitOn "._native.native_decide.").length > 1)) do
    throwError "item 1023: a lemma depends on an axiom outside the standard three and the library's `native_decide` sites"
  let here := env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail &&
    (t.isPrefixOf n || k.isPrefixOf n)
  unless here.length == ns.length do throwError "item 1023: the two modules hold {here.map (·.1)}, {ns.length} are checked"
  let cpPlain := stating env [armPlain, g ++ `OwedHere.CP] []
  logInfo m!"CP-AT-ARM-PLAIN {cpPlain}"
  unless cpPlain.isEmpty do throwError "item 1023: a lemma states `CP` at `Arm.plain`"
  logInfo m!"PLAIN-SIDES {bySide.length} {bySide}\nARM-PLAIN-BY-FRONT {byFront}\nFLOW-MODULES {flowMods}"
  unless (bySide.length, byFront.map (·.2.length), flowMods.map fun (_, a, b, c) => (a, b.length, c)) ==
      -- 20 sides until item 1049 deleted the four that took the refuted `ValStart` (`PlainSides.first_key_side`,
      -- `next_key_side`, `cursor_plain_sides`, `PlainSidesCorrected.valStartR_of`): 16
      (16, [2, 1, 1, 1], [(37, 4, 0), (40, 0, 0)]) do throwError "item 1023: the lemmas stating the plain leaf's sides moved"
end Tests.AdversarialInstantiation.P1023A
