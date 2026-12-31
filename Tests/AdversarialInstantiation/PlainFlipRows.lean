import Tests.Guards
import Tests.AdversarialInstantiation.PlainFlipInputs
import Tests.AdversarialInstantiation.PlainFlipFeeders
import Tests.AdversarialInstantiation.ValStartRows
import Tests.AdversarialInstantiation.PlainPieceTie
import Tests.AdversarialInstantiation.PlainLeafReprice
import Tests.AdversarialInstantiation.PlainArmConclusions
/-! Item 1048, the flip `CP` → `PlainP`, read off the build: the landed statements are the ones read at `PlainP` before
the flip; every statement at `CP` follows from the landed one; the one binder gained is supplied inside `walk_bare_of`;
axioms of every restated declaration; no `here` leaf moves. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
open L4YAML.Tests.Guards.PlainKeyPieces L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.PlainTail
open Tests.AdversarialInstantiation.P1023H (hdB markB)
namespace Tests.AdversarialInstantiation.P1048

lemma old_iff {q : SurfPos} : oldB q = true ↔ Hd CP q := by
  rw [oldB, Bool.and_eq_true, P1023T.hd_iff]
  constructor
  · rintro ⟨⟨ch, r, col, rfl, h⟩, h'⟩
    exact ⟨ch, r, col, rfl, P1023T.cp_iff.2 ⟨h, by simpa [and_assoc] using h'⟩⟩
  · rintro ⟨ch, r, col, rfl, h⟩
    have h := P1023T.cp_iff.1 h
    exact ⟨⟨ch, r, col, rfl, h.1⟩, by simpa [and_assoc] using h.2⟩

/-- **openers**: a node at `[` or `{` reads `Land` through the flipped `node_land` -/
lemma opener_land {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd (fun ch _ => ch = '[' ∨ ch = '{') (skipSep a)) :
    (SSLComments a b ∧ e = []) ∨ Land a b e :=
  node_land hn h (hd_plain (hq.mono fun ch r h => by
    rcases h with rfl | rfl <;> simp [CP, FlowP, PropP, isNsChar] <;> decide))

/-- **the premise `cursor_node_stop` gained, supplied**: `walk_bare_of` on its two premises of before, and its users closed -/
lemma walk_bare_same {a : Arm} (hF : BareFacts a) (hR : BareRead a) : Walk .bare a := walk_bare_of hF hR
example : Walk .bare .doubleQuoted := L4YAML.Tests.Guards.DoubleQuotedBare.walk_bare_doubleQuoted
example : Walk .bare .singleQuoted := L4YAML.Tests.Guards.SingleQuotedBare.walk_bare_singleQuoted

/-- the first conjunct of `BareSides` at `PlainP` is the plain arm's own (item 1029); the other five stay open -/
example {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : Arm.plain.At p c s') :
    Hd PlainP (skipSep (surf i s)) := P1029P.plainHeadAt i s p c s' path hpre ha

/-- the two dropped heads: the statements of before, with the head they asked -/
example {a b : SurfPos} {e : List Event} (h : TStar TLDocumentSuffix a b e) (_ : Hd CP (skipSep a))
    (hm : ¬ SCForbidden (skipSep a)) : b = a ∧ e = [] := suffixes_land h hm
example {a b : SurfPos} {e : List Event} (h : Rest a b e) (_ : Hd CP (skipSep a)) (hm : ¬ SCForbidden (skipSep a)) :
    skipSep b = skipSep a := rest_land h hm

/-! ## The build's readings -/
open Lean Meta

/-- the landed lemmas and the readings at `PlainP` compiled before the flip (items 1033, 1035, 1047): one statement -/
def ties : List (Name × Name) := [(``entry_key, ``P1033.entry_keyP), (``entries_key, ``P1033.entries_keyP),
  (``node_land, ``P1033.node_landP), (``indented_land, ``P1033.indented_landP), (``val_land, ``P1033.val_landP),
  (``bare_land, ``P1033.bare_landP), (``optAny_land, ``P1033.optAnyLandM), (``park_land, ``P1033.parkLandM),
  (``node_col, ``P1035.node_colP), (``indented_col, ``P1035.indented_colP), (``colonVal_clash, ``P1047.colonVal_clashP)]

/-- the lemmas whose head went from `CP` to `PlainP`, with their binders before and after -/
def flipped : List (Name × Nat × Nat) := [(``entry_key, 6, 6), (``entries_key, 8, 8), (``node_land, 8, 8),
  (``indented_land, 8, 8), (``val_land, 7, 7), (``bare_land, 5, 5), (``optAny_land, 6, 6), (``park_land, 11, 11),
  (``ind_clash, 8, 8), (``mapTail_land, 6, 6), (``tails_land, 8, 8), (``colonVal_clash, 6, 6), (``node_col, 8, 8),
  (``indented_col, 8, 8), (``park_at, 10, 10), (``tails_key, 8, 8), (``content_allowed, 12, 12),
  (``cursor_node_stop, 18, 19), (``cursor_node_stop_tail, 21, 21), (``next_key_sideR, 21, 21),
  (``cursor_plain_sidesR, 18, 18)]
/-- the two that lost the head -/
def dropped : List (Name × Nat × Nat) := [(``suffixes_land, 6, 5), (``rest_land, 6, 5)]
/-- what takes `BareSides`, whose first conjunct went to `PlainP`, and what stands above `cursor_node_stop`: no binder moves -/
def users : List (Name × Nat) := [(``walk_bare_plain_of, 3), (``P1033.walk_bare_plain, 2), (``P1047.walk_bare_plain_right, 1),
  (``walk_bare_of, 3), (``L4YAML.Tests.Guards.DoubleQuotedBare.walk_bare_doubleQuoted, 0),
  (``L4YAML.Tests.Guards.SingleQuotedBare.walk_bare_singleQuoted, 0), (``hereLeaf_doubleQuoted_of, 5),
  (``hereLeaf_singleQuoted_of, 5), (``L4YAML.Tests.Guards.OwedLeafOrder.cursor_node, 18), (``cursor_alias, 17)]

def binders : Expr → Nat | .forallE _ _ b _ => binders b + 1 | .mdata _ e => binders e | _ => 0

/-- the statement of `n` with `CP` for `PlainP`, proved from the landed one: `Hd.mono` at the head, and at
`cursor_node_stop` the marker premise off the same `Hd CP` -/
def oldForm (n : Name) : MetaM Unit := do
  let ci ← getConstInfo n
  let old := ci.type.replace fun | .const ``PlainP _ => some (.const ``CP []) | _ => none
  forallTelescope old fun xs _ => do
    let mut args : Array Expr := #[]
    let mut keep : Array Expr := #[]
    let mut head? : Option Expr := none
    for x in xs do
      let t ← inferType x
      if t.isAppOf ``Hd && t.getUsedConstants.contains ``CP then
        args := args.push (← mkAppM ``hd_plain #[x]); head? := some x; keep := keep.push x
      else if t.getUsedConstants.contains ``CP then
        args := args.push (← withLocalDeclD `r (mkApp (mkConst ``List [.zero]) (mkConst ``Char)) fun r => do
          mkLambdaFVars #[r] (← mkAppM ``CP.plain #[mkApp x r]))
        keep := keep.push x
      else if n == ``cursor_node_stop && t.isAppOf ``Not then
        args := args.push (← mkAppM ``cp_markerFree #[head?.get!])
      else args := args.push x; keep := keep.push x
    let v ← mkLambdaFVars keep (mkAppN (mkConst n) args)
    addDecl <| .thmDecl { name := `Tests.AdversarialInstantiation.P1048.Old ++ n, levelParams := [], type := ← inferType v, value := v }

run_cmd Elab.Command.liftTermElabM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  for (a, b) in ties do
    unless ← isDefEq (← getConstInfo a).type (← getConstInfo b).type do
      throwError "item 1048: {a} is not the statement read before the flip"
  for (n, _) in flipped do oldForm n
  let old (n : Name) := `Tests.AdversarialInstantiation.P1048.Old ++ n
  let mut count : List (Name × Nat × Nat) := []
  for (n, _) in flipped do
    count := (n, binders (← getConstInfo (old n)).type, binders (← getConstInfo n).type) :: count
  unless count.reverse == flipped do throwError "item 1048: the binders moved: {count.reverse}"
  for (n, _, k) in dropped do
    unless binders (← getConstInfo n).type == k do throwError "item 1048: the binders of {n} moved"
  let us ← users.mapM fun (n, _) => return (n, binders (← getConstInfo n).type)
  unless us == users do throwError "item 1048: the binders of the users moved: {us}"
  -- the lemmas of the guard tree that state `PlainP` are the 21 and the three small ones about it
  -- and item 1050's three: the shared supplier, its `PlainP` form, and item 1029's `plainP_of_start` moved to the guard tree
  let new := [``CP.plain, ``hd_plain, ``plainP_ind, ``L4YAML.Tests.Guards.OwedStepFacts.content_allowed_of,
    ``L4YAML.Tests.Guards.PlainGlue.content_allowed_hd, ``L4YAML.Tests.Guards.PlainGlue.plainP_of_start]
  let at_ := ((← getEnv).constants.toList.filter fun (n, ci) => (`L4YAML.Tests.Guards).isPrefixOf (privateToUserName n) &&
    ci matches .thmInfo _ && !n.isInternalDetail && ci.type.getUsedConstants.contains ``PlainP).map (·.1)
  unless at_.length == flipped.length + new.length && at_.all fun n => new.contains n || (flipped.map (·.1)).contains n do
    throwError "item 1048: the lemmas that state `PlainP` moved: {at_}"
  let all := flipped.map (·.1) ++ dropped.map (·.1) ++ users.map (·.1) ++ flipped.map (old ·.1) ++ new ++
    [``val_sepHead, ``question_blank, ``PlainP, ``BareSides, ``old_iff, ``opener_land, ``walk_bare_same,
      ``star_cp, ``cp_markerFree]
  let ax ← all.mapM fun n => return (n, ((← collectAxioms n).filter (!std.contains ·)).size)
  logInfo m!"ITEM-1048-AXIOMS {all.length} declarations; outside the standard three: {ax.filter (·.2 != 0)}"
  -- the call sites each inherits from the library, as many as before the flip
  let inherited : List (Name × Nat) := [(``walk_bare_plain_of, 29), (``P1033.walk_bare_plain, 29),
    (``P1047.walk_bare_plain_right, 29), (``walk_bare_of, 20), (``L4YAML.Tests.Guards.DoubleQuotedBare.walk_bare_doubleQuoted, 20),
    (``L4YAML.Tests.Guards.SingleQuotedBare.walk_bare_singleQuoted, 20), (``hereLeaf_doubleQuoted_of, 20),
    (``hereLeaf_singleQuoted_of, 20), (``walk_bare_same, 20)]
  unless ax.all fun (n, k) => k == (inherited.lookup n).getD 0 do
    throwError "item 1048: an axiom outside the standard three: {ax.filter (·.2 != 0)}"

/-- the `here` leaves: 5 paid, as before the flip -/
def paidHere : List Arm := Arm.all.filter fun a => payment .here a != .open
#guard paidHere.length == 5 && paidHere.all fun a =>
  [Arm.docStart, .docEnd, .flowEntry, .directive, .blockScalar].contains a

/-- by build, the arms whose `here` leaf or walk is a closed lemma, whatever `payment` says -/
def closedAt (heads : List Name) : MetaM (List Name) := do
  let mut out : List Name := []
  for (n, ci) in (← getEnv).constants.toList do
    if (`L4YAML.Tests.Guards).isPrefixOf n || (`Tests).isPrefixOf n then
      if ci matches .thmInfo _ then if heads.any ci.type.isAppOf then out := n :: out
  return out.mergeSort (·.toString < ·.toString)
run_cmd Elab.Command.liftTermElabM do
  let leaves ← closedAt [``L4YAML.Tests.Guards.PerSitePrice.HereLeaf, ``Leaf]
  let walks ← closedAt [``Walk, ``WalkM]
  logInfo m!"ITEM-1048-HERE leaves {leaves}\nwalks {walks}"
  -- the seven `paid_start_*` are item 1054's `start` leaves, not `here` leaves
  unless leaves == [``paid_start_alias, ``paid_start_anchor, ``paid_start_blockScalar, ``paid_start_doubleQuoted,
      ``paid_start_plain, ``paid_start_singleQuoted, ``paid_start_tag, ``start_directive, ``L4YAML.Tests.Guards.PerSitePrice.hereLeaf_directive,
      ``L4YAML.Tests.Guards.PerSitePrice.hereLeaf_docEnd, ``L4YAML.Tests.Guards.PerSitePrice.hereLeaf_docStart,
      ``L4YAML.Tests.Guards.PerSitePrice.here_directive, ``L4YAML.Tests.Guards.ScalarReadSkeleton.here_blockScalar] &&
      walks == [``L4YAML.Tests.Guards.DoubleQuotedBare.walk_bare_doubleQuoted, ``walk_bare_alias,
        ``L4YAML.Tests.Guards.SingleQuotedBare.walk_bare_singleQuoted] do
    throwError "item 1048: a `here` leaf or a walk is closed that was not"

/-- the guard modules the flip edits -/
def edited : List Name := [`BlockBareWalk, `BlockPropWalk, `DoubleQuotedBare, `LeadingChar, `NodeWalkPrice, `OwedAliasStep,
  `OwedHereAlias, `OwedHereBlock, `OwedLeafOrder, `PlainKeyPieces, `PlainSidesCorrected, `PlainSidesSkeleton,
  `PlainTailSkeleton, `PropScanFacts, `SingleQuotedBare].map (`Tests.Guards.Proofs ++ ·)

-- every theorem of those modules is handed to the kernel once more, so none came in with the kernel's check skipped:
-- the price put `OwedHere.hole : ∀ p, p` there that way, in an uncommitted tree
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  if env.contains `L4YAML.Tests.Guards.OwedHere.hole then throwError "item 1048: the price's constant is still there"
  let mut k := 0
  for (n, ci) in env.constants.toList do
    let some ix := env.getModuleIdxFor? n | continue
    unless edited.contains env.header.moduleNames[ix.toNat]! do continue
    let .thmInfo t := ci | continue
    addDecl <| .thmDecl { t with name := .num (`Tests.AdversarialInstantiation.P1048.Re) k }
    k := k + 1
  logInfo m!"ITEM-1048-KERNEL {k} theorems of {edited.length} modules checked again"
  unless edited.all env.header.moduleNames.contains && k ≥ 100 do throwError "item 1048: {k} theorems read"

end Tests.AdversarialInstantiation.P1048
