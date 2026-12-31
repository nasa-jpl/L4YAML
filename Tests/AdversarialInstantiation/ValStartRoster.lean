import Tests.Guards
import Tests.AdversarialInstantiation.UnsavedReadsCollect
import Tests.AdversarialInstantiation.PlainCorrectedAudit
import Tests.AdversarialInstantiation.ValStartRows
import Tests.AdversarialInstantiation.PlainPieceAudit
import Tests.AdversarialInstantiation.PlainLeafReprice
/-! Item 1048: by build, every declaration that takes the unrestricted `PlainSides.ValStart` as a premise, and who
depends on it.  `ValStart` is false (`PlainSidesCorrected.not_valStart`), so each such lemma is vacuous. -/
open Lean Meta
open L4YAML.Tests.Guards.OwedStatement (Val)
open L4YAML.Tests.Guards.PlainSides (ValStart colonEnd)
open L4YAML.Tests.Guards.PlainSidesCorrected (ValStartR)
namespace Tests.AdversarialInstantiation.P1048V

/-! ## Controls: the premise behind a definition, and written out -/
def Behind (n : Nat) : Prop := n = n ∧ ValStart
lemma control_def (h : Behind 0) : Behind 0 := h
lemma control_text (h : ∀ k r col y e, Val k ⟨r, col⟩ y e → colonEnd r = true) : ValStart := h
/-- the premise as a field -/
structure Holds : Prop where
  v : ValStart
lemma control_field (h : Holds) : ValStart := h.v
private lemma control_private (h : ValStart) : ValStart := h
lemma control_user : Behind 0 → ValStart := fun h => (control_def h).2

def mine (n : Name) : Bool := let n := privateToUserName n; (`L4YAML).isPrefixOf n || (`Tests).isPrefixOf n

/-- the project's definitions and inductive types whose text reaches `t` through definitions -/
def defsReaching (env : Environment) (t : Name) : NameSet := Id.run do
  let defs := env.constants.fold (init := #[]) fun a n ci =>
    match ci with
    | .defnInfo d => if mine n then a.push (n, d.value.getUsedConstantsAsSet) else a
    | .inductInfo d => if !mine n then a else
        a.push (n, d.ctors.foldl (fun s c => (env.find? c).elim s (s.append ·.type.getUsedConstantsAsSet)) {})
    | _ => a
  let mut hit : NameSet := ({} : NameSet).insert t
  let mut grew := true
  while grew do
    grew := false
    for (n, us) in defs do
      if !hit.contains n && us.toList.any hit.contains then hit := hit.insert n; grew := true
  return hit

/-- the project's theorems with a premise that mentions `t`, a definition that reaches it, or its text -/
def takers (t : Name) : MetaM (List Name) := do
  let env ← getEnv
  let hit := defsReaching env t
  let tE := mkConst t
  let mut out : List Name := []
  for (n, ci) in env.constants.toList do
    unless mine n && !(privateToUserName n).isInternalDetail do continue
    let .thmInfo _ := ci | continue
    let found ← withDefault <| forallTelescopeReducing ci.type fun xs _ => xs.anyM fun x => do
      let p ← inferType x
      if p.getUsedConstants.any hit.contains then return true
      if p.isForall && p.getUsedConstants.contains ``colonEnd then withReducible (isDefEq p (← whnfD tE)) else return false
    if found then out := n :: out
  return out.mergeSort (·.toString < ·.toString)

/-- the project's declarations that reach one of `ts`, `ts` apart -/
def dependents (env : Environment) (ts : List Name) : List Name := Id.run do
  let mut hit : NameSet := ts.foldl (·.insert ·) {}
  let cs := env.constants.fold (init := #[]) fun a n ci => if mine n then a.push (n, ci.getUsedConstantsAsSet) else a
  let mut grew := true
  while grew do
    grew := false
    for (n, us) in cs do
      if !hit.contains n && us.toList.any hit.contains then hit := hit.insert n; grew := true
  return (hit.toList.filter fun n => !ts.contains n).mergeSort (·.toString < ·.toString)

/-- the premise is taken: each of these is vacuous, except the refutation `not_valStart : ValStart → False` -/
def expectedTakers : List Name := [``L4YAML.Tests.Guards.PlainSides.cursor_plain_sides,
  ``L4YAML.Tests.Guards.PlainSides.first_key_side, ``L4YAML.Tests.Guards.PlainSides.next_key_side,
  ``L4YAML.Tests.Guards.PlainSidesCorrected.not_valStart, ``L4YAML.Tests.Guards.PlainSidesCorrected.valStartR_of,
  ``Tests.AdversarialInstantiation.P1047.at0_of_valStart]
def controls : List Name := [``control_def, ``control_field, ``control_private, ``control_text, ``control_user, ``Holds.v]

/-- the lemmas the flip restates; none may take `ValStart` -/
def flipped : List Name :=
  ([`entry_key, `entries_key, `node_land, `indented_land, `val_land, `bare_land, `optAny_land, `park_land, `ind_clash,
    `mapTail_land, `tails_land, `suffixes_land, `rest_land, `colonVal_clash, `node_col, `indented_col, `park_at,
    `tails_key].map (`L4YAML.Tests.Guards.OwedHere ++ ·)) ++
  [``L4YAML.Tests.Guards.OwedStepFacts.content_allowed, ``L4YAML.Tests.Guards.NodeWalkPrice.cursor_node_stop,
   ``L4YAML.Tests.Guards.PlainTail.cursor_node_stop_tail, ``L4YAML.Tests.Guards.PlainSidesCorrected.next_key_sideR,
   ``L4YAML.Tests.Guards.PlainSidesCorrected.cursor_plain_sidesR, ``L4YAML.Tests.Guards.PlainKeyPieces.walk_bare_plain_of]

run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  for n in flipped do unless env.contains n do throwError "item 1048: no constant {n}"
  let l ← takers ``ValStart
  let (own, l) := l.partition controls.contains
  let own? (n : Name) := (`Tests.AdversarialInstantiation.P1048V).isPrefixOf (privateToUserName n)
  let deps (ts : List Name) := (dependents env ts).filter (!own? ·)
  let defs := (defsReaching env ``ValStart).toList.filter fun n =>
    n != ``ValStart && !own? n
  logInfo m!"ITEM-1048-VALSTART {l}\ncontrols {own}\nbehind a definition {defs}\ndependents {deps l}\n\
    of the refutation {deps [``L4YAML.Tests.Guards.PlainSidesCorrected.not_valStart]}\nValStartR {← takers ``ValStartR}\n\
    of the flip {l.filter flipped.contains}"
  unless own.length == controls.length do throwError "item 1048: a control is missed: {own}"
  unless (dependents env [``control_def]).contains ``control_user do throwError "item 1048: the dependents' control is missed"
  unless l == expectedTakers && defs.isEmpty && (deps l).isEmpty && !l.any flipped.contains do
    throwError "item 1048: the list moved"

end Tests.AdversarialInstantiation.P1048V
