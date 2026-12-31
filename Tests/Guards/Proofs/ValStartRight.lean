import Tests.Guards.Proofs.PlainSidesCorrected
import Tests.Guards.Proofs.StartBehindNode
/-! Item 1047: `PlainSidesCorrected.ValStartR` PROVED.  Right of column 0 a block value behind a `:` starts at a
blank, a break or the end: each of the six arms of `TBlockNode` and the comments alternative of `Val` starts with a
separation (the library's `node_sepHead`, `comments_sepHead'`), and right of column 0 a separation starts at one of
those.  No scanner fact is used.  The users of the hypothesis keep it; see `P1047.walk_bare_plain_right`. -/
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
namespace L4YAML.Tests.Guards.ValStartRight

/-- **`ValStartR`**: right of column 0, a block value read behind a `:` starts at a blank, a break or the end. -/
lemma valStartR : ValStartR := fun k r col y e h => by
  have hs : SepHead ⟨r, col + 1⟩ := by
    cases h with
    | left _ _ _ hn => exact node_sepHead hn (Nat.succ_pos _)
    | right _ _ _ hc => exact comments_sepHead' hc.1 (Nat.succ_pos _)
  cases r with
  | nil => rfl
  | cons d t => rcases hs with h | h | h | h | ⟨-, h⟩ <;> simp_all [colonEnd]

/-! ## What item 1041's lemmas reach -/

open Lean in
/-- whether `root` reaches `t` through the project's declarations -/
def reaches (env : Environment) (root t : Name) : Bool := Id.run do
  let mine (n : Name) : Bool := (`L4YAML).isPrefixOf n || (`Tests).isPrefixOf n
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
      todo := rest
      if n == t then return true
      if !seen.contains n && mine n then
        seen := seen.insert n
        if let some ci := env.find? n then todo := ci.getUsedConstantsAsSet.toList ++ todo
  return false

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let g := `L4YAML.Tests.Guards.StartBehindNode
  let roots := [g ++ `cursor_keyless, g ++ `behind_closer, g ++ `rewind_body, g ++ `content_pos, g ++ `no_colon,
    g ++ `behindCloser_of_prefix, g ++ `behind_closer_named]
  let ts := [``L4YAML.Tests.Guards.OwedHere.colonVal_clash, ``L4YAML.Tests.Guards.OwedLeafOrder.cursor_node,
    ``node_sepHead, ``comments_sepHead', ``sep_sepHead, ``SepHead]
  for r in roots do
    unless env.contains r do throwError "item 1047: {r} is not a declaration"
  for t in ts do
    unless env.contains t do throwError "item 1047: {t} is not a declaration"
  let hits := ts.map fun t => (roots.filter fun r => reaches env r t).length
  let back := (roots.filter fun r => reaches env ``valStartR r).length
  -- the control: the walk does find what `valStartR` uses
  let own := [``node_sepHead, ``comments_sepHead', ``SepHead].map (reaches env ``valStartR)
  Lean.logInfo m!"ITEM-1047-REACH {hits} {back} {own}"
  unless hits == [0, 0, 0, 0, 0, 0] && back == 0 && own == [true, true, true] do
    throwError "item 1047: the reach of item 1041's lemmas moved: {hits} {back} {own}"

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let ax ← Lean.collectAxioms ``valStartR
  unless ax.all (std.contains ·) do throwError "item 1047: valStartR depends on {ax}"

end L4YAML.Tests.Guards.ValStartRight
