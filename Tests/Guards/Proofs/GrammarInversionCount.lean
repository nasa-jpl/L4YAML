/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tests.Guards.Proofs.OwedLeafPaid
import Tests.Guards.Proofs.PlainSidesSkeleton
import Tests.Guards.Proofs.PlainSidesCorrected
import Tests.Guards.Proofs.PlainKeyPieces
import Lean

/-!
# Inversions of a production at its first character, counted (reading only; nothing proved)

An *inversion* here is a lemma under `Tests/` whose statement takes a derivation of a grammar relation
(`TBlockNode`, `TBlockIndented`, `TFlowNode`, `Node`, `Head`, `Tails`, `Rest`, ...) and a fact about the first
character behind the separation (`Hd C`), and names no scanner step.  Its pair is (relation, class `C`).

## Predictions (written before any reading)

- P1 — the pin `expectedLeaves` on this tree: 72 leaves, 50 paid, 22 open, `here` 5/18.
- P2 — inversions in the proof closure of the five paid `here` leaves: 5 lemmas or fewer, 80 lines or fewer,
  5% or less of that closure's `Tests/` lines: the paid leaves (markers, `,`, directive, block scalar) walk no node.
- P3 — inversions in all of `Tests/Guards/Proofs`, paid or not: 25 to 45 lemmas, 500 to 900 lines, 10 to 16
  distinct pairs over 3 to 5 classes.
- P4 — the 13 open `here` arms need about 45 pairs (8 relations by 9 classes, not all meeting); the lemmas on the
  tree cover 12 or fewer of them, all in the content class.
- P5 — of the 933 open lines of the plain leaf (item 1035), 25 to 40% (230 to 370) are inversions.
- P6 — the build of this module's targets exits 0.

## Predictions, scored (the reading is `expected` below and the messages of `#inversion_count`)

- P1 HELD (the pin of `OwedLeafPaid`, built).
- P2 REFUTED: 17 lemmas, 429 lines, 16% of the closure's 2,738: the directive and block-scalar leaves each carry
  their own copy of the walk (`node_`, `indented_`, `park_`, `optAny_`, `rest_`, `tails_` at `Pct` and `BarP`).
- P3 REFUTED upward: 79 lemmas, 1,997 lines, 93 pairs over 34 relations and 6 named classes
  (`BarP`, `CP`, `IndP`, `Pct`, `PropP`, `Q`).  15 name stems stand at two classes or more: 54 lemmas, 1,166 lines.
- P4 not measured: no instrument reads what an open arm needs.  By reading: no class on the tree is a flow
  opener or closer, so `seqStart`, `mapStart`, `seqEnd`, `mapEnd` have none; and P4's "all in the content class" is
  REFUTED by the six classes.
- P5 REFUTED downward, by reading the six open statements and the instrument's line on each: 133 of 933 (14%):
  the flip (93, it restates the `Hd CP` lemmas) and `ValStartR` (40).  `Pick`, `RouteA`, `BlankDone`, `KeyStop`
  (412) read where a production ENDS; `AllowedPlain`, `MarkerSide` (88) are scanner facts; 300 are not itemised.
- P6 HELD.

The count is of the modules this file imports; a lemma is found by its statement (a relation, an `Hd` class, no
scanner step), its lines by its declaration range, the closure by the constants its proof uses.
-/

namespace Tests.Guards.GrammarInversionCount
open Lean Elab Command Meta

/-- A relation: a constant whose type ends in `Prop` behind two surface positions and an event list. -/
def isRel (c : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? c | return false
  if ci matches .thmInfo _ then return false
  try
    forallTelescopeReducing ci.type fun xs b => do
      unless b.isProp do return false
      let mut pos := 0; let mut ev := false
      for x in xs do
        let t ← whnfR (← inferType x)
        if t.isConstOf ``L4YAML.Surface.SurfPos then pos := pos + 1
        if t.isAppOf ``List && (t.getArg! 0).constName?.any (·.getString! == "Event") then ev := true
      return pos ≥ 2 && ev
  catch _ => return false

/-- The head constants of the classes `C` of every `Hd C _` in `e`. -/
def classesOf (e : Expr) : List Name :=
  (Id.run do
    let out : Array Name := #[]
    let rec go (e : Expr) (out : Array Name) : Array Name := Id.run do
      let mut out := out
      if e.isApp && e.getAppFn.constName?.any (·.getString! == "Hd") && e.getAppNumArgs ≥ 1 then
        out := out.push ((e.getArg! 0).getAppFn.constName?.getD `param)
      match e with
      | .app f a => go a (go f out)
      | .lam _ t b _ | .forallE _ t b _ => go b (go t out)
      | .letE _ t v b _ => go b (go v (go t out))
      | .mdata _ b | .proj _ _ b => go b out
      | _ => out
    return go e out).toList

structure Row where
  name : Name
  mod : Name
  lines : Nat
  rels : List Name
  classes : List Name

partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | c :: r =>
    if seen.contains c then closure env r seen else
    match env.find? c with
    | some (.thmInfo ti) => closure env (ti.value.getUsedConstants.toList ++ r) (seen.insert c)
    | _ => closure env r seen

/-- Every inversion under `Tests`: a lemma whose statement names a relation and an `Hd` class and no scanner step. -/
def rows : CommandElabM (Array Row) := do
  let env ← getEnv
  let mut out := #[]
  for (c, ci) in env.constants.toList do
    let .thmInfo ti := ci | continue
    let some mi := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[mi.toNat]!
    unless mod.getRoot == `Tests do continue
    let some dr ← findDeclarationRanges? c | continue
    let cls := (classesOf ti.type).eraseDups
    if cls.isEmpty then continue
    let used := ti.type.getUsedConstants
    if used.any fun n => let s := n.getString!; s.startsWith "scan" || s == "ScanPrefix" then continue
    let rels ← liftTermElabM <| used.toList.filterM fun n => isRel n
    if rels.isEmpty then continue
    out := out.push ⟨c, mod, dr.range.endPos.line - dr.range.pos.line + 1, rels.map (·.components.getLast!), cls.map (·.components.getLast!)⟩
  return out

def paidHere : List Name := [`L4YAML.Tests.Guards.OwedHere.cursor_marker, `L4YAML.Tests.Guards.OwedHere.cursor_flowEntry,
  `L4YAML.Tests.Guards.OwedHere.cursor_directive, `L4YAML.Tests.Guards.ScalarReadSkeleton.here_blockScalar]

/-- The reading on this tree; the pin compares it at every build. -/
def expected : String :=
  "all=79/1997 pairs=93 relations=34 | shared stems=15 lemmas=54 lines=1166 | paid here closure=2738 inversions=17/429 pairs=23"

elab "#inversion_count" : command => do
  let env ← getEnv
  let rs ← rows
  let pairs (a : Array Row) : List (Name × Name) := (a.toList.flatMap fun r => r.rels.flatMap fun x => r.classes.map fun y => (x, y)).eraseDups
  let cl := closure env paidHere {}
  let mut clLines := 0
  for c in cl.toList do
    let some mi := env.getModuleIdxFor? c | continue
    unless env.header.moduleNames[mi.toNat]!.getRoot == `Tests do continue
    let some dr ← findDeclarationRanges? c | continue
    clLines := clLines + (dr.range.endPos.line - dr.range.pos.line + 1)
  let paid := rs.filter fun r => cl.contains r.name
  let sum (a : Array Row) := a.foldl (· + ·.lines) 0
  let byMod := (rs.toList.map (·.mod.components.getLast!)).eraseDups.mergeSort (·.toString ≤ ·.toString) |>.map fun m =>
    let a := rs.filter (·.mod.components.getLast! == m); s!"{m}:{a.size}/{sum a}"
  let byClass := ((rs.toList.flatMap (·.classes)).eraseDups.mergeSort (·.toString ≤ ·.toString)).map fun k =>
    let a := rs.filter (·.classes.contains k); s!"{k}:{a.size}/{sum a}"
  let rels := ((pairs rs).map (·.1)).eraseDups
  logInfo m!"all: lemmas={rs.size} lines={sum rs} pairs={(pairs rs).length} relations={rels.length} classes={byClass}\nby module (lemmas/lines): {byMod}\npaid here closure: tests lines={clLines} inversions={paid.size} lines={sum paid} pairs={(pairs paid).length} names={paid.toList.map (·.name.components.getLast!)}"
  -- the matrix: for each relation, the classes it is inverted at, with lemmas/lines
  let cells := rels.mergeSort (·.toString ≤ ·.toString) |>.map fun x =>
    let ks := ((rs.filter (·.rels.contains x)).toList.flatMap (·.classes)).eraseDups.mergeSort (·.toString ≤ ·.toString)
    s!"{x}: " ++ " ".intercalate (ks.map fun k => let a := rs.filter fun r => r.rels.contains x && r.classes.contains k; s!"{k}={a.size}/{sum a}")
  logInfo m!"matrix (relation: class=lemmas/lines)\n{"\n".intercalate cells}"
  -- lemma names by the suffix behind the last `_`: the same stem proved once per class
  let stems := (rs.toList.map fun r => (r.name.components.getLast!.toString.splitOn "_").head!).eraseDups.mergeSort (· ≤ ·)
  let st := stems.map fun t => let a := rs.filter fun r => (r.name.components.getLast!.toString.splitOn "_").head! == t
    s!"{t}:{a.size}/{sum a}"
  logInfo m!"stems (lemmas/lines): {st}"
  -- a stem is shared when its lemmas stand at two classes or more
  let stemOf (r : Row) := (r.name.components.getLast!.toString.splitOn "_").head!
  let shared := rs.filter fun r => ((rs.filter (stemOf · == stemOf r)).toList.flatMap (·.classes)).eraseDups.length ≥ 2
  let sharedStems := (shared.toList.map stemOf).eraseDups.length
  let summary := s!"all={rs.size}/{sum rs} pairs={(pairs rs).length} relations={rels.length} | shared stems={sharedStems} lemmas={shared.size} lines={sum shared} | paid here closure={clLines} inversions={paid.size}/{sum paid} pairs={(pairs paid).length}"
  unless summary == expected do throwError "expected: {expected}\ngot: {summary}"
  logInfo m!"{summary}"
  -- the open pieces of the plain leaf, by what their statements name
  for d in [`L4YAML.Tests.Guards.PlainSides.Pick, `L4YAML.Tests.Guards.PlainSides.RouteA, `L4YAML.Tests.Guards.PlainSides.BlankDone,
      `L4YAML.Tests.Guards.PlainSides.KeyStop, `L4YAML.Tests.Guards.PlainSidesCorrected.ValStartR, `L4YAML.Tests.Guards.PlainKeyPieces.MarkerSide] do
    let some ci := env.find? d | logInfo m!"{d}: absent"; continue
    let v := ci.value?.getD ci.type
    let used := v.getUsedConstants
    let rl ← liftTermElabM <| used.toList.filterM fun n => isRel n
    let sc := used.toList.filter fun n => let s := n.getString!; s.startsWith "scan" || s == "ScanPrefix"
    logInfo m!"{d.components.getLast!}: relations={rl.map (·.components.getLast!)} classes={(classesOf v).eraseDups.map (·.components.getLast!)} scanner={sc.map (·.components.getLast!)}"

#inversion_count

end Tests.Guards.GrammarInversionCount
