import Lean
import L4YAML.Proofs.GrammarEquivalence.TraceSidesCensus

/-!
# The explicit value's route, priced (item 875)

What a change to the level frame (`FrameLevel`, `levelsOf`, `TResumeFrames`) reaches: for each side
of the `trace` leaf, whether its statement and its payer reach the frame through the constants they
use, and how many declarations name each frame constant in their statement and in their body.
A count of names, not of the lines a change costs.
-/

namespace L4YAML.Tests.Guards.ExplicitRoutePrice

open Lean Elab Command Meta
open L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.TraceSidesCensus

/-- Every constant `root` reaches through statements and bodies. -/
def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut fuel := env.constants.fold (fun n _ _ => n + 1) 0
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let us := ci.type.getUsedConstants ++
        (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
      for u in us do
        unless seen.contains u do todo := u :: todo
  return seen

def frameConsts : List Name :=
  [``FrameLevel, ``levelsOf, ``TResumeFrames, ``frameTail, ``frameOf, ``FrameLevel.isSeq, ``FrameLevel.mk,
   ``TResumeFrames.level]

-- item 1017: `aheadRest` has its payer, `sideAheadRest`, and it reaches the frame.  Before: 20 of 21.
-- item 1058: `closeKeyRest` has its payer, `CloseKeySide.sideCloseKeyRest`, and it reaches the frame.  Before: 22 of 23.
def expectedReach : String := "sides=25 stmtReach=24 payerReach=23 of 24 off=[closeLine]"

-- item 879 (design (a) landed): `FrameLevel` gains `pend`, the frames stand over `pendLevels`; every count is
-- population.  Before: 276/327, 67/129, 48/103, 8/14, 11/35, 2/16, 14/25, 6/12.
-- item 896: `slots_ne_of_not_pendAt` reads the level off `levelsOf` / `frameOf`; population.  Before: 319/361,
-- 61/132, 61/117, 9/20, 11/37, 13/39, 23/43, 6/17.
-- item 1017: `noColon_saved` reads the top frame off `levelsOf`; population.  Before: 330/381, 67/148, 11/39, 23/43.
-- item 1058: `CloseKeySide`'s `OffLevel`, `landing_free`, `parkLineAt`, `parkLineOff_of_token`, `savedOnLine_of_disjuncts` read
-- `FrameLevel` and `levelsOf` in their values, `landing_free` also `frameOf` and `FrameLevel.mk`; population.
-- Before: 330/382, 67/149, 11/40, 23/44.
def expectedUse : String :=
  "IndentStackCover.FrameLevel=330/387 StreamBridge.levelsOf=67/154 \
StreamBridge.TResumeFrames=61/120 StreamBridge.frameTail=9/20 \
StreamBridge.frameOf=11/41 FrameLevel.isSeq=13/41 FrameLevel.mk=23/45 \
TResumeFrames.level=6/17"

run_cmd do
  let env ← getEnv
  let fields := (getStructureFields env ``TraceSides).toList
  let mut stmt : Nat := 0
  let mut payer : Nat := 0
  let mut off : List String := []
  for f in fields do
    let some ci := env.find? (``TraceSides ++ f) | throwError "ExplicitRoutePrice: no projection `{f}`"
    let head ← liftTermElabM <| forallTelescope ci.type fun _ body => pure body.getAppFn
    let .const n _ := head | throwError "ExplicitRoutePrice: field `{f}` is not a named side"
    if (reach env n).contains ``TResumeFrames then stmt := stmt + 1 else off := off ++ [toString f]
    if let some (_, d) := sidePayers.find? (·.1 == toString f) then
      if (reach env d).contains ``TResumeFrames then payer := payer + 1
  let got := s!"sides={fields.length} stmtReach={stmt} payerReach={payer} of {sidePayers.length} off=[{",".intercalate off}]"
  if got != expectedReach then
    throwError "ExplicitRoutePrice reach moved.\nexpected: {expectedReach}\ngot:      {got}"
  let mut rows : List String := []
  for t in frameConsts do
    let mut st : Nat := 0
    let mut vl : Nat := 0
    for (n, ci) in env.constants.toList do
      if n.isInternal then continue
      if ci.type.getUsedConstants.contains t then st := st + 1
      if let some v := ci.value? (allowOpaque := true) then
        if v.getUsedConstants.contains t then vl := vl + 1
    rows := rows ++ [s!"{(t.componentsRev.take 2).reverse.foldl Name.append .anonymous}={st}/{vl}"]
  let got := " ".intercalate rows
  if got != expectedUse then
    throwError "ExplicitRoutePrice use moved.\nexpected: {expectedUse}\ngot:      {got}"

end L4YAML.Tests.Guards.ExplicitRoutePrice
