module

public import Tests.AdversarialInstantiation.DoubleQuotedBareRows
public meta import Tests.AdversarialInstantiation.DoubleQuotedBareRows

/-!
# Item 952 — `here × directive`, rowed before its proof

Rows only.  Each directive step of a scan (`OwedStepSplit.armOf`) is filed by the park in front and by the
directive's kind, with what the proof spends at the state in front: no property, no flow level, no open block
level.  `Cursor` is read by `P868B.cursorB`, a trace's existence by `Tests.TraceEnum.traces`: searches over the
grammar's mirror, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P952
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open Tests.AdversarialInstantiation.P930 (steps)

/-- the park in front of a directive step: 0 the stream's start, 1 a document's end, 2 a directive, 3 any other -/
def parkIx (s : ScannerState) : Nat :=
  match parkOf s with
  | .streamStart => 0
  | .documentEnd => 1
  | .directive => 2
  | _ => 3

/-- the directive's kind by the token the step pushed: 0 `%YAML`, 1 `%TAG`, 2 reserved (no token) -/
def kindIx (s s' : ScannerState) : Nat :=
  if s'.tokens.size == s.tokens.size then 2 else
  match s'.tokens.back?.map (·.val) with
  | some (YamlToken.versionDirective ..) => 0
  | some (YamlToken.tagDirective ..) => 1
  | _ => 2

/-- Per park and kind (cell `3 * park + kind`), the directive steps: 0 at members; 1 the cursor twin false in front;
2 the cursor twin false behind; 3 a property, a flow level or an open block level in front; 4 the park behind not a
directive's, or a property or a level behind; 5 at non-members from a state on the cursor twin; 6 the cursor twin
false behind those. -/
def row (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 12 (Array.replicate 7 0)
  for i in rows do
    let mem := !(Tests.TraceEnum.traces i).isEmpty
    for (s, s') in (steps i).1 do
      if armOf s == some .directive then
        let c := 3 * parkIx s + kindIx s s'
        let bump := fun (t : Array (Array Nat)) (k : Nat) (b : Bool) =>
          if b then t.modify c (·.modify k (· + 1)) else t
        if mem then
          t := bump t 0 true
          t := bump t 1 (!P868B.cursorB i s)
          t := bump t 2 (!P868B.cursorB i s')
          t := bump t 3 (!(propsOf s).isEmpty || s.flowLevel != 0 || !(levelsOf s).isEmpty)
          t := bump t 4 (parkOf s' != .directive || !(propsOf s').isEmpty || !(levelsOf s').isEmpty)
        else if P868B.cursorB i s then
          t := bump t 5 true
          t := bump t 6 (!P868B.cursorB i s')
  return t.toList.map (·.toList)

def dirs : List String :=
  ["%YAML 1.2", "%YAML 1.2 # c", "%YAML  1.2\t", "%TAG !e! tag:e,2000:", "%TAG ! !x # c", "%TAG !! x", "%FOO bar",
   "%FOO", "%YAMLX 1.2", "%TAGS a"]

def fronts : List String :=
  ["", "\uFEFF", "# c\n", "\n", "a\n...\n", "--- a\n...\n", "...\n", "a\n... # c\n\n", "- a\n...\n", "[a]\n...\n",
   "%TAG !a! x\n", "%FOO\n", "%YAML 1.2\n", "%FOO\n%TAG !a! x\n", "a\n", "--- a\n", "&x ", "a\n...\n&x\n", "[\n", "- "]

def tails : List String :=
  ["", "\n", "\n---", "\n---\n", "\n--- a\n", "\n---\n...\n", "\n# c\n---\n", "\n\n--- |\n a\n", "\na\n", "\n...\n",
   "\n--- [a]\n", "\n--- !e!x a\n"]

/-- every front, directive and tail: 2400 inputs -/
def pop : List String := fronts.flatMap fun f => dirs.flatMap fun d => tails.map fun t => f ++ d ++ t

def expectedPop : List (List Nat) :=
  [[152, 0, 0, 0, 0, 0, 0], [176, 0, 0, 0, 0, 0, 0], [288, 0, 0, 0, 0, 0, 0], [144, 0, 0, 0, 0, 0, 0],
   [144, 0, 0, 0, 0, 0, 0], [192, 0, 0, 0, 0, 0, 0], [72, 0, 0, 0, 0, 0, 0], [176, 0, 0, 0, 0, 0, 0],
   [128, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]]

def rowSize : Bool := pop.length == 2400 && (pop.filter fun i => !(Tests.TraceEnum.traces i).isEmpty).length == 1308
def rowPop : Bool := row pop == expectedPop
def rowSweep : Bool := (row (P941.sweep 2)).map (·.take 5) == [304, 0, 0, 0, 0] :: List.replicate 11 [0, 0, 0, 0, 0]

/-- one member per park and kind: the step count, and nothing lost -/
def directed (i : String) : List Nat := ((row [i]).map (·.take 5)).foldl (fun a r => a.zipWith (· + ·) r) [0, 0, 0, 0, 0]

#guard directed "%YAML 1.2\n---\n" == [1, 0, 0, 0, 0]
#guard directed "%TAG !e! tag:e,2000:\n--- !e!x a\n" == [1, 0, 0, 0, 0]
#guard directed "%FOO bar # c\n---\n" == [1, 0, 0, 0, 0]
#guard directed "a\n...\n%YAML 1.2 # c\n%TAG !e! x\n%FOO\n---\n" == [3, 0, 0, 0, 0]
#guard directed "%FOO\n%TAG !a! x\n%YAML 1.2\n# c\n--- |\n a\n" == [3, 0, 0, 0, 0]
#guard (Tests.TraceEnum.traces "%YAML 1.2\n%YAML 1.2\n---\n").isEmpty && (Tests.TraceEnum.traces "%YAML 1.2\na\n").isEmpty
#guard rowPop

/-- item 956's rows (and items 953's and 943's behind them), then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P956.collect
  let state ← IO.mkRef ({ category := "P952" } : Tests.TestCollector)
  check state "P952 S the directive population: 2400 inputs, 20 fronts by 10 directives by 12 tails, 1308 members" rowSize
  check state "P952 D the directive steps at members by park and kind, 1472 in all: the cursor twin false in front of none and behind none; no property, flow level or open block level in front; a directive's park behind every one; no directive step at a non-member from a state on the cursor twin" rowPop
  check state "P952 W item 941's two-word sweep: 304 directive steps at members, all `%YAML` at the stream's start, none lost" rowSweep
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P952
