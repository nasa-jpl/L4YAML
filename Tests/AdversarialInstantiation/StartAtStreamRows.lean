module

public import Tests.AdversarialInstantiation.StartRestRows
public import Tests.AdversarialInstantiation.SpKeyRows
public meta import Tests.AdversarialInstantiation.StartRestRows
public import Tests.AdversarialInstantiation.QuotedPropRows
public meta import Tests.AdversarialInstantiation.QuotedPropRows
public import Tests.AdversarialInstantiation.CompactBehindProp

/-!
# Item 1007 — `StartAtStream a`, rows per content arm at the stream's start

Rows only, read before the proof of `StartRestSplit.startAtStream`.  The instruments are item 1000's: a
step's arm is `OwedStepSplit.armOf`, `Owed` is read by `P868B.owedB`, the `start` field by `P868B.startB`, a trace's
existence by `Tests.TraceEnum.traces`; searches, none proved against its `Prop`.  The populations too large for the
build are read by `lake -d suite exe startrestsweep`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1007
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps upTo)

/-- `StartAtStream`'s last hypothesis, read off the state: its tokens are the stream's start alone -/
def atStream (s : ScannerState) : Bool :=
  match s.tokens.toList with
  | [v] => v.val == .streamStart
  | _ => false

/-- per content arm, over the steps whose state in front holds the stream's start alone (`mem` picks the inputs
with a trace): the steps; those on `Owed`'s twin in front (the lemma's domain at members); a node pending behind;
the start twin false behind; the domain's steps whose cursor is not at byte 0 (a byte-order mark consumed); the
start twin false among those. -/
def streamRow (mem : Bool) (rows : List String) : List (List Nat) := Id.run do
  let arms := L4YAML.Tests.Guards.OwedStart.content
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 6 0)
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, s') in (steps i).1 do
        if atStream s then
          if let some a := (armOf s).bind fun a => arms.idxOf? a then
            t := t.modify a (·.modify 0 (· + 1))
            if P868B.owedB i s then
              let bad := (!P868B.startB i s').toNat
              let bom := (s.offset != 0).toNat
              t := t.modify a fun r => ((((r.modify 1 (· + 1)).modify 2 (· + (decide (Pending s')).toNat)).modify 3
                (· + bad)).modify 4 (· + bom)).modify 5 (· + bad * bom)
  return t.toList.map (·.toList)

/-- steps whose last real token in front is the stream's start while its tokens are not that one alone -/
def offStream (rows : List String) : Nat := Id.run do
  let mut n := 0
  for i in rows do
    for (s, _) in (steps i).1 do
      if P1000.front s == 0 && !atStream s then n := n + 1
  return n

/-- the stream's start in the build: each arm's first character, alone and behind a byte-order mark, a comment
line, a blank line; with a `:` behind, and unterminated -/
def startPop : List String :=
  ["&x a", "*x", "!t a", "|\n a", ">\n a", "\"q\"", "'q'", "a", "&x", "!t", "\"q", "'q", "|", "*", "&", "!"].flatMap
    fun w => ["", "\uFEFF", "# c\n", "\n", " ", "\uFEFF# c\n"].flatMap fun f => [f ++ w, f ++ w ++ ": b", f ++ w ++ "\n"]

/-- words and fronts that put a tag, a block scalar or a single-quoted scalar behind a finished node -/
def finishedWords : List String :=
  ["!t ", "!!t ", "|\n", ">-\n", "'q'", "a", ": ", ":", "\n", " ", "  ", "- ", "? ", "&x ", ",", "...", "---"]

def finishedFronts : List (String × String) :=
  [("k: v\n", ""), ("? a\n", ""), ("- a\n", ""), ("[a]: b\n", ""), ("&x a: *x\n", ""), ("k: 'v'\n", ""),
   ("{a: b}\n", ""), ("--- a\n", ""), ("a\n", ""), ("k:\n  v\n", ""), ("- - a\n", ""), ("a", ""), ("'q'", ""),
   ("[a", "]"), ("{a: b", "}"), ("[[a]", "]")]

def finishedSweep (n : Nat) : List String := (upTo finishedWords n).flatMap fun w =>
  finishedFronts.flatMap fun (f, c) => if c.isEmpty then [f ++ w] else [f ++ w, f ++ w ++ c]

/-- the first `n` inputs with a step of arm `a` from the stream's start alone, on `Owed`'s twin; `bad` asks the
start twin false behind -/
def witness (rows : List String) (a : Arm) (mem bad : Bool) (n : Nat := 4) : List String :=
  (rows.filter fun i => (Tests.TraceEnum.traces i).isEmpty != mem && (steps i).1.any fun (s, s') =>
    armOf s == some a && atStream s && P868B.owedB i s && (!bad || !P868B.startB i s')).take n

/-! ## The rows of the build -/

/-- members of `startPop`, a step from the stream's start alone: every one on `Owed`'s twin with a node pending
behind and the start twin true; a third behind a byte-order mark; the alias arm takes no such step. -/
def rowStart : Bool := streamRow true startPop ==
  [[42, 42, 42, 0, 14, 0], [0, 0, 0, 0, 0, 0], [54, 54, 54, 0, 18, 0], [48, 48, 48, 0, 16, 0], [18, 18, 18, 0, 6, 0],
   [18, 18, 18, 0, 6, 0], [18, 18, 18, 0, 6, 0]]

/-- an alias first in the input: the scan twin takes no step at all, on a member or not — the scanner answers
`undefinedAlias` (`StartRestSplit.alias_not_at_stream` proves it of every prefix) -/
def rowAlias : Bool :=
  (["*x", "*x\n", "\uFEFF*x", "*x: a"].map fun i => ((steps i).1.length, !(Tests.TraceEnum.traces i).isEmpty)) ==
    [(0, true), (0, true), (0, true), (0, false)] && (["&x a: *x"].map fun i => (steps i).1.length) == [4]

/-- non-members: steps from the stream's start alone exist, `Owed`'s twin holds in front of none (vacuous) -/
def rowOut : Bool :=
  streamRow false ["&x\ta", "a: b: c", "&x &y a", "!t a: b: c", "a\n b: c", "&x a b: c: d", "!t [", "a: [", "&x - a",
    "a\tb: - c"] == [[3, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0]]

/-- the widening behind a finished node (item 1000's `reachRow`): a tag and a single-quoted scalar are reached behind
a scalar and behind an alias, the start twin true; no block scalar step has `StartRest`'s two hypotheses. -/
def rowFinished : Bool :=
  P1000.reachRow ["k: v\n!t a: b", "&x a: *x\n!t b: c", "k: v\n'q': b", "&x a: *x\n'q': c", "k: v\n|\n a", "- a\n!t b",
    "[a]: b\n!t c: d", "a\n|\n"] ==
  [[2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
   [17, 3, 3, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0]]

#guard rowStart
#guard rowAlias
#guard rowOut
#guard rowFinished

open Tests

/-- item 977's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P977.collect
  let state ← IO.mkRef ({ category := "P1007" } : Tests.TestCollector)
  check state "P1007 S members, a content step from the stream's start alone: on `Owed`'s twin, a node pending behind, the start twin true, a third behind a byte-order mark; the alias arm takes none" rowStart
  check state "P1007 A an alias first in the input: the scan twin takes no step (the scanner answers `undefinedAlias`), so `startAtStream` is vacuous at alias" rowAlias
  check state "P1007 O non-members: `Owed`'s twin holds in front of no step from the stream's start alone (vacuous)" rowOut
  check state "P1007 F behind a finished node: a tag and a single-quoted scalar reached behind a scalar and an alias, the start twin true; the block scalar unreached" rowFinished
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1007
