module
public import Tests.AdversarialInstantiation.PropWalkRows
public import Tests.AdversarialInstantiation.SingleQuotedBareRows
public meta import Tests.AdversarialInstantiation.PropWalkRows

/-!
# Item 962 — `HeadPeel .bare`: rows before its proof

Two rows.  `parkRow` files the bare steps of `anchor` and `tag` by the park in front, with the head's readings the
tails and the stream's rest finish: how many stop in front of the property, how many the head behind it reads, how
many neither.  `nodeRow` reads the proof's core at every property of an input, outside any scan: a block node read
there is comments, or a block node behind the property, or a mapping's first key at the property.
Searches over the grammar's mirror, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P962
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.TraceEnum
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)
open Tests.AdversarialInstantiation.P954 (arms)

def parks : List Park :=
  [.streamStart, .documentStart, .documentEnd, .directive, .value, .blockEntry, .key, .finished, .other]

/-- `HeadPeel`'s two disjuncts at one step: finished readings in front of the property, behind it, neither -/
def peelAt (i : String) (s s' : ScannerState) : List Nat :=
  let q := skipSep (surf i s)
  let fin := fun m => (tseq (P868B.tails i s (levelsOf s)) P868B.rest m).any (·.1.chars.isEmpty)
  let ends := ((P868B.blockHead i s (surf i s)).map (·.1)).eraseDups.filter fin
  let ends' := (P868B.blockHead i s' (surf i s')).map (·.1)
  let stop := fun m : SurfPos => skipSep m == q && (m.col == 0 || m.chars.isEmpty || (levelsOf s).isEmpty)
  let kept := fun m : SurfPos => ends'.contains m && levelsOf s' == levelsOf s
  [ends.countP stop, ends.countP fun m => !stop m && kept m, ends.countP fun m => !stop m && !kept m]

/-- per park: bare steps of the two arms from the cursor twin, members and non-members; then `peelAt` summed -/
def parkRow (rows : List String) : List (List Nat) := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 9 (Array.replicate 5 0)
  for i in rows do
    let off := if (traces i).isEmpty then 1 else 0
    for (s, s') in (steps i).1 do
      if front s == 0 && P868B.cursorB i s && (armOf s).any arms.contains then
        t := t.modify ((parks.idxOf? (parkOf s)).getD 8) fun c => Id.run do
          let mut c := c.modify off (· + 1)
          for (n, j) in (peelAt i s s').zipIdx do c := c.modify (2 + j) (· + n)
          return c
  return t.toList.map (·.toList)

/-- the ends of the property at `q` with no `!` or `<` behind -/
def propEnds (q : SurfPos) : List SurfPos := (sAnchorProperty q ++ sTagProperty q).filter P954.tagStop

/-- the ends of a mapping's first key at `q`, its `:`, its value and the mapping's other entries -/
def keyAt (q : SurfPos) : List SurfPos :=
  ((tseq tImplicitKey (tseq (lift (glit ':')) (tseq (talt (tBlockNode (q.col + 1) .blockOut) (lift sSLComments))
    (tCompactMapTail q.col)))) q).map (·.1)

/-- the core at one position in front of a property: readings of the block node; as comments; behind the property;
as a key; none of the three -/
def nodeAt (n : Nat) (c : YamlContext) (a : SurfPos) : List Nat :=
  let q := skipSep a
  match propEnds q with
  | [x] =>
    let ends := ((tBlockNode n c a).map (·.1)).eraseDups
    let com := sSLComments a
    let behind := (tBlockNode n c x).map (·.1)
    let key := keyAt q
    [ends.length, ends.countP com.contains, ends.countP behind.contains, ends.countP key.contains,
      ends.countP fun m => !com.contains m && !behind.contains m && !key.contains m]
  | _ => [0, 0, 0, 0, 0]

/-- `nodeAt` at every suffix of the inputs whose separations end at a property, at the column it has there and an
indentation up to it, in both contexts -/
def nodeRow (rows : List String) : List Nat := Id.run do
  let mut r := [0, 0, 0, 0, 0]
  for i in rows do
    let cs := i.toList
    for k in [0:cs.length] do
      let col := ((cs.take k).reverse.takeWhile (· != '\n')).length
      let a : SurfPos := ⟨cs.drop k, col⟩
      if (skipSep a).chars.head?.any fun c => c == '&' || c == '!' then
        for n in [0:min col 2 + 1] do
          for c in [YamlContext.blockIn, .blockOut] do r := List.zipWith (· + ·) r (nodeAt n c a)
  return r

/-- a property behind each park, with a scalar, a block scalar, a collection, a key and nothing behind it -/
def pop : List String :=
  let ctx := ["", "---\n", "--- ", "a\n...\n", "%YAML 1.2\n---\n", "k: ", "k:\n  ", "? ", "? a\n: ", "- ", "- - ", "a: b\n",
    "k:\n  a: b\n  ", "k:\n  a: b\n",
    "k:\n", "k: # c\n", "?\n", "- k:\n", "- k:\n  ", "- ? a\n  :\n", "-\n", "- -\n", "- -\n  ", "a\n...\n# c\n"]
  let props := ["&x", "!t", "!!str", "&x !t", "!t\n  &x", "!<t:x> # c\n\n  &x"]
  let tails := ["", " v", " |\n   v", " >\n   v", "\n    - v", "\n    a: b", " v: w", " : w", ": w", " # c", " [v]", "\n  v",
    "\n...\n", "\n---\nv", " \"q\": w\n", " v: w\n  c: d"]
  ctx.flatMap fun c => props.flatMap fun p => tails.map fun t => c ++ p ++ t

/-! ## Directed rows -/

-- the step stops in front of the property at a closed level, and at a finished node
#guard ["k:\n&x a: b", "k: # c\n!t a: b", "?\n&x a: b", "a: b\n&x c: d"].all fun i =>
  (parkRow [i]).all (·.getD 4 0 == 0) && (parkRow [i]).any (·.getD 2 0 != 0)
-- the head behind the property reads the node, the key, and the empty key
#guard ["&x v", "&x |\n v", "&x\n- v", "k: &x v", "- !t v: w", "&x : w", "--- !t\n  &x v", "a\n...\n&x v: w"].all fun i =>
  (parkRow [i]).all (·.getD 4 0 == 0) && (parkRow [i]).any (·.getD 3 0 != 0)
#guard (nodeRow ["k: &x v", "&x v: w", "- !t : w", "&x\n- v", "k:\n&x a: b"]).getD 4 1 == 0

/-! ## The pinned population

2,304 inputs.  Empty: no non-member step (item 954's empty side), no bare step behind a directive or at `other`; a
reading stops in front of the property only at `value`, `key` and `finished`. -/

def expectedPark : List (List Nat) :=
  [[92, 0, 0, 92, 0], [264, 0, 0, 264, 0], [184, 0, 0, 184, 0], [0, 0, 0, 0, 0], [312, 0, 40, 272, 0],
   [152, 0, 0, 152, 0], [108, 0, 12, 96, 0], [40, 0, 40, 0, 0], [0, 0, 0, 0, 0]]
def expectedNode : List Nat := [71176, 29568, 37128, 4480, 0]

/-- item 954's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P959.collect
  let state ← IO.mkRef ({ category := "P962" } : Tests.TestCollector)
  check state "P962 P the bare steps of `anchor` and `tag` per park, 2304 inputs: 1152 member steps, every finished reading of the head stops in front of the property (92) or is read behind it (1060)" (parkRow pop == expectedPark)
  check state "P962 N a block node read at a property, 71176 readings: comments, a node behind the property, or a mapping's first key at it" (nodeRow pop == expectedNode)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P962
