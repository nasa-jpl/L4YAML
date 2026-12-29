module
public import Tests.AdversarialInstantiation.TailPeelRows
public meta import Tests.AdversarialInstantiation.TailPeelRows
public import Tests.AdversarialInstantiation.ScalarBareCollect

/-!
# Item 977 — no compact collection behind a property: the text as it stood against the cursor twin

Behind a property at a `-`, a `?` or an explicit `:`, `BlockHead` read the park's production, whose compact collection
opens at a column counted from the blanks; it reads a block node or comments there now.  Searches only.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P977
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum P868B
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)

/-- where the two texts differ -/
def touched (i : String) (s : ScannerState) : Bool :=
  s.flowLevel == 0 && !(propsOf s).isEmpty &&
    (parkOf s == .blockEntry || parkOf s == .key || (parkOf s == .value && explicitKey i s (topWidth s)))

/-- the text as it stood: item 955's -/
def before : P943.Fix := {P943.narrow with emptyKey := 3}
def cursorO (i : String) (s : ScannerState) : Bool := P943.cursorF before i s

/-- members then non-members: inputs with such a state; such states; on the cursor twin as it stood; dropped by the
restated text; admitted; the same three on `Owed`'s twin -/
def table (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 16 0
  for i in rows do
    let ss := (P943.states i).filter (touched i)
    if ss.isEmpty then continue
    let o := if (traces i).isEmpty then 8 else 0
    t := t.modify o (· + 1)
    for s in ss do
      let c := cursorO i s; let c' := cursorB i s
      let w := P943.owedF before i s; let w' := owedB i s
      for (b, j) in [true, c, c && !c', !c && c', w, w && !w', !w && w'].zipIdx do
        if b then t := t.modify (o + 1 + j) (· + 1)
  return t.toList

/-- non-member states the restated text dropped from the cursor twin, by park: `-`, `?`, explicit `:` -/
def dropped (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 3 0
  for i in rows do
    if (traces i).isEmpty then
      for s in (P943.states i).filter fun s => touched i s && cursorO i s && !cursorB i s do
        t := t.modify (if parkOf s == .blockEntry then 0 else if parkOf s == .key then 1 else 2) (· + 1)
  return t.toList

/-! ## The positions where the relation opens a compact collection after blanks -/

def sp (n : Nat) : String := String.ofList (List.replicate n ' ')
/-- indicator, what stands in front of it, what closes it -/
def inds : List (String × String × String) :=
  [("-", "", ""), ("?", "", ""), (":", "? a\n", ""), (": implicit", "k", ""), ("[", "", "]"), ("{", "", "}"), (",", "[a", "]"),
   ("? flow", "[", "]"), (": flow", "{a", "}")]
def runs : List (String × String) := [("none", ""), ("anchor", "&x"), ("tag", "!t"), ("anchor tag", "&x !t"), ("tag anchor", "!t &x")]
def bodies : List String := ["k: v", "\"q\": v", "[a]: v", ": v", "k", "- a", "? a", "!u k: v", "&y k: v"]
def nexts : List String := "" :: (List.range 7).flatMap fun j => ["z: w", "- b", ": w"].map ("\n" ++ sp j ++ ·)
/-- the inputs of a position and the offset of the state asked: behind the indicator, or behind the property run -/
def ask (ind pre post run : String) (b₀ b₁ : Nat) : List (String × Nat) :=
  let head := pre ++ String.ofList (ind.toList.take 1)
  let front := if run.isEmpty then head else head ++ sp b₀ ++ run
  bodies.flatMap fun b => nexts.map fun t => (front ++ sp b₁ ++ b ++ t ++ post, front.utf8ByteSize)

/-- steps from the state asked, members then non-members: on the twin as it stood in front; of them off it behind; the same
two on the twin -/
def fails (asks : List (String × Nat)) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 8 0
  for (i, off) in asks do
    for (s, s') in (steps i).1 do
      if s.offset == off && !(realToks s).isEmpty then
        let o := if (traces i).isEmpty then 4 else 0
        if cursorO i s then t := (t.modify o (· + 1)).modify (o + 1) (· + (!cursorO i s').toNat)
        if cursorB i s then t := (t.modify (o + 2) (· + 1)).modify (o + 3) (· + (!cursorB i s').toNat)
  return t.toList
/-- per position: indicator, run, blanks in front of the run, blanks behind it, `fails` -/
def positions (_ : Unit) : List (String × String × Nat × Nat × List (String × Nat)) :=
  inds.flatMap fun (ind, pre, post) => runs.flatMap fun (nm, r) => (if r.isEmpty then [0] else [1, 2, 3]).flatMap fun b₀ =>
    [1, 2, 3].map fun b₁ => (ind, nm, b₀, b₁, ask ind pre post r b₀ b₁)

/-! ## Pinned rows -/

/-- `fails` summed over one indicator's runs of a kind and the blanks 1 and 2 -/
def rowAt (ind : String) (none : Bool) : List Nat :=
  ((positions ()).filter fun p => p.1 == ind && (p.2.1 == "none") == none && p.2.2.1 ≤ 2 && p.2.2.2.1 ≤ 2).foldl
    (fun r p => P943.addL r (fails p.2.2.2.2)) (List.replicate 8 0)
/-- item 973's shape: the restated twin refuses the state in front of the step the old one lost -/
def refuters : List (String × Nat) :=
  [("- &x  !t k: v\n   z: w", 4), ("- &x  k: v\n   z: w", 4), ("? !t  \"q\": v\n   z: w", 4), ("? a\n: &x  [a]: v\n   z: w", 8)]
#guard refuters.all fun (i, off) => (traces i).isEmpty && fails [(i, off)] == [0, 0, 0, 0, 1, 1, 0, 0]
-- a compact collection directly behind the indicator is read as before
#guard ["-  k: v\n   z: w", "?  k: v\n   z: w", "-  - a\n   - b"].all fun i => fails [(i, 1)] == [1, 0, 1, 0, 0, 0, 0, 0]
-- not of this item: in a flow sequence an implicit key on two lines, refused by the parser, is still lost at its scalar
#guard fails [("[&x k\n : w]", 3)] == [0, 0, 0, 0, 1, 1, 1, 1]

def expectedAt : List (List Nat) :=
  [[668, 0, 668, 0, 90, 84, 0, 0], [756, 0, 756, 0, 90, 84, 0, 0], [756, 0, 756, 0, 90, 84, 0, 0],
   [134, 0, 134, 0, 0, 0, 0, 0], [152, 0, 152, 0, 0, 0, 0, 0], [152, 0, 152, 0, 0, 0, 0, 0]]
def expectedTable : List (List Nat) :=
  [[64, 106, 106, 0, 0, 106, 0, 0, 56, 95, 33, 5, 0, 0, 0, 0], [356, 517, 517, 0, 0, 517, 0, 0, 316, 395, 314, 10, 0, 0, 0, 0]]

/-- item 1008's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1008.collect
  let state ← IO.mkRef ({ category := "P977" } : Tests.TestCollector)
  check state "P977 P behind `-`, `?`, an explicit `:`, blanks 1 or 2 on both sides of a property run: no member step lost by either text; the non-member steps the old text lost start off the cursor twin now; with no property in front, equal" (["-", "?", ":"].map (rowAt · false) ++ ["-", "?", ":"].map (rowAt · true) == expectedAt)
  check state "P977 M the states the restatement touches, 2874 inputs of items 962 and 971: 623 at members, none dropped, none admitted; 490 at non-members, 15 dropped, none admitted; none moves on `Owed`'s twin" ([P971.pop, P962.pop].map table == expectedTable)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P977
