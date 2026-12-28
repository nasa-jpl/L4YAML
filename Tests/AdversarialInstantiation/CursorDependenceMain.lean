module
public import Tests.AdversarialInstantiation.CursorDependenceRows
open Tests.AdversarialInstantiation.CursorDep Tests.AdversarialInstantiation L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit

/-! `lake exe cursordependence [main|redundant|readwrite|all] [population …]`: the cursor dependence probe.  Read by
hand, twice; not a gate.  Zero collisions is evidence on the populations read, not a proof. -/

def pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')
def cell (n : Nat) : String := pad (toString n) 9

/-- The state a row stands for, re-read. -/
def stateAt (inputs : Array String) (r : Array Nat) : String × ScannerState :=
  let i := inputs[r[0]!]!
  (i, (statesOf i)[r[1]!]!)

def showWit (inputs : Array String) (rows : Array (Array Nat)) (w : Nat × Nat) (col : Option Nat) : IO Unit := do
  for ri in [w.1, w.2] do
    let (i, s) := stateAt inputs rows[ri]!
    let v := view i s
    let field := match col with
      | some c => s!" {viewCols[c]!.1} = {viewCols[c]!.2.2 v}"
      | none => ""
    IO.println ((s!"      {repr i} state {rows[ri]![1]!} offset {s.offset}{field} tokens {sh (s.tokens.toList.map (·.val))}").take 420).toString

def mainTable (inputs : Array String) (rows : Array (Array Nat)) (lens : Array Nat) : IO Unit := do
  let cols := (List.range nView).map vAt |>.toArray
  for (side, sel) in [("members", fun (r : Array Nat) => r[2]! == 1), ("non-members", fun r => r[2]! == 0),
      ("all", fun _ => true)] do
    let cs := keys.map fun (_, _, k) => collide rows lens sel (keyOf k) cols
    IO.println s!"\n== field x key, {side}: groups in which the field takes more than one value =="
    IO.println s!"{pad "states" 26}{"".intercalate (cs.map fun c => cell c.states)}"
    IO.println s!"{pad "groups" 26}{"".intercalate (cs.map fun c => cell c.groups)}"
    IO.println s!"{pad "groups of 2 or more" 26}{"".intercalate (cs.map fun c => cell c.multi)}"
    IO.println s!"{pad "field" 26}{"".intercalate (keys.map fun k => pad k.1 9)}"
    for j in [0:nView] do
      IO.println s!"{pad viewCols[j]!.1 26}{"".intercalate (cs.map fun c => cell c.hits[j]!)}"
    if side == "all" then
      IO.println "\n== smallest witness pair found, per key and field (all states) =="
      for (k, c) in keys.zip cs do
        if k.1 != "K0" then
          for j in [0:nView] do
            if let some w := c.wit[j]! then
              let (i1, s1) := stateAt inputs rows[w.1]!
              let (i2, s2) := stateAt inputs rows[w.2]!
              let real := decide (viewCols[j]!.2.2 (view i1 s1) ≠ viewCols[j]!.2.2 (view i2 s2)) || j + 2 ≥ nView
              IO.println s!"  {k.1} / {viewCols[j]!.1}{if real then "" else "  (HASH COLLISION, not a witness)"}"
              showWit inputs rows w (if j + 2 ≥ nView then none else some j)

def redundantTable (inputs : Array String) (rows : Array (Array Nat)) (lens : Array Nat) : IO Unit := do
  IO.println "\n== A. every field of ScannerState: the smallest set of other fields found that determines it =="
  IO.println s!"states {rows.size}"
  let ts := (List.range nState).map fun f => Task.spawn fun _ => smallest rows lens f
  for f in [0:nState], t in ts do
    match t.get with
    | .ok ks => IO.println s!"{pad stateCols[f]!.1 22}0 collisions given \{{", ".intercalate (ks.map fun k => stateCols[k]!.1)}}"
    | .error (c, w) =>
      IO.println s!"{pad stateCols[f]!.1 22}NOT determined by all the others: {c} groups"
      if let some w := w then showWit inputs rows w none
  IO.println "\n-- each field against each single other field: collisions --"
  IO.println s!"{pad "" 22}{"".intercalate ((List.range nState).map fun g => pad (toString g) 8)}"
  let ts := (List.range nState).map fun f => Task.spawn fun _ =>
    (List.range nState).map fun g => if f == g then 0 else (depCount rows lens f [g]).1
  for f in [0:nState], t in ts do
    IO.println s!"{pad s!"{f} {stateCols[f]!.1}" 22}{"".intercalate (t.get.map fun n => pad (toString n) 8)}"

def armName (a : Nat) : String := if a == 0 then "(none)" else ((Arm.all[a - 1]?).elim "?" sh).replace "L4YAML.Tests.Guards.OwedStepSplit.Arm." ""

def addT (a b : Array (Array (Nat × Nat × Nat))) : Array (Array (Nat × Nat × Nat)) :=
  a.zipWith (fun x y => x.zipWith (fun (p, q, r) (p', q', r') => (p + p', q + q', r + r')) y) b

def readWriteTable (inputs : Array String) (rows : Array (Array Nat)) : IO Unit := do
  let head := s!"{pad "arm" 14}{pad "steps" 9}{"".intercalate ((List.range nState).map fun g => pad (toString g) 15)}"
  IO.println s!"\nfields: {", ".intercalate ((List.range nState).map fun g => s!"{g} {stateCols[g]!.1}")}"
  IO.println "\n== B1. write: steps of the arm that change the field =="
  IO.println head
  let w := writes rows
  for a in [1:19] do
    IO.println s!"{pad (armName a) 14}{cell w[a]!.1}{"".intercalate (w[a]!.2.toList.map fun n => pad (toString n) 15)}"
  let empty := (List.range 18).flatMap fun a => (List.range nState).filterMap fun f =>
    if w[a + 1]!.2[f]! == 0 then some s!"{armName (a + 1)}/{f}" else none
  IO.println s!"empty write cells ({empty.length} of {18 * nState}): {" ".intercalate empty}"
  IO.println "\n== B2. read, on reached states only: pairs of pre-states that agree on every other field and differ on this one =="
  IO.println "cell: pairs / outcome differs elsewhere / outcome differs in the field alone, not by copying"
  IO.println head
  let ts := (List.range nState).map fun f => Task.spawn fun _ => readsReached rows f
  let rr := ts.map (·.get)
  for a in [1:19] do
    IO.println s!"{pad (armName a) 14}{cell w[a]!.1}{"".intercalate (rr.map fun (t, _) => let (p, o, s) := t[a]!; pad s!"{p}/{o}/{s}" 15)}"
  let none' := (List.range nState).filter fun f => rr[f]!.1.all fun (p, _, _) => p == 0
  IO.println s!"fields with no such pair of reached states under any arm: {", ".intercalate (none'.map fun f => stateCols[f]!.1)}"
  IO.println "\n== B3. read, by changing one field of a reached pre-state (states no scan need reach) =="
  IO.println "cell: mutants / outcome differs elsewhere (status, or another field) / outcome differs in the field alone, not by copying"
  IO.println head
  let n := inputs.size
  let ts := (List.range 128).map fun c => Task.spawn fun _ => readsMutated inputs (c * n / 128) ((c + 1) * n / 128)
  let t := ts.foldl (fun a x => addT a x.get) (Array.replicate 19 (Array.replicate nState (0, 0, 0)))
  for a in [1:19] do
    IO.println s!"{pad (armName a) 14}{cell w[a]!.1}{"".intercalate (t[a]!.toList.map fun (p, o, s) => pad s!"{p}/{o}/{s}" 15)}"
  let unread := (List.range 18).flatMap fun a => (List.range nState).filterMap fun f =>
    let (p, o, s) := t[a + 1]![f]!
    if p != 0 && o == 0 && s == 0 then some s!"{armName (a + 1)}/{f}" else none
  let untried := (List.range 18).flatMap fun a => (List.range nState).filterMap fun f =>
    if t[a + 1]![f]!.1 == 0 then some s!"{armName (a + 1)}/{f}" else none
  IO.println s!"cells where no mutant changed the outcome ({unread.length}): {" ".intercalate unread}"
  IO.println s!"cells with no mutant tried ({untried.length}): {" ".intercalate untried}"

public def main (args : List String) : IO UInt32 := do
  if args.contains "--fingerprint" then
    IO.println "unreleased"
    return 1
  let mode := args.headD "all"
  let want := args.drop 1
  let chosen := pops.filter fun p => want.isEmpty || want.contains p.1
  IO.println "cursor dependence probe; zero collisions is evidence on the populations read, not a proof"
  IO.println "\n== populations =="
  let mut all : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for (n, what, f) in chosen do
    let l := f ()
    let mut fresh := 0
    for i in l do
      if !seen.contains i then
        seen := seen.insert i; all := all.push i; fresh := fresh + 1
    IO.println s!"{pad n 10}{pad (toString l.length) 9}new {pad (toString fresh) 9}{what}"
  let lens := all.map (·.length)
  let rows := allRows all
  let mem := (rows.filter fun r => r[1]! == 0 && r[2]! == 1).size
  IO.println s!"inputs {all.size} (members {mem}, non-members {all.size - mem}); reached states {rows.size}; steps {rows.size - all.size}"
  let st := (List.range 12).map fun k => (rows.filter fun r => r[1]! != 0 && false || r[4]! == k).size
  IO.println s!"states by what the scanner does next (step, stop, then the refusals by constructor): {st}"
  IO.println s!"keys: {"; ".intercalate (keys.map fun (n, w, _) => s!"{n} = {w}")}"
  if mode == "main" || mode == "all" then mainTable all rows lens
  if mode == "redundant" || mode == "all" then redundantTable all rows lens
  if mode == "readwrite" || mode == "all" then readWriteTable all rows
  return 0
