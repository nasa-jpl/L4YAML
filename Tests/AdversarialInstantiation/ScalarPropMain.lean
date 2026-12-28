import Tests.AdversarialInstantiation.ScalarPropRows
open Tests.AdversarialInstantiation.P1006 L4YAML.Tests.Guards.OwedStatement Tests.AdversarialInstantiation
def add (a b : List Nat) : List Nat := a.zipWith (· + ·) b
def show1 (nm : String) (rows : List String) : IO Unit := do
  let ts := (P941.parts rows 8).map fun p => Task.spawn fun _ => table p
  let t := ts.foldl (fun a x => a.zipWith add x.get) (table [])
  let zero := names.map fun _ => 0
  let pick := fun (f : Nat → Bool) => (t.zipIdx.filter fun (_, k) => f k).foldl (fun a r => add a r.1) zero
  IO.println s!"{nm}: {rows.length} inputs"
  let cols := [("bare/non", fun k => k % 4 == 0), ("bare/mem", fun k => k % 4 == 1), ("prop/non", fun k => k % 4 == 2),
    ("prop/mem", fun k => k % 4 == 3)]
  for (n, j) in names.zipIdx do
    IO.println s!"  {j} {n}: {cols.map fun (c, f) => (c, (pick f).getD j 0)}"
  for (p, k) in P1005.parks.zipIdx do
    IO.println s!"  park {repr p}: states, on twin, steps on twin, bar readings, separation readings, by {cols.map (·.1)}: {(List.range 4).map fun j =>
      let r := t.getD (4 * k + j) zero; [0, 1, 11, 2, 4].map (r.getD · 0)}"
def sets : List (String × (Unit → List String)) :=
  [("scalar", fun _ => P1001.directedScalar), ("ind", fun _ => P1001.directedInd), ("non", fun _ => P1005.directedNon),
   ("prop", fun _ => directedProp), ("dedent", fun _ => directedDedent), ("sweep2", fun _ => P941.sweep 2),
   ("sweep3", fun _ => (P941.sweep 3).filter fun i => i.any (· == '|'))]
def main (args : List String) : IO Unit := do
  match args with
  | ["sample"] => IO.println s!"{P1013.sample.length} inputs: {P1013.reading P1013.sample}"
  | "witness" :: nm :: ks =>
    for (n, r) in sets do
      if n == nm then for w in witness (r ()) (ks.map String.toNat!) 12 do IO.println (repr w)
  | _ => for (n, r) in sets do if args.isEmpty || args.contains n then show1 n (r ())
