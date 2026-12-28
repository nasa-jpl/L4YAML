import Tests.AdversarialInstantiation.IndentOpenRows
open Tests.AdversarialInstantiation
def show1 (nm : String) (rows : List String) : IO Unit := do
  let ts := (P941.parts rows 8).map fun p => Task.spawn fun _ => P1014.table p
  let t := ts.foldl (fun a x => a.zipWith P1014.add x.get) (P1014.table [])
  IO.println s!"{nm}: {rows.length} inputs"
  for (n, r) in ["IndOpen non", "IndOpen mem", "PreInd step non", "PreInd step mem", "PreInd no-step non", "PreInd no-step mem",
      "PreInd unreached non", "PreInd unreached mem"].zip t do
    IO.println s!"  {n}: {r}"
def sets : List (String × (Unit → List String)) :=
  [("stop", fun _ => P1014.directedStop), ("scalar", fun _ => P1001.directedScalar), ("ind", fun _ => P1001.directedInd),
   ("non", fun _ => P1005.directedNon), ("prop", fun _ => P1006.directedProp), ("dedent", fun _ => P1006.directedDedent),
   ("sweep2", fun _ => P941.sweep 2), ("sweep3", fun _ => P941.sweep 3)]
def main (args : List String) : IO Unit := do
  match args with
  | ["sample"] => IO.println s!"{P1014.sample.length} inputs: {P1014.table P1014.sample}"
  | ["witness", nm] => for (n, r) in sets do if n == nm then for w in P1014.witness (r ()) 12 do IO.println (repr w)
  | _ => for (n, r) in sets do if args.isEmpty || args.contains n then show1 n (r ())
