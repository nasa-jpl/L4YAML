import Tests.AdversarialInstantiation.ScalarBareRows
open Tests.AdversarialInstantiation.P1008 Tests.AdversarialInstantiation
def sets : List (String × (Unit → List String)) :=
  [("sample", fun _ => sample), ("directed", fun _ => directed), ("scalar", fun _ => P1001.directedScalar), ("ind", fun _ => P1001.directedInd),
   ("non", fun _ => P1005.directedNon), ("prop", fun _ => P1006.directedProp), ("dedent", fun _ => P1006.directedDedent),
   ("sweep2", fun _ => P941.sweep 2), ("sweep3", fun _ => (P941.sweep 3).filter fun i => i.any (· == '|'))]
def main (args : List String) : IO Unit := do
  match args with
  | "witness" :: nm :: _ =>
    for (n, r) in sets do
      if n == nm then for w in witness (r ()) 12 do IO.println (repr w)
  | _ =>
    for (n, r) in sets do
      if args.isEmpty || args.contains n then
        let rows := r ()
        let ts := (P941.parts rows 8).map fun p => Task.spawn fun _ => tally p
        let t := ts.foldl (fun a x => a.zipWith (· + ·) x.get) [0, 0, 0, 0, 0]
        IO.println s!"{n}: {rows.length} inputs: {names.zip t}"
