import Tests.AdversarialInstantiation.ScalarReadRows
open Tests.AdversarialInstantiation.P1005 L4YAML.Tests.Guards.OwedStatement Tests.AdversarialInstantiation
def show1 (nm : String) (rows : List String) : IO Unit := do
  let ts := (P941.parts rows 8).map fun p => Task.spawn fun _ => table p
  let t := ts.foldl (fun a x => a.zipWith (fun r r' => r.zipWith (· + ·) r') x.get) (table [])
  let mem := (rows.filter fun i => !(Tests.TraceEnum.traces i).isEmpty).length
  IO.println s!"{nm}: {rows.length} inputs, {mem} members; total={t.foldl (fun a r => a.zipWith (· + ·) r) (List.replicate 8 0)}"
  for (p, k) in parks.zipIdx do
    IO.println s!"  {repr p} bare={t.getD (2 * k) []} prop={t.getD (2 * k + 1) []}"
def main (args : List String) : IO Unit := do
  show1 "scalar" P1001.directedScalar
  show1 "ind" P1001.directedInd
  show1 "non" directedNon
  show1 "sweep2" (P941.sweep 2)
  if args.contains "3" then show1 "sweep3" (P941.sweep 3)
