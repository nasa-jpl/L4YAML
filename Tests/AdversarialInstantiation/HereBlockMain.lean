import Tests.AdversarialInstantiation.HereBlockRows
open Tests.AdversarialInstantiation.P1001 L4YAML.Tests.Guards.OwedStepSplit Tests.AdversarialInstantiation
def show1 (nm : String) (rows : List String) : IO Unit := do
  let ts := (P941.parts rows 8).map fun p => Task.spawn fun _ => table p
  let t := ts.foldl (fun a x => a.zipWith (fun r r' => r.zipWith (fun c c' => c.zipWith (· + ·) c') r') x.get) (table [])
  let mem := (rows.filter fun i => !(Tests.TraceEnum.traces i).isEmpty).length
  IO.println s!"{nm}: {rows.length} inputs, {mem} members"
  for (a, k) in arms.zipIdx do
    IO.println s!"  {repr a} block={side t k true} flow={side t k false} cells={(t.getD k []).map (·.take 5)}"
def main (args : List String) : IO Unit := do
  show1 "ind" directedInd
  show1 "scalar" directedScalar
  show1 "close" directedClose
  show1 "sweep2" (P941.sweep 2)
  if args.contains "3" then show1 "sweep3" (P941.sweep 3)
