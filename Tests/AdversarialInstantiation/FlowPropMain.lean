import Tests.AdversarialInstantiation.FlowPropRows
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P978

def popOf : String → List String
  | "w2" => P941.sweep 2 | "w3" => P941.sweep 3 | "flow" => P930.flowSweep | "prop" => P930.propSweep
  | "flowTag" => P954.popFlowTag () | "outer" => outer | "block" => ["", "- ", "? ", "k: "].flatMap fun f => rowsAt f "" | "positions" => (P977.positions ()).flatMap (·.2.2.2.2.map (·.1))
  | n => ((places.find? (·.1 == n)).map fun (_, a, b) => rowsAt a b).getD []

def main (args : List String) : IO Unit := do
  for a in if args.isEmpty then places.map (·.1) ++ ["outer", "positions", "flow", "flowTag", "w2", "w3"] else args do
    let p := popOf a
    if (← IO.getEnv "PROVED").isSome then
      IO.println s!"{a}: {p.length} inputs; proved {P955.par p proved P943.addL (List.replicate 18 0)}"
      continue
    IO.println s!"{a}: {p.length} inputs; table {P955.par p table P943.addL (List.replicate 16 0)}"
    let t := P955.par p fails P943.addL (List.replicate 288 0)
    for k in List.range 36 do
      let r := (t.drop (8 * k)).take 8
      if r.any (· != 0) then
        IO.println s!"  arm {k / 4} prop {k / 2 % 2} {if k % 2 == 0 then "mem" else "non"} {r}"
    (← IO.getStdout).flush
