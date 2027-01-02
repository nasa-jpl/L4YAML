import Lean
import L4YAML.Proofs.GrammarEquivalence.ScanSitesUnraised

/-! The census half of `ScanSitesUnraised`: the pins and the commands that check them.
The statements and proofs are in `L4YAML/Proofs/GrammarEquivalence/ScanSitesUnraised.lean`. -/

open L4YAML L4YAML.Scanner

/-! ## The raise sites on `scan`'s path, off the environment (item 904)

Every constant of the library that `scan`'s definition reaches, and the occurrences of each constructor of
`ScanError` in its value: a count of raise sites that no search of the source makes.  `scanLoopFull` is not
reached, so its two raises are not counted; the type's own instances are left out. -/

namespace L4YAML.Tests.Guards.ScanSiteCensus
open Lean

/-- the occurrences of each constant in a term -/
partial def occ (e : Expr) (acc : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
  match e with
  | .const n _ => acc.insert n (acc.getD n 0 + 1)
  | .app f a => occ a (occ f acc)
  | .lam _ t b _ | .forallE _ t b _ => occ b (occ t acc)
  | .letE _ t v b _ => occ b (occ v (occ t acc))
  | .mdata _ b | .proj _ _ b => occ b acc
  | _ => acc

/-- the constants of `L4YAML` that `root` reaches, each with the constants of its value -/
def reach (env : Environment) (root : Name) : Array (Name × Std.HashMap Name Nat) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut out := #[]
  for _ in [0 : env.constants.fold (fun n _ _ => n + 1) 0] do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n || (`L4YAML.ScanError).isPrefixOf n then continue
    seen := seen.insert n
    let some v := (env.find? n).bind (·.value? (allowOpaque := true)) | continue
    let m := occ v {}
    out := out.push (n, m)
    todo := todo ++ (m.toList.map (·.1)).filter fun c => (`L4YAML).isPrefixOf c && !seen.contains c
  return out

/-- per constructor index with a site, the number of sites; then their sum and the functions that hold one -/
def expectedScanSites : String :=
  "0:11 1:1 2:4 3:2 4:1 5:1 6:1 7:1 8:1 9:5 10:1 12:1 13:3 14:3 15:1 16:3 17:2 18:1 19:3 20:4 21:1 22:3 23:2 24:2 " ++
  "25:2 26:1 30:6 32:1 33:1 34:3 35:2 36:5 37:1 38:2 40:1 41:1 42:1 43:1 44:1 45:1 46:1 sites=89 functions=41"

run_cmd do
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "ScanSiteCensus: no `ScanError`"
  let r := reach env ``L4YAML.Scanner.scan
  let per := ii.ctors.map fun c => (r.map fun (_, m) => m.getD c 0).foldl (· + ·) 0
  let fns := (r.filter fun (_, m) => ii.ctors.any fun c => m.getD c 0 > 0).size
  let got := " ".intercalate ((per.zipIdx.filter (·.1 > 0)).map fun (n, k) => s!"{k}:{n}") ++
    s!" sites={per.sum} functions={fns}"
  if got != expectedScanSites then
    throwError "ScanSiteCensus moved.\nexpected: {expectedScanSites}\ngot:      {got}"

end L4YAML.Tests.Guards.ScanSiteCensus

