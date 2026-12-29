module

public import Tests.AdversarialInstantiation.AboveLeftPrice
public meta import Tests.AdversarialInstantiation.AboveLeftPrice
public meta import Tests.AdversarialInstantiation.ContentRestClassesRows
public meta import Tests.AdversarialInstantiation.ContentRestClassesPrice

/-!
# Item 950 — the strict-right twins, rows before the proof

One row per state whose preprocess reads `&`, `!` or `*`: the content dispatch, where it succeeds,
ends strictly right of the landing and on its line.  A search, not a proof.
-/

namespace Tests.AdversarialInstantiation.P950
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- Per state: the character read, and (same line, strictly right) where the dispatch succeeds. -/
def rows (r : String) : List (Char × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (q, c)) =>
      if c == '&' || c == '!' || c == '*' then
        match scanNextToken_dispatchContent q c with
        | .ok s' => out := out ++ [(c, s'.line == q.line, decide (q.col < s'.col))]
        | _ => pure ()
    | _ => pure ()
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- Reach at `&`, at `!`, at `*`; then the refuters: off the line, not strictly right. -/
def preds : List (Char × Bool × Bool → Bool) :=
  [fun x => x.1 == '&', fun x => x.1 == '!', fun x => x.1 == '*', fun x => !x.2.1, fun x => !x.2.2]

def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

#guard [P918.pop2, P926.pop, P918.pop 3, P931.extra, P929.dedent, P928.flowPop, P945.extra, P948.deep].map tally ==
  [[(3532, 10868), (2942, 8226), (225, 321), (0, 0), (0, 0)],
  [(17000, 40810), (15480, 29875), (1620, 2475), (0, 0), (0, 0)],
  [(8056, 12504), (7012, 10095), (0, 0), (0, 0), (0, 0)], [(36, 27), (10, 3), (21, 4), (0, 0), (0, 0)],
  [(6, 5), (4, 5), (0, 0), (0, 0), (0, 0)], [(1725, 14655), (1545, 13785), (0, 0), (0, 0), (0, 0)],
  [(31, 42), (12, 13), (0, 0), (0, 0), (0, 0)], [(567, 2331), (468, 1842), (0, 144), (0, 0), (0, 0)]]

end Tests.AdversarialInstantiation.P950
