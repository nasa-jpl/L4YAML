module

public import Tests.AdversarialInstantiation.PropKeyRows
public meta import Tests.AdversarialInstantiation.PropKeyRows

@[expose] public section

/-!
# Item 1011 — the two forms of a `K` restatement against the steps where `PropKey` is refuted: rows

No flip, no library edit.  Form A states `K` on inputs with a hypothesis of the whole input (a scan
that succeeds, or a parse); form B carries a Boolean of the step's state.  A row is item 1004's row of
a refused input, with the input's class in front: `scan` (the scanner refuses), `parse` (the scan
succeeds, the parser refuses).  Search readings, no proof.
-/

namespace Tests.AdversarialInstantiation.P1011
open L4YAML L4YAML.Scanner

/-- A refused input's class: the scanner's refusal or the parser's. -/
def refusal (r : String) : String :=
  if P869.cls r == 2 then "scan" else
    match L4YAML.TokenParser.parseYaml r with
    | .error e => "parse " ++ (((toString (repr e)).splitOn " ").getD 0 "")
    | .ok _ => "parse"

/-- Item 1004's member rows of the refused inputs of `rs`, by the input's refusal, counted. -/
def histR (rs : List String) : List (String × Nat) :=
  let ls := (rs.filter (P869.cls · != 0)).flatMap fun r =>
    ((P1004.rows r).filter fun l => l != "other" && l != "flow").map (refusal r ++ " | " ++ ·)
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The constructor of the scan's refusal of `r`. -/
def errKind (r : String) : String :=
  match scan r with
  | .error e => (((toString (repr e)).splitOn " ").getD 0 "").replace "L4YAML.ScanError." ""
  | .ok _ => "-"

/-- The `refuted-levels` rows of the refused inputs of `rs`, by the accepted steps left behind the row's
step before the scan's refusal (`0`: the next step is the refusal), counted. -/
def histD (rs : List String) : List (String × Nat) :=
  let ls := (rs.filter (P869.cls · != 0)).flatMap fun r =>
    let l := P1004.rows r
    (l.zipIdx.filter fun (x, _) => (x.splitOn "refuted-levels").length > 1).map fun (x, i) =>
      s!"{refusal r} | {errKind r} | left {l.length - 1 - i} | {(x.splitOn " | fold: ").getD 1 ""}"
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The states a scan of `r` steps from, one per accepted step (the rows of `P1004.rows`, in order). -/
def pres (r : String) : List ScannerState := Id.run do
  let mut s := scanSeed r
  let mut out : List ScannerState := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) => out := out ++ [s]; s := t
    | _ => fuel := 0
  return out

/-- `PropRunFull`, decided: the last two tokens are properties. -/
def runB (s : ScannerState) : Bool :=
  match s.tokens.toList.reverse with
  | t₂ :: t₁ :: _ => t₂.val.isNodeProperty && t₁.val.isNodeProperty
  | _ => false

/-- Item 1004's silent member rows of the accepted inputs of `rs` on item 1010's text: a row behind
`PropFull` reads `PropRunFull`'s mirror (`runB`) at the state it steps from, counted. -/
def histF (rs : List String) : List (String × Nat) :=
  let ls := (rs.filter (P869.cls · == 0)).flatMap fun r =>
    (((P1004.rows r).zip (pres r)).filter fun (l, _) => (l.splitOn "silent").length > 1).map fun (l, s) =>
      if (l.splitOn "`PropFull`").length > 1 then
        (if runB s then "run full | " else "run not full (produced, item 1010) | ") ++ l
      else "- | " ++ l
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The inputs of `rs` by class: accepted, the parser's refusal, the scanner's. -/
def sizes (rs : List String) : List Nat := [0, 1, 2].map fun k => (rs.filter (P869.cls · == k)).length

/-- The first refused inputs of `rs` with a row that holds `pat`, of refusal `k`. -/
def examplesR (k pat : String) (n : Nat) (rs : List String) : List String :=
  ((rs.filter fun r => P869.cls r != 0 && (refusal r).startsWith k).filter fun r =>
    (P1004.rows r).any fun l => (l.splitOn pat).length > 1).take n

end Tests.AdversarialInstantiation.P1011
