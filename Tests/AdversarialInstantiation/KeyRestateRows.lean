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

/-- The rows of every input of `rs` behind a property, by the input's class and the mirror of `PropKey`
(`refuted-levels`: where the scanner refusing at the property's step would refuse), counted. -/
def histM (rs : List String) : List (String × Nat) :=
  let ls := rs.flatMap fun r =>
    ((P1004.rows r).filter fun l => l != "other" && l != "flow").map fun l =>
      s!"cls {P869.cls r} | {(l.splitOn " | ").getD 4 ""}"
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The candidate earlier refusal, mirrored at the state a step leaves from: a property dispatched at depth 0
at the column of the sequence level on top of the preprocessed stack. -/
def earlyB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) => (c == '&' || c == '!') && p.flowLevel == 0 &&
      (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false)
  | _ => false

/-- The inputs of `rs` by class, whether a step of the scan's accepted prefix is a candidate refusal, and the
`refuted-levels` rows with no candidate at or before their step, counted. -/
def histE (rs : List String) : List (String × Nat) :=
  let ls := rs.map fun r =>
    let es := (pres r).map earlyB
    let unc := ((P1004.rows r).zipIdx.filter fun (l, i) =>
      (l.splitOn "refuted-levels").length > 1 && !(es.take (i + 1)).any id).length
    let rf := ((P1004.rows r).filter fun l => (l.splitOn "refuted-levels").length > 1).length
    s!"cls {P869.cls r} | {if es.any id then "early" else "-"} | {if rf > 0 then "refuted-levels" else "-"} | {if unc > 0 then "UNCOVERED" else "-"}"
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The doom invariant's candidate, a projection of the token array: walking the tokens with the stack of open
block collections and the flow depth, a property at depth 0 stands at the column of the sequence on top. -/
def doomB (s : ScannerState) : Bool := Id.run do
  let mut st : List (Bool × Nat) := []
  let mut d : Nat := 0
  let mut doom := false
  for t in s.tokens do
    match t.val with
    | .blockSequenceStart => st := (true, t.pos.col) :: st
    | .blockMappingStart => st := (false, t.pos.col) :: st
    | .blockEnd => st := st.drop 1
    | .flowSequenceStart | .flowMappingStart => d := d + 1
    | .flowSequenceEnd | .flowMappingEnd => d := d - 1
    | v => if v.isNodeProperty && d == 0 && st.head? == some (true, t.pos.col) then doom := true
  return doom

/-- The inputs of `rs` by class, a candidate refusal on the accepted prefix, and `doomB` on the states of the
prefix: at one before the first candidate (`pre`), failing at one behind it (`gap`), at the last (`last`). -/
def histDoom (rs : List String) : List (String × Nat) :=
  let ls := rs.map fun r =>
    let ps := pres r
    let k := (ps.map earlyB).findIdx id
    let ds := ps.map doomB
    let last := match scanNextToken (ps.getLastD (scanSeed r)) with | .ok (some t) => doomB t | _ => (ds.getLastD false)
    s!"cls {P869.cls r} | {if k < ps.length then "early" else "-"} | {if (ds.take (k + 1)).any id then "pre" else "-"} | {if k < ps.length && (ds.drop (k + 1)).any (!·) then "gap" else "-"} | {if last then "last" else "-"}"
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The inputs of `rs` by class: accepted, the parser's refusal, the scanner's. -/
def sizes (rs : List String) : List Nat := [0, 1, 2].map fun k => (rs.filter (P869.cls · == k)).length

/-- The first refused inputs of `rs` with a row that holds `pat`, of refusal `k`. -/
def examplesR (k pat : String) (n : Nat) (rs : List String) : List String :=
  ((rs.filter fun r => P869.cls r != 0 && (refusal r).startsWith k).filter fun r =>
    (P1004.rows r).any fun l => (l.splitOn pat).length > 1).take n

end Tests.AdversarialInstantiation.P1011
