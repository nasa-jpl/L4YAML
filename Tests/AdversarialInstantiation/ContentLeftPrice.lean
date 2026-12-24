module

public import Tests.AdversarialInstantiation.RunCrossBody
public meta import Tests.AdversarialInstantiation.RunCrossBody

@[expose] public section

namespace Tests.AdversarialInstantiation.P926
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The candidate: the last real token is a property on an earlier line (`CrossedProp` without its
`runLineCrossPos? = none`). -/
def propAboveB (p : ScannerState) : Bool :=
  match prevRealIdx? p.tokens p.tokens.size with
  | some i => p.tokens[i]!.val.isNodeProperty && decide (p.tokens[i]!.pos.line < p.line)
  | none => false

def finB (t : ScannerState) : Bool := P269.nodeLastB t || P917.stayPropB t

/-- Every content step behind no node, at depth 0:
(left, kind, dirs, level at col, realPrev, propAbove, run crossed, arm behind, FinishedLast behind, stop why) -/
def rows (r : String) : List (Bool × String × Bool × Bool × Bool × Bool × Bool × String × Bool × String) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s then
          out := out ++ [(decide ((p.col : Int) ≤ p.currentIndent), P914.kind c, s.allowDirectives,
            p.indents.any (fun e => e.column == (p.col : Int)), P287.realPrevB p, propAboveB p,
            (runLineCrossPos? p.tokens).isSome, P914.arm t, finB t,
            if P287.contentClearB s p c then "clear" else P914.why s p c)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

def bump {α} [BEq α] (a : List (α × Nat × String)) (key : α) (r : String) : List (α × Nat × String) :=
  match a.find? (·.1 == key) with
  | some _ => a.map fun e => if e.1 == key then (e.1, e.2.1 + 1, e.2.2) else e
  | none => a ++ [(key, 1, r)]

/-- The candidate's premises: at or left, flag down, a level at the column, no real predecessor, a property above. -/
def prem (x : Bool × String × Bool × Bool × Bool × Bool × Bool × String × Bool × String) : Bool :=
  x.1 && !x.2.2.1 && x.2.2.2.1 && !x.2.2.2.2.1 && x.2.2.2.2.2.1

/-- A: at the candidate's premises: (class, kind, run crossed, arm behind, finished behind, why) -/
def histA (rs : List String) :=
  rs.foldl (fun a r => let k := P869.cls r
    (rows r).foldl (fun a x => if prem x then
      bump a (k, x.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2) r else a) a)
    ([] : List ((Nat × String × Bool × String × Bool × String) × Nat × String))

/-- B: what the candidate leaves at or left: no real predecessor and no property above (class, kind, dirs, level) -/
def histB (rs : List String) :=
  rs.foldl (fun a r => let k := P869.cls r
    (rows r).foldl (fun a x => if x.1 && !x.2.2.2.2.1 && !x.2.2.2.2.2.1 then
      bump a (k, x.2.1, x.2.2.1, x.2.2.2.1) r else a) a)
    ([] : List ((Nat × String × Bool × Bool) × Nat × String))

/-- C: the right-of-level stops: (class, kind, why, arm behind, finished behind, run crossed) -/
def histC (rs : List String) :=
  rs.foldl (fun a r => let k := P869.cls r
    (rows r).foldl (fun a x => if !x.1 && x.2.2.2.2.2.2.2.2.2 != "clear" then
      bump a (k, x.2.1, x.2.2.2.2.2.2.2.2.2, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.1) r else a) a)
    ([] : List ((Nat × String × String × String × Bool × Bool) × Nat × String))

/-- Key and non-key landings: plain, alias, quoted, anchor, tag, both, flow. -/
def landings : List String :=
  ["b: c", "*x : c", "\"b\": c", "'b': c", "&y b: c", "!u b: c", "&y !u b: c", "b", "*x", "&y", "!u b", "[b]: c"]

/-- Each landing at each open level's column and right of them, behind each gap (a break, a blank line, a
comment), each run (one to three properties, no to two crossings) and each opener (depth 0–3 behind `:`, `-`, `?`). -/
def pop : List String :=
  P922.openers.flatMap fun (o, i, ds) => (P918.runs i).flatMap fun r =>
    (ds ++ [i]).flatMap fun d => landings.flatMap fun l => P922.gaps.map fun g => o ++ r ++ g ++ P918.sp d ++ l

#guard pop.length == 39480
#guard (pop.filter (P869.cls · == 0)).length == 13760
-- The mirror (a search, not a proof) agrees with the scanner and parser on every input.
#guard P922.tally pop == [13760, 0, 0, 25720]

-- A, the candidate's premises: (class, landing, the run crossed a line, the arm behind, `FinishedLast` behind, the stop).
-- Behind a run that crossed, the side stops today (accepted 2450, refused 2800) and the scanner's state behind
-- the step has the dangling node and `FinishedLast` at every one: what `contentPark_of_dangling` asks.
#guard (histA pop).map (fun e => (e.1, e.2.1)) ==
  [((0, "body", true, "cross", true, "left: no-real-prev"), 1050), ((0, "*", true, "cross", true, "left: no-real-prev"), 350),
   ((0, "&", true, "excess", true, "left: no-real-prev"), 700), ((0, "!", true, "excess", true, "left: no-real-prev"), 350),
   ((2, "body", true, "cross", true, "left: no-real-prev"), 1050), ((2, "&", true, "excess", true, "left: no-real-prev"), 875),
   ((2, "!", true, "excess", true, "left: no-real-prev"), 700), ((0, "body", false, "cross", true, "clear"), 300),
   ((0, "*", false, "cross", true, "clear"), 100), ((0, "&", false, "excess", true, "clear"), 200),
   ((0, "!", false, "cross", true, "clear"), 50), ((2, "body", false, "cross", true, "clear"), 300),
   ((2, "&", false, "excess", true, "clear"), 250), ((2, "!", false, "cross", true, "clear"), 100),
   ((0, "!", false, "excess", true, "clear"), 50), ((2, "!", false, "excess", true, "clear"), 100),
   ((2, "*", true, "cross", true, "left: no-real-prev"), 175), ((2, "*", false, "cross", true, "clear"), 50)]
-- B: at or left of the level, no real predecessor and no property above: no step, either side.
#guard (histB pop).isEmpty
#guard (histB P918.pop2).isEmpty
-- C, right of the level (item 927): the alias has NO dangling node behind it; neither class needs a crossing.
#guard (histC pop).map (fun e => (e.1, e.2.1)) ==
  [((0, "*", "right: alias-behind-run", "none", true, true), 560), ((0, "&", "right: run-full", "excess", true, true), 960),
   ((2, "&", "right: run-full", "excess", true, true), 6120), ((0, "!", "right: run-full", "excess", true, true), 80),
   ((2, "!", "right: run-full", "excess", true, true), 80), ((2, "&", "right: run-full", "excess", true, false), 2900),
   ((0, "*", "right: alias-behind-run", "none", true, false), 160), ((0, "&", "right: run-full", "excess", true, false), 160)]
-- Item 918's population: the 315 accepted and 882 refused, all behind a run that crossed.
#guard (histA P918.pop2).foldl (fun a e => if e.1.2.2.2.2.2 == "clear" then a else
    if e.1.1 == 0 then (a.1 + e.2.1, a.2) else (a.1, a.2 + e.2.1)) (0, 0) == (315, 882)
#guard (histA P918.pop2).all fun e => e.1.2.2.2.1 != "none" && e.1.2.2.2.2.1
#guard (histC P918.pop2).foldl (fun a e => if e.1.1 != 0 then a else
    if e.1.2.1 == "*" then (a.1 + e.2.1, a.2) else (a.1, a.2 + e.2.1)) (0, 0) == (99, 77)

end Tests.AdversarialInstantiation.P926
