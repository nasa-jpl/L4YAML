module

public import Tests.AdversarialInstantiation.ContentDedent
public meta import Tests.AdversarialInstantiation.ContentDedent

/-!
# Item 914: what is left of `SideContentRest`, priced

Every content step at depth 0 behind no node that the walk's decider does not clear
(`P287.contentClearB`), classed by the conjunct of the decider that fails.  A search over
populations, not a proof; the decider is sound for "clear" only.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P914
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The conjuncts of `P287.contentClearB` that fail at a step. -/
def why (sc p : ScannerState) (c : Char) : String :=
  if decide (p.currentIndent < (p.col : Int)) then
    let prop := c == '&' || c == '!' || c == '*'
    "right:" ++
    (if p.col == 0 && atDocumentBoundary p then " boundary" else "") ++
    (if !(sc.offset == 0 || !P269.finLastB sc) then " finished" else "") ++
    (if prop && P281.propLastB sc && !P287.propMoreB sc c then
      (if c == '*' then " alias-behind-run" else if P287.fullB sc then " run-full" else " same-kind") else "") ++
    (if !(((sc.col != 0 || decide (sc.currentIndent < 0)) && p.peek? != some '#') || P278.noTabB p) then " tab" else "")
  else
    "left:" ++ (if sc.allowDirectives then " directives" else "") ++
    (if !(P287.realPrevB p || P287.crossedPropB p) then " no-real-prev" else "") ++
    (if !(p.indents.any fun e => e.column == (p.col : Int)) then " no-level" else "")

def kind (c : Char) : String :=
  if c == '&' then "&" else if c == '!' then "!" else if c == '*' then "*" else "body"

/-- (content, park, why) of each stop of `contentRest`. -/
def rows (r : String) : List (String × String × String) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (String × String × String) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
            !P287.contentClearB s p c then
          out := out ++ [(kind c, P911.park s, why s p c)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

def prefixes : List String :=
  ["", "a: ", "- ", "? ", "a: b\n", "a:\n  b: !", "a: &x", "a: !t", "a: &x !t", "- &x", "? !t",
   "a:\n  - !", "&a a: b\nc: ", "a: b\n&x ", "a: b\n&x !t ", "a:\n\t", "- \t", "a:\n  b: c\n", "- a: !"]

def al : List Char := ['a', ':', '&', '!', '*', ' ', '\n', '\t', '-', '?']

def pop (n : Nat) : List String := (P893.upTo al n).flatMap fun r => prefixes.map (· ++ r)

/-- ((why, class of the input: 0 parsed, 1 scanned unparsed, 2 scan refused), (steps, first input)) -/
def hist (rs : List String) : List ((String × Nat) × Nat × String) :=
  rs.foldl (fun a r =>
    let rw := rows r
    if rw.isEmpty then a else
    let k := P869.cls r
    rw.foldl (fun a x =>
      let key := (x.2.2, k)
      match a.find? (·.1 == key) with
      | some _ => a.map fun e => if e.1 == key then (e.1, e.2.1 + 1, e.2.2) else e
      | none => a ++ [(key, 1, r)]) a) []

/-- (content, park, `StayRun`, run full, dangling before, dangling behind, same line as the run's last) -/
def rows2 (r : String) : List (String × String × Bool × Bool × Bool × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (String × String × Bool × Bool × Bool × Bool × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
            !P287.contentClearB s p c then
          out := out ++ [(kind c, P911.park s, P287.stayRunB p, P287.fullB s, (danglingNodePos? s).isSome,
            (danglingNodePos? t).isSome,
            match prevRealIdx? p.tokens p.tokens.size with
            | some i => p.tokens[i]!.pos.line == p.line
            | none => false)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

def prefixes2 : List String :=
  ["a: b\n&x ", "a: b\n!t ", "a: b\n&x\n", "a: b\n&x !t ", "- a\n&x ", "- a\n- b\n!t ", "? a\n&x ", "? a\n: b\n&x ",
   "a:\n  b: c\n  &x ", "a:\n  b: c\n&x ", "- a: b\n  &x ", "a: !\n&x ", "a: &y\n&x ", "&a a: b\n!t ", "a: b\n&x\t",
   "a:\n- b\n&x ", "- - a\n  &x ", "a: b\n\n&x ", "a: b\n&x  ", "--- a: b\n&x "]
def pop2 (n : Nat) : List String := (P893.upTo al n).flatMap fun r => prefixes2.map (· ++ r)
def hist2 (rs : List String) :=
  rs.foldl (fun (a : List ((Nat × String × String × Bool × Bool × Bool × Bool × Bool) × Nat × String)) r =>
    let rw := rows2 r
    if rw.isEmpty then a else
    let k := P869.cls r
    rw.foldl (fun a x =>
      let key := (k, x)
      match a.find? (·.1 == key) with
      | some _ => a.map fun e => if e.1 == key then (e.1, e.2.1 + 1, e.2.2) else e
      | none => a ++ [(key, 1, r)]) a) []

-- 21,109 and 22,220 strings.  Every stop is right of the level and fails `finished` (`OpenFinished`
-- by `StayProp`); by (why, class): steps
#guard (pop 3).length == 21109 && (pop2 3).length == 22220
#guard (hist (pop 3)).map (fun e => (e.1, e.2.1)) ==
  [(("right: finished", 2), 1155), (("right: finished", 0), 88)]
#guard (hist (pop2 3)).map (fun e => (e.1, e.2.1)) ==
  [(("right: finished", 2), 3574), (("right: finished", 0), 214),
   (("right: finished run-full", 2), 260), (("right: finished run-full", 0), 4)]
-- by content: `!` or `&` behind the run, or a body behind a run that dangles off its start column
#guard (hist2 (pop2 3)).map (fun e => (e.1, e.2.1)) ==
  [((2, "!", "other", true, false, true, true, true), 2589), ((2, "body", ":", false, true, true, true, true), 712),
   ((0, "!", "other", true, false, true, true, true), 106), ((2, "!", ":", false, true, true, true, true), 260),
   ((2, "&", "other", true, false, true, true, true), 273), ((0, "body", ":", false, true, true, true, true), 108),
   ((0, "!", ":", false, true, true, true, true), 4)]
#guard ["a: b\n&x !t c: d", "a: !\n&x a: b", "a: &y\n&x a: b", "a: !\n&x ! : b"].map
  (fun r => (P737.parses r, (rows r).map (·.2.2))) ==
  [(true, ["right: finished"]), (true, ["right: finished"]), (true, ["right: finished"]),
   (true, ["right: finished run-full"])]

/-- Which arm of `danglingNodePos?` gives a state its dangling node. -/
def arm (s : ScannerState) : String :=
  match trailingNodeRun? s.tokens with
  | none => "none"
  | some (st, _) =>
    if (danglingNodePos? s).isNone then "none"
    else if s.indents.any (fun e => e.column == (s.tokens[st]!.pos.col : Int)) then "start"
    else if (crossedPropsExcessPos? s.tokens).isSome then "excess" else "cross"

/-- The fact by its text: every content step right of the level behind `StayProp`:
(content, the decider clears it, arm before, arm behind, the input's class). -/
def facts (r : String) : List (String × Bool × String × String) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (String × Bool × String × String) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && P281.propLastB s &&
            (danglingNodePos? s).isSome && decide (p.currentIndent < (p.col : Int)) then
          out := out ++ [(kind c, P287.contentClearB s p c, arm s, arm t)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out
def factHist (rs : List String) :=
  rs.foldl (fun (a : List ((Nat × String × Bool × String × String) × Nat × String)) r =>
    let rw := facts r
    if rw.isEmpty then a else
    let k := P869.cls r
    rw.foldl (fun a x =>
      let key := (k, x)
      match a.find? (·.1 == key) with
      | some _ => a.map fun e => if e.1 == key then (e.1, e.2.1 + 1, e.2.2) else e
      | none => a ++ [(key, 1, r)]) a) []
-- the dangling node stays behind every such step (12,709), whatever arm gave it
#guard (factHist (pop2 3 ++ pop 3)).map (fun e => (e.1, e.2.1)) ==
  [((2, "!", false, "start", "start"), 3744), ((2, "body", true, "start", "start"), 6604),
   ((2, "body", false, "cross", "cross"), 356), ((2, "body", false, "excess", "excess"), 356),
   ((0, "!", false, "start", "start"), 194), ((2, "!", false, "cross", "start"), 130),
   ((2, "!", false, "excess", "start"), 130), ((2, "&", false, "start", "start"), 273),
   ((0, "body", true, "start", "start"), 810), ((0, "body", false, "cross", "cross"), 54),
   ((0, "body", false, "excess", "excess"), 54), ((0, "!", false, "cross", "start"), 2),
   ((0, "!", false, "excess", "start"), 2)]

/-- The stops the flip leaves: a stop not behind `StayProp` with the directive flag down, or an alias. -/
def left (r : String) : List (String × String × Bool × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (String × String × Bool × Bool × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        let sp := P281.propLastB s && (danglingNodePos? s).isSome && !s.needIndentCheck && !s.simpleKeyAllowed
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
            !P287.contentClearB s p c && !(sp && c != '*' && !s.allowDirectives) then
          out := out ++ [(kind c, why s p c, s.needIndentCheck, s.simpleKeyAllowed, s.allowDirectives)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out
-- under the flipped text no stop is left, at a parsed or a refused string
#guard ((pop2 3 ++ pop 3).flatMap left).isEmpty

end Tests.AdversarialInstantiation.P914
