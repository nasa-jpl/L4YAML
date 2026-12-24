module

public import Tests.AdversarialInstantiation.ContentRestPrice
public meta import Tests.AdversarialInstantiation.ContentRestPrice

/-!
# Item 917: the content step behind a dangling property, by the lemma's own text

At a content step right of the level whose landing stands behind a property the scanner reads as
dangling (`PropOpen`), the state behind the step has a dangling node.  A search, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P917
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

def kind (c : Char) : String :=
  if c == '&' || c == '!' || c == '*' || c == '"' || c == '\'' || c == '|' || c == '>' then c.toString
  else "plain"

/-- (content, arm of the landing, arm behind the step, flag down) at each such step. -/
def rows (r : String) : List (String × String × String × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (String × String × String × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && P287.propOpenB p &&
            decide (p.currentIndent < (p.col : Int)) then
          out := out ++ [(kind c, P914.arm p, P914.arm t, !s.allowDirectives)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

def al : List Char := ['a', ':', '&', '!', '*', ' ', '\n', '"', '\'', '|', '>', '[', ']', '{', ',']
def prefixes : List String :=
  ["a: b\n&x ", "a: b\n!t ", "a: b\n&x !t ", "a: !\n&x ", "a: &y\n&x ", "a: &y\n!t ", "a: !\n&x !t ",
   "a:\n  b: c\n  &x ", "- a: b\n  &x ", "a: [b]\n&x ", "a: \"b\"\n&x ", "a: |\n  b\n&x ", "[a]: b\n&x ",
   "- a\n- &x\n  !t ", "a: &y\n  &x ", "? a\n&x "]
def pop (n : Nat) : List String := (P893.upTo al n).flatMap fun r => prefixes.map (· ++ r)

def hist (rs : List String) : List ((Nat × String × String × String × Bool) × Nat × String) :=
  rs.foldl (fun a r =>
    let rw := rows r
    if rw.isEmpty then a else
    let k := P869.cls r
    rw.foldl (fun a x =>
      let key := (k, x)
      match a.find? (·.1 == key) with
      | some _ => a.map fun e => if e.1 == key then (e.1, e.2.1 + 1, e.2.2) else e
      | none => a ++ [(key, 1, r)]) a) []

-- 57,856 strings with quoted, `|`, `>` and flow-adjacent bodies behind the run, and item 914's 43,329:
-- behind every such step a dangling node, the directive flag down
#guard (pop 3).length == 57856
#guard (hist (pop 3 ++ P914.pop2 3 ++ P914.pop 3)).all fun e => e.1.2.2.2.1 != "none" && e.1.2.2.2.2
-- (steps at parsed strings, at refused ones); none at an alias
#guard (hist (pop 3)).foldl (fun a e => if e.1.1 == 0 then (a.1 + e.2.1, a.2) else (a.1, a.2 + e.2.1)) (0, 0) ==
  (674, 16824)
#guard (hist (pop 3)).all fun e => e.1.2.1 != "*"
-- the run restarts at a pushed property: the landing's node off the crossing or the excess, the
-- step's off its start column
#guard ["a: !\n&x !t :", "a: &y\n&x ! :", "a: &y\n  &x ! :", "a: !\n&x \"\":", "a: &y\n&x |"].map rows ==
  [[("!", "cross", "start", true)], [("!", "excess", "start", true)], [("!", "excess", "excess", true)],
   [("\"", "cross", "cross", true)], [("|", "excess", "excess", true)]]

/-- `StayProp`, decided on the state before the preprocess. -/
def stayPropB (s : ScannerState) : Bool :=
  P281.propLastB s && (danglingNodePos? s).isSome && !s.needIndentCheck && !s.simpleKeyAllowed

/-- The steps of `rows` where `PropOpen` holds of the landing and item 914's flip text
(`StayProp sc ∧ c ≠ '*'`) does not. -/
def wider (r : String) : Nat := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := 0
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && P287.propOpenB p &&
            decide (p.currentIndent < (p.col : Int)) && !s.allowDirectives && !(stayPropB s && c != '*') then
          out := out + 1
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

-- over the 101,185 strings no such step: on a scan's path the two forms were not told apart (behind a
-- break the landing's `simpleKeyAllowed` is up, and an alias behind the run is refused before its step)
#guard (pop 3 ++ P914.pop2 3 ++ P914.pop 3).all fun r => wider r == 0
#guard ["a: b\n&x\n  c", "a: b\n&x *y", "a: b\n&x\n  *y", "a: !\n&x\n  !t c", "- a: b\n  &x\n   c: d"].all
  fun r => wider r == 0

end Tests.AdversarialInstantiation.P917
