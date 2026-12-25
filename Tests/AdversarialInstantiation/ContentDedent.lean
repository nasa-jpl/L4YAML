module

public import Tests.AdversarialInstantiation.PropAcrossLine
public meta import Tests.AdversarialInstantiation.PropAcrossLine

/-!
# Item 912: a content step at or left of the level behind a dedent, read

The step is a content step at depth 0 at or left of the preprocessed top level, behind a token that
finishes no node.  Each is classed by its content, by the token the run stands behind, and by what
the token array says before and after the preprocess.  A search over populations, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P912
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- (content kind, park, `contentRest` stops, `RealLast` before, real predecessor after the
preprocess, `PropAbove`, an open level at the column, levels popped, dangling behind) -/
def rows (r : String) : List (String × String × Bool × Bool × Bool × Bool × Bool × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (String × String × Bool × Bool × Bool × Bool × Bool × Bool × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
            decide ((p.col : Int) ≤ p.currentIndent) && !s.allowDirectives then
          out := out ++ [(if c == '&' || c == '!' then "property" else if c == '*' then "alias" else "body",
            P911.park s, !P287.contentClearB s p c, P287.realLastB s, P287.realPrevB p, P287.propAboveB p,
            p.indents.any (fun e => e.column == (p.col : Int)), decide (p.indents.size < s.indents.size),
            (danglingNodePos? t).isSome)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

/-- parks behind which the next line dedents -/
def prefixes : List String :=
  ["a:\n  b: !", "a:\n  b: &x", "a:\n  b: ! ", "a:\n  - !", "a:\n  ? !", "- a:\n    b: !", "? a:\n    b: !",
   "a:\n  b:\n    c: !", "a:\n  b:", "a:\n  b: c", "a:\n  !", "a: !", "- - !", "- ? !", "&a a:\n  b: !"]

def pop (n : Nat) : List String :=
  (P893.upTo ['a', ':', '&', '!', '*', ' ', '\n', '-', '?'] n).flatMap fun r => prefixes.map (· ++ "\n" ++ r)

/-- ((accepted, the row), steps) -/
def hist (rs : List String) :
    List ((Bool × String × String × Bool × Bool × Bool × Bool × Bool × Bool × Bool) × Nat) :=
  rs.foldl (fun a r =>
    let ok := P737.parses r
    (rows r).foldl (fun a x =>
      let k := (ok, x)
      match a.find? (·.1 == k) with
      | some _ => a.map fun e => if e.1 == k then (e.1, e.2 + 1) else e
      | none => a ++ [(k, 1)]) a) []

-- 12,300 strings.  Before item 912 `contentRest` stopped at every step of one shape: the last token
-- no real token's (`RealLast` fails), a level popped, the preprocessed array's last real token no
-- property, the column an open level's, a dangling node behind the step.  Since it, at none
#guard (pop 3).length == 12300
#guard (hist (pop 3)).all fun e => !e.1.2.2.2.1
-- (accepted, refused) steps of that shape: the stops of the item's price, now clear
#guard ((hist (pop 3)).foldl (fun a e => if e.1.2.2.2.2 == (false, true, false, true, true, true) then
  (if e.1.1 then (a.1 + e.2, a.2) else (a.1, a.2 + e.2)) else a) (0, 0)) == (368, 5230)
-- the two accepted stops of item 911 clear, and a refused twin
#guard ["a:\n  b: !\n! :", "a:\n  b: !\nc: d", "a:\n  b: !\n- c"].map (fun r => (P737.parses r, rows r)) ==
  [(true, [("property", ":", false, false, true, false, true, true, true)]),
   (true, [("body", ":", false, false, true, false, true, true, true)]), (false, [])]

end Tests.AdversarialInstantiation.P912
