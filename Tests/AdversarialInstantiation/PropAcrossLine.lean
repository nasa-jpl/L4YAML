module

public import Tests.AdversarialInstantiation.FoldStep
public meta import Tests.AdversarialInstantiation.FoldStep

/-!
# Item 911: a property behind a property across a line, read

The step is a `&` / `!` / `*` content step at depth 0 whose last token is a property of an earlier
line.  Each is classed by its landing against the top level, by the token the run stands behind, and
by which open side still stops there (`key`: `P903.rowsN`'s row; `contentRest`: `P874.owed`'s).  A
search over populations, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P911
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- the token the property run stands behind -/
def park (s : ScannerState) : String :=
  match (s.tokens.toList.reverse.filter fun t => !t.val.isNodeProperty && t.val != .placeholder).head? with
  | some t => if t.val == .key then "?" else if t.val == .value then ":" else if t.val == .blockEntry then "-"
      else "other"
  | none => "start"

/-- the landing against the top level -/
def pos (p : ScannerState) : String :=
  if P278.topB p then "map column" else if P278.seqTopB p then "seq column"
  else if decide ((p.col : Int) ≤ p.currentIndent) then "left" else "right"

/-- `CrossedProp`, decided -/
def crossed (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some i => p.tokens[i]!.val.isNodeProperty && decide (p.tokens[i]!.pos.line < p.line)
    | none => false) && (runLineCrossPos? p.tokens).isNone

/-- (content, landing, park, `key` stops, `contentRest` stops, a key `:` next, `CrossedProp` before,
`StayProp` behind) per such step -/
def rows (r : String) : List (Char × String × String × Bool × Bool × Bool × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (Char × String × String × Bool × Bool × Bool × Bool × Bool) := []
  let mut clear := false
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && (c == '&' || c == '!' || c == '*') &&
            P278.propB s && decide (s.line < p.line) then
          let unowed := P278.clearB s p t c || P285.compactClearB s p t c || P281.propClearB s p t c
          let keyStop := !t.simpleKeyAllowed && !unowed && !P903.savedB p t c && !(clear && P287.propRunClearB s)
          let contentStop := !P287.contentClearB s p c && !P269.nodeLastB s
          out := out ++ [(c, pos p, park s, keyStop, contentStop, P287.keyColonB t, crossed p,
            (danglingNodePos? t).isSome && !t.needIndentCheck && !t.simpleKeyAllowed)]
      | _ => pure ()
      clear := P287.propStepClearB s || (clear && P287.propRunClearB s)
      s := t
    | _ => fuel := 0
  return out

/-- parks ending in a property, and anchored ones for `*` -/
def prefixes : List String :=
  ["! ", "&x ", "a: ! ", "a: &x ", "? ! ", "? &x ", "- ! ", "- &x ", "a:\n  b: ! ", "a:\n- ! ",
   "&a a: b\nc: ! ", "&a a: b\n- ! ", "&a a: b\n? ! "]

def pop (n : Nat) : List String :=
  (P893.upTo ['a', ':', '&', '!', '*', ' ', '\n'] n).flatMap fun r => prefixes.map (· ++ r)

/-- ((accepted, the row), steps) -/
def hist (rs : List String) : List ((Bool × Char × String × String × Bool × Bool × Bool × Bool × Bool) × Nat) :=
  rs.foldl (fun a r =>
    let ok := P737.parses r
    (rows r).foldl (fun a x =>
      let k := (ok, x)
      match a.find? (·.1 == k) with
      | some _ => a.map fun e => if e.1 == k then (e.1, e.2 + 1) else e
      | none => a ++ [(k, 1)]) a) []

/-- accepted and refused inputs with such a step -/
def ins : List String :=
  ["a: !\n! :", "? ! \n! :", "a: &x \n! :", "? &x \n! :", "a:\n- ! \n! :", "&a a: b\nc: ! \n! :",
   "&a a: b\n? ! \n! :", "a: !\n&x b: c", "a: !\n\n&x b: c", "a:\n- !\n&x b: c", "a: &x !\n&y b: c",
   "a:\n  b: !\n! :", "&a a: b\nc: !\n*a : d", "a: &x\n  !t b: c", "- !\n- &x",
   "a: !\n&x\n  b: c", "- !\n! a", "- !\n  ! a", "- - !\n  &x b", "a: !\n  ! b"]

-- Item 911: neither side stops at the level's column in any park (both stopped there before the
-- item), the alias and the landing right of the level are clear; behind a dedent (`a:⏎  b: !⏎! :`)
-- the property is not `CrossedProp`'s and `contentRest` stops still (item 912), `key` does not
#guard ins.map (fun r => (P737.parses r, rows r)) ==
  [(true, [('!', "map column", ":", false, false, true, true, true)]),
   (true, [('!', "map column", "?", false, false, true, true, true)]),
   (true, [('!', "map column", ":", false, false, true, true, true)]),
   (true, [('!', "map column", "?", false, false, true, true, true)]),
   (true, [('!', "seq column", "-", false, false, true, true, true)]),
   (true, [('!', "map column", ":", false, false, true, true, true)]),
   (true, [('!', "map column", "?", false, false, true, true, true)]),
   (true, [('&', "map column", ":", false, false, false, true, true)]),
   (true, [('&', "map column", ":", false, false, false, true, true)]),
   (true, [('&', "seq column", "-", false, false, false, true, true)]),
   (true, [('&', "map column", ":", false, false, false, true, true)]),
   (true, [('!', "map column", ":", false, true, true, false, true)]),
   (true, [('*', "map column", ":", false, false, true, true, true)]),
   (true, [('!', "right", ":", false, false, false, true, false)]), (true, []),
   (false, [('&', "map column", ":", false, false, false, true, true)]),
   (false, [('!', "left", "-", true, false, false, true, true)]),
   (false, [('!', "right", "-", false, false, false, true, true)]),
   (false, [('&', "left", "-", true, false, false, true, true)]),
   (false, [('!', "right", ":", false, false, false, true, true)])]

/-- ((accepted, a side stops, `CrossedProp` before, `StayProp` behind), steps) -/
def tally (rs : List String) : List ((Bool × Bool × Bool × Bool) × Nat) :=
  (hist rs).foldl (fun a e =>
    let k := (e.1.1, e.1.2.2.2.2.1 || e.1.2.2.2.2.2.1, e.1.2.2.2.2.2.2.2.1, e.1.2.2.2.2.2.2.2.2)
    match a.find? (·.1 == k) with
    | some _ => a.map fun x => if x.1 == k then (x.1, x.2 + e.2) else x
    | none => a ++ [(k, e.2)]) []

-- every step a side stops at leaves `StayProp` behind it; 15 of 46 are behind a dedent (item 911:
-- 107 of the 138 crossed stops left; the 31 are `key`'s left of the level)
#guard tally (pop 3) == [((false, false, true, true), 130), ((true, false, true, false), 19),
  ((false, true, true, true), 31), ((false, true, false, true), 15)]

/-- `stayProp_of_crossed` by its text, at every `&` / `!` content step at depth 0: (its premises
(`CrossedProp`, an open level at the column), its conclusion (`danglingNodePos?` some)). -/
def facts (r : String) : List (Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List (Bool × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && (c == '&' || c == '!') then
          out := out ++ [(crossed p && p.indents.any (fun e => e.column == (p.col : Int)),
            (danglingNodePos? t).isSome)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

/-- ((accepted, premises, conclusion), steps) -/
def factTally (rs : List String) : List ((Bool × Bool × Bool) × Nat) :=
  rs.foldl (fun a r =>
    let ok := P737.parses r
    (facts r).foldl (fun a x =>
      let k := (ok, x)
      match a.find? (·.1 == k) with
      | some _ => a.map fun e => if e.1 == k then (e.1, e.2 + 1) else e
      | none => a ++ [(k, 1)]) a) []

-- no step has the premises without the conclusion; the conclusion fails where they do
#guard factTally (pop 3) == [((true, false, false), 3163), ((false, false, false), 3472),
  ((false, false, true), 56), ((false, true, true), 138)]
#guard (factTally ins).filter (fun e => e.1.2.1) == [((true, true, true), 11), ((false, true, true), 3)]
#guard (factTally (pop 3 ++ ins)).all fun e => !(e.1.2.1 && !e.1.2.2)

-- the dedent class (item 912): accepted, and `contentRest` stops still, at a property and at plain content
#guard ["a:\n  b: !\n! :", "a:\n  b: !\nc: d"].map (fun r => (P737.parses r, P287.stop r)) ==
  [(true, "content: property or alias"), (true, "content: at or left of the top level")]

end Tests.AdversarialInstantiation.P911
