module

public import Tests.AdversarialInstantiation.ContentLeftPrice
public meta import Tests.AdversarialInstantiation.ContentLeftPrice

@[expose] public section

/-!
# Item 927 — the right-of-level `alias` / `full` classes of `SideContentRest`, PRICED

Rows only: no library line, no producer.  Two candidates, each a negated conjunct of the
right-of-level arm of `ContentOwed`, stated on the preprocessed state's real tokens as `PropDup` and
`PropOpen` are (preprocess pushes a key reservation, so `PropLast` / `PropFull` hold at `sc` only):

* `aliasB` — the directives flag down, an alias, the last real token a property;
* `fullB` — the directives flag down, an anchor or tag, the last two real tokens properties.
-/

namespace Tests.AdversarialInstantiation.P927
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A `:` stands behind the cursor's trailing spaces (what `aliasBehindPropertyPos?` reads). -/
def colonAhead (t : ScannerState) : Bool :=
  (skipTrailingSpaces t (t.inputEnd - t.offset + 1)).peek? == some ':'

/-- The last real token of the preprocessed state, when it is a property. -/
def prev1 (q : ScannerState) : Option Nat :=
  (prevRealIdx? q.tokens q.tokens.size).bind fun k => if q.tokens[k]!.val.isNodeProperty then some k else none

/-- The `alias` candidate. -/
def aliasB (sc q : ScannerState) (c : Char) : Bool := !sc.allowDirectives && c == '*' && (prev1 q).isSome

/-- The `full` candidate. -/
def fullB (sc q : ScannerState) (c : Char) : Bool :=
  !sc.allowDirectives && (c == '&' || c == '!') &&
    match prev1 q with
    | some k => (match prevRealIdx? q.tokens k with | some j => q.tokens[j]!.val.isNodeProperty | none => false)
    | none => false

/-- (item 914's class when a stop, candidate, stop today, dangling node behind the step, `:` ahead,
`FinishedLast` behind, `ParkClear` behind, the directives flag before) of every content step at depth 0
right of the level, behind no node, that is a stop of `contentRest` today or at a candidate. -/
def rows (r : String) : List (String × String × Bool × Bool × Bool × Bool × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (q, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
            decide (p.currentIndent < (p.col : Int)) then
          let stop := !P287.contentClearB s p c
          let cand := if aliasB s q c then "alias" else if fullB s q c then "full" else "-"
          if stop || cand != "-" then
            out := out ++ [(if stop then P914.why s p c else "", cand, stop, (danglingNodePos? t).isSome,
              colonAhead t, P926.finB t, decide (ParkClear t), s.allowDirectives)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

def hist (rs : List String) :=
  rs.foldl (fun a r => let k := P869.cls r
    (rows r).foldl (fun a x => P926.bump a (k, x) r) a)
    ([] : List ((Nat × String × String × Bool × Bool × Bool × Bool × Bool × Bool) × Nat × String))

/-- Flow context. -/
def flowRows : List String :=
  ["[&x\n  *x : c]", "{a: &x\n  *x : c}", "[&x !t\n  &y b]", "- [a, &x !t\n   &y b: c]"]

/-- A document's start, `---`, depth 3, behind `?` and `-`, a blank line and a comment, a tab before
the `:`, no space before it, a second alias key, a fourth property, behind a flow node. -/
def extra : List String :=
  flowRows ++
  ["--- &x\n*x : c", "--- &x !t\n&y b: c",
   "&x\n*x : c", "&x !t\n&y b: c", "&x\n  *x : c", "--- &x\n  !t\n  *x : c", "a: &x\n  *x: c", "a: &x\n  *x :\n", "a: &x\n  *x\t: c",
   "? &x\n  *x : c\n: d", "a: &x\n  *x : c\n  *x : d", "a: &x !t\n  &y !u b: c", "a: &x\n\n  # c\n  *x : c", "- - &x\n    *x : c",
   "- - - &x\n      *x : c", "- - - &x !t\n      &y b: c", "? &x !t\n  &y b: c", "- &x !t\n  &y b: c", "a: &x !t\n\n  # c\n  &y b: c",
   "- [a]\n- &x\n  *x : c", "- {a: b}\n- &x !t\n  &y b: c"]

/-- An alias behind a property with no `:` behind it: `validateAliasClose` refuses. -/
def noColon : List String :=
  ["a: &x\n  *x", "a: &x\n  *x\n", "a: &x\n  *x\nb: c", "a: &x\n  *x # c\n", "a: &x\n  !t\n  *x", "- &x\n  *x\n- b",
   "a: &x\n  *x\n  b: c", "a: &x\n  *x\n  : c"]

/-- The four examples of the mandate. -/
def named : List String :=
  ["a: &x\n  !t\n  *x : c", "a: &x\n  *x : c", "a: &x !t\n  &y b: c", "a: &x\n  !t\n  &y b: c"]

/-- A row is one of the two classes and at its candidate, or no stop and at a candidate (item 931: no
`alias` step is a stop). -/
def covered (x : String × String × Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  if x.2.2.1 then (x.1 == "right: alias-behind-run" && x.2.1 == "alias") || (x.1 == "right: run-full" && x.2.1 == "full")
  else x.2.1 == "full" || x.2.1 == "alias"

/-- What is behind the step: `alias` — no dangling node, a `:` ahead, `FinishedLast`, `ParkClear`;
`full` — a dangling node, `FinishedLast`, no `ParkClear`.  The directives flag down at both. -/
def behind (x : String × String × Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  !x.2.2.2.2.2.2.2 && x.2.2.2.2.2.1 &&
    (if x.2.1 == "alias" then !x.2.2.2.1 && x.2.2.2.2.1 && x.2.2.2.2.2.2.1
     else x.2.2.2.1 && !x.2.2.2.2.2.2.1)

-- `P926.pop`: 720 accepted `alias` steps, none refused, no stop since item 931
-- (`contentPark_of_unclosable`); 1200 accepted and 9100 refused `full` stops.
#guard (hist P926.pop).map (fun e => (e.1, e.2.1)) ==
  [((0, "", "full", false, true, false, true, false, false), 1890),
   ((0, "", "alias", false, false, true, true, true, false), 720),
   ((0, "right: run-full", "full", true, true, false, true, false, false), 1200),
   ((2, "right: run-full", "full", true, true, false, true, false, false), 9100),
   ((2, "", "full", false, true, false, true, false, false), 865)]

-- `P918.pop2`: the 99 and 77 of item 924.
#guard (hist P918.pop2).map (fun e => (e.1, e.2.1)) ==
  [((0, "", "alias", false, false, true, true, true, false), 99),
   ((0, "right: run-full", "full", true, true, false, true, false, false), 77),
   ((2, "", "full", false, true, false, true, false, false), 176),
   ((2, "right: run-full", "full", true, true, false, true, false, false), 2480),
   ((0, "", "full", false, true, false, true, false, false), 11)]

-- The 25 extra rows: 12 `alias` accepted steps (no stop since item 931) and 8 `full` accepted stops.
#guard extra.length == 25
#guard (hist extra).map (fun e => (e.1, e.2.1)) ==
  [((0, "", "alias", false, false, true, true, true, false), 12),
   ((0, "right: run-full", "full", true, true, false, true, false, false), 8),
   ((0, "", "full", false, true, false, true, false, false), 1)]

-- No other right-of-level stop class, and the same state behind every step, in all three.
#guard (P926.pop ++ P918.pop2 ++ extra).all fun r => (rows r).all fun x => covered x && behind x

-- The directives flag is up at no row.
#guard (P926.pop ++ P918.pop2 ++ extra).all fun r => (rows r).all fun x => !x.2.2.2.2.2.2.2

-- Flow context is not reachable: refused, no row.
#guard flowRows.map (fun r => (P869.cls r, (rows r).length)) == [(2, 0), (2, 0), (2, 0), (2, 0)]

-- The extra rows, each: (class, well-formed traces the mirror finds, (candidate, stop) of its rows).
#guard (extra.drop 4).map (fun r => (P869.cls r, P922.held r, (rows r).map fun x => (x.2.1, x.2.2.1))) ==
  [(0, 1, [("alias", false)]), (0, 1, [("full", true)]), (0, 1, [("alias", false)]), (0, 1, [("full", true)]),
   (0, 1, [("alias", false)]), (0, 1, [("alias", false)]), (2, 0, []), (0, 1, [("alias", false)]),
   (0, 1, [("alias", false)]), (0, 1, [("alias", false)]), (0, 1, [("alias", false)]),
   (0, 1, [("full", true), ("full", false)]), (0, 1, [("alias", false)]), (0, 1, [("alias", false)]),
   (0, 1, [("alias", false)]), (0, 1, [("full", true)]), (0, 1, [("full", true)]), (0, 1, [("full", true)]),
   (0, 1, [("full", true)]), (0, 1, [("alias", false)]), (0, 1, [("full", true)])]

-- No `:` behind the alias: refused by the scanner, and the mirror (a search, not a proof) finds no trace.
#guard noColon.map (fun r => (P869.cls r, P922.held r)) ==
  [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0)]

-- The mandate's four examples: accepted, one well-formed trace each.  Item 931: the two alias keys walk
-- clear to the end; the two third properties keep their stop.
#guard named.map (fun r => (P869.cls r, P922.held r, (P757.stopsAll r).eraseDups)) ==
  [(0, 1, []), (0, 1, []),
   (0, 1, ["content: property or alias"]), (0, 1, ["content: property or alias"])]

#guard named.map P287.stop == ["clear", "clear", "content: property or alias", "content: property or alias"]

end Tests.AdversarialInstantiation.P927
