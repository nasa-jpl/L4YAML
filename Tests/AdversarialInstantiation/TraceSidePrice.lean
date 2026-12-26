module

public import Tests.AdversarialInstantiation.AboveLeftRows
public meta import Tests.AdversarialInstantiation.AboveLeftRows
public meta import Tests.AdversarialInstantiation.AboveLeftPrice
public meta import Tests.AdversarialInstantiation.ContentRestClassesRows
public meta import Tests.AdversarialInstantiation.ContentRestClassesPrice

@[expose] public section

/-!
# Item 957 — the five open sides of the `trace` leaf, priced

`indicatorRest`, `colonRest`, `key`, `aheadRest`, `closeKeyRest`: every step a side asks about, by
the walk's decider (`P757.openSideArmsP`; `STOP`: no disjunct clears the step), on the populations of
items 901, 918, 926, 928, 948 and a directed one of multi-line inputs with two properties.  A search
over these populations, not a proof; nothing here is claimed paid.
-/

namespace Tests.AdversarialInstantiation.P957
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

def sides : List String := ["indicatorRest", "colonRest", "key", "aheadRest", "closeKeyRest"]

def sideOf (l : String) : String := ((l.splitOn " | ").head?).getD ""
def isStop (l : String) : Bool := (l.splitOn "STOP").length > 1

/-- Every step one of the five sides asks about, read by the side's text as it stands today: the
walk of `P757.openSideArmsP` with `key`'s third premise (item 903) and each side's premises read
before its conclusion.  `asked`: the side's premises hold; `STOP`: asked and no disjunct of the
conclusion's decider holds. -/
def arms (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut v := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        let right := decide (p.currentIndent < (p.col : Int))
        let prop := c == '&' || c == '!'
        if s.flowLevel == 0 && t.flowLevel == 0 then
          if P287.contentArmB s c then
            if !t.simpleKeyAllowed then
              let owed := !(P278.clearB s p t c || P285.compactClearB s p t c ||
                (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
                  (t.line != p.line || p.implicitValueLine == some p.line ||
                    (match p.indents.back? with
                      | some top => top.isSequence && top.column == (p.col : Int)
                      | none => false))))
              out := out ++ [
                if !owed then "key | not asked: `KeyOwed` refuted"
                else if P278.propB s && P281.propClearB s p t c then "key | not asked: `PropOwed` refuted"
                else if prop && b && P287.propRunClearB s then "key | not asked: `PropRunOwed` refuted behind a clear run"
                else if !P287.keyColonB t then s!"key | asked, no inherited key's `:`: {P757.noColonWhy t}"
                else if prop then "key | STOP at a property"
                else if P278.propB s then "key | STOP behind a property"
                else "key | STOP"]
          else if (c == '-' || c == '?') && P287.indicatorArmB s c && !P269.nodeLastB s then
            out := out ++ [
              if !P287.owedClearB s p c then
                (if P278.propB s then "indicatorRest | STOP behind a property" else "indicatorRest | STOP")
              else if right then "indicatorRest | asked, right of the top level"
              else "indicatorRest | asked, at or left of the top level"]
          else if c == ':' && P287.indicatorArmB s ':' then
            out := out ++ [
              if !P287.colonClearB s p then
                (if P269.nodeLastB s then "colonRest | STOP behind a node"
                 else if P278.propB s then "colonRest | STOP behind a property" else "colonRest | STOP behind no node")
              else if P269.nodeLastB s then "colonRest | asked or `colonNodeBreak`'s, behind a node"
              else if right then "colonRest | asked, behind no node, right of the top level"
              else "colonRest | asked, behind no node, at or left of the top level"]
          let pv := prop && P287.contentArmB s c && p.simpleKeyAllowed &&
            (p.implicitValueLine == some p.line ||
              (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false))
          if !pv && P278.propB t then
            out := out ++ [
              if P287.propStepClearB s then "aheadRest | not asked: the property's `KeyOwed` refuted"
              else if b && P287.propRunClearB s then "aheadRest | not asked: the run's `PropRunOwed` refuted"
              else match scanNextToken_preprocess t, scanNextToken t with
              | .ok (some (q, d)), .ok (some u) =>
                if !P287.contentArmB t d then "aheadRest | asked, the next step is no content's"
                else if u.simpleKeyAllowed then "aheadRest | asked, the next step leaves the key allowed"
                else if !P281.propClearB t q u d then "aheadRest | asked, `PropOwed` at the next step"
                else if !P287.keyColonB u then s!"aheadRest | asked, no inherited key's `:` behind the next step: {P757.noColonWhy u}"
                else "aheadRest | STOP"
              | _, _ => "aheadRest | asked, no next step"]
        if s.flowLevel == 0 && t.flowLevel != 0 then
          v := (p.simpleKeyAllowed && p.implicitValueLine == some p.line) || (p.simpleKeyAllowed &&
            (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false))
        if s.flowLevel != 0 && t.flowLevel == 0 && b && !v then
          out := out ++ [
            if t.simpleKeyAllowed then "closeKeyRest | asked, the key allowed behind the close"
            else if !P287.keyColonB t then s!"closeKeyRest | asked, no inherited key's `:`: {P757.noColonWhy t}"
            else "closeKeyRest | STOP"]
      | _ => pure ()
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

def asked (l : String) : Bool := (l.splitOn "not asked").length == 1

/-- Per side: the steps it asks about (accepted, refused inputs), then those no disjunct clears;
with them, per side that stops, the first two accepted and the first two refused inputs that stop it. -/
def reading (rs : List String) :
    List ((Nat × Nat) × (Nat × Nat)) × List (String × List String × List String) :=
  let (t, st) := rs.foldl (fun (acc : List ((Nat × Nat) × (Nat × Nat)) × List (String × Bool × List String)) r =>
    let ls := arms r
    if ls.isEmpty then acc else
    let ok := P869.cls r == 0
    let ss := (ls.filter isStop).map sideOf
    ((acc.1.zip sides).map fun (a, s) =>
      let n := (ls.filter fun l => sideOf l == s && asked l).length
      let k := (ss.filter (· == s)).length
      if ok then ((a.1.1 + n, a.1.2), (a.2.1 + k, a.2.2)) else ((a.1.1, a.1.2 + n), (a.2.1, a.2.2 + k)),
     if ss.isEmpty then acc.2 else acc.2 ++ [(r, ok, ss)]))
    (sides.map fun _ => ((0, 0), (0, 0)), [])
  (t, sides.filterMap fun s =>
    let a := ((st.filter fun x => x.2.1 && x.2.2.contains s).map (·.1)).take 2
    let b := ((st.filter fun x => !x.2.1 && x.2.2.contains s).map (·.1)).take 2
    if a.isEmpty && b.isEmpty then none else some (s, a, b))

def parkKind (s : ScannerState) : String :=
  match s.tokens.back? with
  | some x =>
    if x.val.isNodeProperty then "a property" else if P269.finLastB s then "a node" else
    match x.val with
    | .blockEntry => "`-`" | .key => "`?`" | .value => "`:`" | .documentStart => "`---`"
    | .documentEnd => "`...`" | .streamStart => "the start" | _ => "another token"
  | none => "no token"

/-- The first side of `KeyResidue` / `KeyStayResidue` the deciders read at a landing, by name. -/
def owedClass (s p : ScannerState) : String :=
  if !P278.noTabB p then "a tab in the landing's run"
  else if s.col != 0 && p.col + s.offset == s.col + p.offset then
    s!"on the park's line behind {parkKind s}" ++ (if P278.topB p || P278.seqTopB p then ", at a level's column" else "")
  else if s.offset != 0 && P269.finLastB s then "across a break behind a finished node"
  else if s.col == 0 && !s.allowDirectives then "the park at a line's start"
  else if decide ((p.col : Int) ≤ p.currentIndent) then "at or left of the level"
  else if p.col == 0 && atDocumentBoundary p then "a document boundary"
  else "none of the named classes"

/-- Why no inherited key's `:` is handed, with the scanner's error where it refuses the `:`. -/
def why (t : ScannerState) : String :=
  let w := P757.noColonWhy t
  if w == "the `:` refused" then
    match scanNextToken t with
    | .error e => s!"the `:` refused ({P260.kind e})"
    | _ => "the `:` refused by the dispatcher, the step passes"
  else w

/-- The asked rows of `key` and `closeKeyRest`, by the class of what is owed and by why no
inherited key's `:` follows. -/
def classes (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut v := false
  let mut oc := ""
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        let prop := c == '&' || c == '!'
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !t.simpleKeyAllowed then
          let owed := !(P278.clearB s p t c || P285.compactClearB s p t c ||
            (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
              (t.line != p.line || p.implicitValueLine == some p.line ||
                (match p.indents.back? with
                  | some top => top.isSequence && top.column == (p.col : Int)
                  | none => false))))
          if owed && !(P278.propB s && P281.propClearB s p t c) && !(prop && b && P287.propRunClearB s) then
            let k := if c == '|' || c == '>' then "a block scalar"
              else if t.line != p.line then
                s!"a node over a break ({if prop then "property" else if c == '*' then "alias" else "body"}, key {if p.simpleKeyAllowed then "saved" else "not saved"} at it)"
              else owedClass s p ++ (if prop then ", a property" else "")
            out := out ++ [s!"key | {k} | {why t}"]
        if s.flowLevel == 0 && t.flowLevel != 0 then
          v := (p.simpleKeyAllowed && p.implicitValueLine == some p.line) || (p.simpleKeyAllowed &&
            (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false))
          oc := owedClass s p ++ (if p.simpleKeyAllowed then ", key saved at the open" else ", key not saved at the open") ++
            (if p.implicitValueLine == some p.line then ", on a value's line" else "")
        if s.flowLevel != 0 && t.flowLevel == 0 && b && !v then
          out := out ++ [s!"closeKeyRest | {oc} | {if t.simpleKeyAllowed then "the key allowed behind the close" else why t}"]
      | _ => pure ()
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

/-- Per class: (accepted, refused) asked rows, sorted by label. -/
def classHist (rs : List String) : List (String × Nat × Nat) :=
  let m := rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ls := classes r
    if ls.isEmpty then m else
    let ok := P869.cls r == 0
    ls.foldl (fun m l =>
      if m.any (·.1 == l) then
        m.map fun e => if e.1 == l then (l, e.2.1 + (if ok then 1 else 0), e.2.2 + (if ok then 0 else 1)) else e
      else m ++ [(l, (if ok then 1 else 0), (if ok then 0 else 1))]) m) []
  m.mergeSort (fun a b => a.1 ≤ b.1)

/-- The first `n` inputs with a row of `classes` whose label contains `pat`. -/
def classExamples (pat : String) (n : Nat) (rs : List String) : List String :=
  (rs.filter fun r => (classes r).any fun l => (l.splitOn pat).length > 1).take n

/-- Two properties across lines at column `i`: a run of two, crossing no line, one, a blank line, a
comment, a tab; indented one more. -/
def runs2 (i : Nat) : List String :=
  let nl := "\n" ++ P918.sp i
  ["&x !t", "&x" ++ nl ++ "!t", "!t" ++ nl ++ "&x", "&x\n" ++ nl ++ "!t", "&x # c" ++ nl ++ "!t",
   "&x\n" ++ P918.sp (i + 1) ++ "!t", "&x\t!t", "!t &x"]

/-- Landings aimed at the five sides: `-` / `?`, a `:`, a key (plain, quoted, alias, behind
properties, over a break), a flow key, and a second node with two properties across a line. -/
def landings (d : Nat) : List String :=
  let nl := "\n" ++ P918.sp (d + 2)
  ["- b", "-", "? b", "?", "- &y b", "?\n" ++ P918.sp d ++ ": b",
   ": c", ":", ":\n" ++ P918.sp d ++ "b",
   "b: c", "b : c", "*x : c", "\"b\": c", "b:" ++ nl ++ "c", "&y b: c", "!u &y b: c", "b c: d", "b",
   "[b]: c", "{b: c}: d", "[b\n" ++ P918.sp (d + 1) ++ "]: c", "[&y b]: c", "[b]", "[]: c", "[b]:" ++ nl ++ "c",
   "b: &y" ++ nl ++ "!u c", "b: &y !u" ++ nl ++ "c: d", "- &y" ++ nl ++ "!u c", "b: &y" ++ nl ++ "!u [c]: d",
   "b" ++ nl ++ "c", "b" ++ nl ++ "c: d", "\"b" ++ nl ++ "c\": d"]

def openers : List (String × Nat × List Nat) :=
  P922.openers ++ [("?\n: ", 2, [0]), ("---\n", 0, []), ("a: b\n", 0, []), ("- a\n- ", 2, [0])]

/-- Each landing at each open level's column and right of them, behind a break, a space or a comment,
behind each run of two properties, behind each opener. -/
def two : List String :=
  openers.flatMap fun (o, i, ds) => (runs2 i).flatMap fun r =>
    (ds ++ [i]).flatMap fun d => (landings d).flatMap fun l =>
      ["\n", " ", " # c\n"].map fun g => o ++ r ++ g ++ P918.sp d ++ l

/-- The strings earlier items named as stops of a side (items 867, 896, 901, 903, 911). -/
def named : List String :=
  ["?\n :", "? \n :", "?\n- :", "? ?\n  : - :", "a: b\n?\n :", "&a a: b\n? \n :",
   ": !\n-", "? !\n-", "?\n: -", "?\n: ?", "a: !\n-", "a:\n  !\n-", "a:\n  &a\n-", "?\n: !\n-",
   "?\n: a: b", "&a a: b\n*a : c", "! &x : b", "? ! \n! :", "a: ! \n! :",
   "?\n: ! a: b", "? a\n: [b]: c", "?\n: []:", "a:\n  ?\n  : [a]: b", "- ?\n  : [a]: b",
   "--- [a]: b", "\t[a]: b", "- \t[a]: b", "a:\n \t[b]: c", "--- [a\n]: b"]


/-- Rows aimed at the classes of a key's open the populations do not reach: behind a finished node
across a break, a park at a line's start, at or left of the level, behind `---`, a tab, a property. -/
def opens : List String :=
  ["a: \"b\"\n [c]: d", "- \"b\"\n [c]: d", "\"b\"\n[c]: d", "a: \"b\" [c]: d", "\"a\" [b]: c", "a: b\n [c]: d",
   "--- |\n x\n[b]: c", "a: |\n x\n [b]: c", "--- >\n x\n[b]", "---\n[a]: b", "--- [a]: b", "--- [a]", "--- [a\n]: b",
   "--- &x [a]: b", "... [a]: b", "\t[a]: b", "\t[a]", "- \t[a]: b", "a:\n \t[b]: c", "a:\t[b]: c", "a: \t[b]",
   "a:\n    b\n  [c]: d", "- - a\n [b]: c", "a:\n  - b\n [c]: d", "&x [a]: b", "&x !t [a]: b", "- &x [a]: b",
   "? &x [a]: b", "a: b\n&x !t [c]: d", "- a\n- &x !t [b]: c", "&x\n[a]: b", "!t\n  [a]: b", "a: &x\n  [b]: c",
   "- &x !t b: &y\n  !u [c]: d", "- &x b: &y\n  !u [c]", "&x &y [a]: b", "!t !u [a]", "a: &x [b]: c: d",
   "a: &x [b\n  ]: c", "? [a]: b", "- [a]: b", "- [a]\n: b", "[a]: b", "[a]:\n  b", "{a: b}: c", "[[a]]: b",
   "a: [b]: c", "-\n[a]: b", "a:\n  [b]: c", "a:\n  &x [b]: c", "a: !t {b: c}", "a: &x [b] # c", "a: &x [b]\nc: d"]

/-- At every base close of a key's open that owed: the open's landing is not on a later line than
the close (`CloseLine`'s last conjunct; the other conjuncts are `KeyOpenPathOn.close`). -/
def closeLine (r : String) : List Bool := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut ol := 0
  let mut out : List Bool := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if s.flowLevel == 0 && t.flowLevel != 0 then ol := (P205.prepS s).line
      if s.flowLevel != 0 && t.flowLevel == 0 && b then out := out ++ [decide (ol ≤ t.line)]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

/-- (closes of an owed open, those the open's line is behind) in accepted and in refused inputs. -/
def closeLineTally (rs : List String) : (Nat × Nat) × (Nat × Nat) :=
  rs.foldl (fun a r =>
    let l := closeLine r
    if l.isEmpty then a else
    let n := l.length
    let k := (l.filter id).length
    if P869.cls r == 0 then ((a.1.1 + n, a.1.2 + k), a.2) else (a.1, (a.2.1 + n, a.2.2 + k))) ((0, 0), (0, 0))

/-! ## The pins.  A search over these populations, not a proof

`reading`: per side, in the order of `sides`, ((asked in accepted inputs, asked in refused ones),
stops in accepted, stops in refused), then the first two inputs of each kind that stop each side.
`colonRest`'s asked count holds the `:` steps behind a node, `colonNodeBreak`'s (paid) among them.

* `indicatorRest` stops at accepted inputs on five populations, always behind a property across a
  break (`a: &x⏎  !t⏎- b`, `: !⏎-`); no stop at a refused input.
* `colonRest` stops at accepted inputs: behind no node (`?⏎ :`) and behind a property under a `?`
  (`? &x !t⏎  : c`).
* `aheadRest` stops at accepted inputs on `P926.pop` and `two`: a property behind a run that is full
  across a break (`a: &x⏎  !t⏎&y !u b: c`, `a: &x !t⏎!u &y b: c`).  Items 896 and 901 read none.
* `key` and `closeKeyRest` stop nowhere.  `closeKeyRest` is asked on NO step of the seven earlier
  populations (vacuous there); `two`, `opens` and `named` reach it.
* `classHist`: the asked rows of `key` and `closeKeyRest` by what is owed and by why no inherited
  key's `:` follows.  An accepted input never has a refused `:`, so the informative cells are the
  refused ones.  `closeLineTally`: `CloseLine`'s last conjunct has no refuter. -/

#guard (two.length, (two.filter (P869.cls · == 0)).length, opens.length, (opens.filter (P869.cls · == 0)).length,
    named.length, (named.filter (P869.cls · == 0)).length) ==
(40704, 23196, 53, 26, 29, 24)

#guard [P918.pop2, P918.pop 3, P926.pop, P928.flowPop, P948.deep, P901.pop 5, P901.popF 5].map reading ==
[([((3053, 7141), 63, 0), ((6124, 8486), 27, 0), ((1617, 4263), 0, 0), ((151, 1193), 0, 0), ((0, 0), 0, 0)],
  [("indicatorRest", ["a: &x\n  !t\n- b", "a: !t\n  &x\n- b"], []),
   ("colonRest", ["? &x\n  !t\n  : c", "? !t\n  &x\n  : c"], [])]),
 ([((2629, 2039), 80, 0), ((6752, 8183), 26, 15), ((6948, 7235), 0, 0), ((2240, 2537), 0, 0), ((0, 0), 0, 0)],
  [("indicatorRest", ["a: &x !t\n  \n-", "a: &x\n  !t\n  \n-"], []),
   ("colonRest", ["? &x !t\n  :", "? &x !t\n   :"], ["? &x !t\n  :\na", "? &x !t\n  : :"])]),
 ([((11960, 30880), 0, 0), ((31400, 27760), 0, 0), ((7045, 16040), 0, 0), ((1755, 4650), 1170, 0), ((0, 0), 0, 0)],
  [("aheadRest", ["a: &x\n  !t\n&y !u b: c", "a: &x\n  !t\n\n&y !u b: c"], [])]),
 ([((520, 4520), 0, 0), ((250, 7310), 0, 0), ((0, 0), 0, 0), ((0, 0), 0, 0), ((0, 0), 0, 0)], []),
 ([((960, 2838), 0, 0), ((2070, 5220), 0, 0), ((756, 2712), 0, 0), ((174, 876), 0, 0), ((0, 0), 0, 0)], []),
 ([((3980, 2603), 18, 0), ((15342, 11377), 8, 0), ((35, 99), 0, 0), ((0, 0), 0, 0), ((0, 0), 0, 0)],
  [("indicatorRest", ["&a a:\n  &a\n-", "&a a: b\n?\n: &a\n-"], []),
   ("colonRest", ["&a a: b\n? \n :", "&a a: b\n?  \n :"], [])]),
 ([((1362, 3319), 0, 0), ((7937, 17639), 6, 0), ((25, 55), 0, 0), ((0, 0), 0, 0), ((0, 0), 0, 0)],
  [("colonRest", ["&a a: b\n? \n :", "&a a: b\n?  \n :"], [])])]

#guard [two, opens, named].map reading ==
[([((26656, 20192), 704, 0),
   ((45596, 19870), 128, 64),
   ((14053, 9358), 0, 0),
   ((3920, 2631), 688, 0),
   ((48, 315), 0, 0)],
  [("indicatorRest", ["a: &x !t\n- b", "a: &x !t # c\n- b"], []),
   ("colonRest", ["? &x !t\n  : c", "? &x !t # c\n  : c"], ["? &x !t\n  :\n  b", "? &x !t # c\n  :\n  b"]),
   ("aheadRest", ["a: &x !t\n!u &y b: c", "a: &x !t # c\n!u &y b: c"], [])]),
 ([((6, 8), 0, 0), ((30, 11), 0, 0), ((5, 4), 0, 0), ((0, 1), 0, 0), ((5, 8), 0, 0)], []),
 ([((27, 1), 6, 0), ((35, 1), 6, 0), ((3, 0), 0, 0), ((0, 0), 0, 0), ((0, 5), 0, 0)],
  [("indicatorRest", [": !\n-", "? !\n-"], []), ("colonRest", ["?\n :", "? \n :"], [])])]

#guard classHist (two ++ named ++ opens) ==
[("closeKeyRest | a tab in the landing's run, key not saved at the open, on a value's line | no `:` next", 16, 0),
 ("closeKeyRest | a tab in the landing's run, key not saved at the open, on a value's line | the `:` refused (invalidImplicitKey)",
  0,
  10),
 ("closeKeyRest | a tab in the landing's run, key not saved at the open, on a value's line | the `:` refused (nestedMappingOnLine)",
  0,
  80),
 ("closeKeyRest | a tab in the landing's run, key saved at the open | no `:` next", 1, 0),
 ("closeKeyRest | a tab in the landing's run, key saved at the open | the `:` refused (tabInIndentation)", 0, 6),
 ("closeKeyRest | on the park's line behind `---`, key saved at the open | no `:` next", 1, 0),
 ("closeKeyRest | on the park's line behind `---`, key saved at the open | the `:` refused (contentOnDocumentStartLine)",
  0,
  2),
 ("closeKeyRest | on the park's line behind `---`, key saved at the open | the `:` refused (invalidImplicitKey)",
  0,
  2),
 ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (contentOnDocumentStartLine)",
  0,
  1),
 ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (trailingContent)",
  0,
  45),
 ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | no `:` next",
  35,
  0),
 ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the `:` refused (invalidImplicitKey)",
  0,
  21),
 ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the `:` refused (nestedMappingOnLine)",
  0,
  161),
 ("key | a node over a break (body, key not saved at it) | a `?` pending on the key's line", 0, 48),
 ("key | a node over a break (body, key not saved at it) | no `:` next", 288, 3),
 ("key | a node over a break (body, key not saved at it) | the `:` refused (invalidImplicitKey)", 0, 534),
 ("key | a tab in the landing's run, a property | no `:` next", 816, 724),
 ("key | a tab in the landing's run, a property | the `:` refused (nestedMappingOnLine)", 0, 48),
 ("key | a tab in the landing's run, a property | the key saved at the `:`", 56, 40),
 ("key | at or left of the level | the `:` refused (trailingContent)", 0, 192),
 ("key | at or left of the level, a property | no `:` next", 0, 474),
 ("key | on the park's line behind `---`, a property | no `:` next", 0, 1),
 ("key | on the park's line behind `:`, a property | no `:` next", 9774, 5447),
 ("key | on the park's line behind a property, a property | no `:` next", 3015, 1675),
 ("key | on the park's line behind a property, a property | the `:` refused (nestedMappingOnLine)", 0, 96),
 ("key | on the park's line behind a property, a property | the key saved at the `:`", 112, 80)]

#guard classHist (P918.pop2 ++ P918.pop 3 ++ P926.pop ++ P948.deep ++ P901.pop 5 ++ P901.popF 5 ++ P928.flowPop) ==
[("key | a tab in the landing's run | no `:` next", 387, 0),
 ("key | a tab in the landing's run | the `:` refused (tabInIndentation)", 0, 48),
 ("key | a tab in the landing's run, a property | no `:` next", 79, 269),
 ("key | across a break behind a finished node | no `:` next", 0, 2),
 ("key | across a break behind a finished node, a property | no `:` next", 0, 12),
 ("key | at or left of the level | no `:` next", 0, 359),
 ("key | at or left of the level | the `:` refused (trailingContent)", 0, 558),
 ("key | at or left of the level, a property | no `:` next", 0, 3029),
 ("key | on the park's line behind `---` | no `:` next", 99, 0),
 ("key | on the park's line behind `---`, a property | no `:` next", 547, 564),
 ("key | on the park's line behind `:` | no `:` next", 10, 0),
 ("key | on the park's line behind `:`, a property | no `:` next", 11088, 17012),
 ("key | on the park's line behind `:`, a property | the key saved at the `:`", 507, 128),
 ("key | on the park's line behind a property, a property | no `:` next", 3330, 8316),
 ("key | on the park's line behind a property, a property | the key saved at the `:`", 379, 107)]

#guard [two, opens, named, P901.popF 5, P928.flowPop].map closeLineTally ==
[((48, 48), 1659, 1659), ((6, 6), 11, 11), ((0, 0), 5, 5), ((5, 5), 11, 11), ((200, 200), 0, 0)]

#guard classExamples "key not saved at the open | the `:` refused" 4 (opens ++ two) ==
["--- &x [a]: b", "a:\n  - &x !t b: &y\n  !u [c]: d", "a:\n  - &x\n    !t b: &y\n  !u [c]: d",
 "a:\n  - !t\n    &x b: &y\n  !u [c]: d"]

/-! ## The skeleton for `closeKeyRest` (compiles; route compiles, not a payment)

`SideCloseKeyRest` off three named OPEN facts.  Nothing here is a payer: `TraceSidesCensus` reads
none of it. -/

/-- A landing a base open owed the key's state at: `KeyOpenPathOn.opened`'s premises. -/
def Owed (input : String) (p : ScannerState) : Prop :=
  ∃ sc0 c, ScanPrefix input sc0 ∧ sc0.flowLevel = 0 ∧
    scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ KeyOpenOwed input sc0 p

/-- The path keeps what its open owed (`KeyOpenPathOn.base` drops it). -/
lemma owed_of_path {P : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) : KeyOpenPathOn (fun p => P p ∧ Owed input p) input sc := by
  induction h with
  | opened path h_ok h0 h1 hp hr hP => exact .opened path h_ok h0 h1 hp hr ⟨hP, _, _, path, h0, hp, hr⟩
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'

/-- The measured part of `CloseLine`: the close restores the owed open's key, value line and levels. -/
lemma close_owed {P : ScannerState → Prop} {input : String} {sc s' : ScannerState}
    (C : CloseStep input sc s') (hk : KeyOpenPathOn P input sc) :
    ∃ p, Owed input p ∧ P p ∧ s'.simpleKey = p.simpleKey ∧
      s'.implicitValueLine = p.implicitValueLine ∧ s'.indents = p.indents := by
  obtain ⟨_, p, _, _, _, ⟨hP, hO⟩, he, hiv, hin⟩ := (owed_of_path hk).close C.1 C.2.2.1
  exact ⟨p, hO, hP, he, hiv, hin⟩

/-- OPEN.  `close_owed`, and the open's landing is not on a later line than the close. -/
def CloseLine (input : String) : Prop :=
  ∀ (P : ScannerState → Prop) sc s', CloseStep input sc s' → KeyOpenPathOn P input sc →
    ∃ p, Owed input p ∧ P p ∧ s'.simpleKey = p.simpleKey ∧
      s'.implicitValueLine = p.implicitValueLine ∧ s'.indents = p.indents ∧ p.line ≤ s'.line

/-- The scanner refuses the `:` that would read the key a close restored, at the opens on `P`. -/
def RefusedOn (P : ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', Owed input p → P p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    p.line ≤ s'.line → scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.simpleKey.pos.line = q.line →
    KeyKept q → False

/-- OPEN.  The open saved its own key, off an implicit value's line and off a sequence level's column
(`--- [a]: b`, `⇥[a]: b`). -/
def SavedOff (input : String) : Prop :=
  RefusedOn (fun p => p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input

/-- OPEN.  The open saved no key and stands on no implicit value's line (`- &x b: &y⏎  !u [c]: d`). -/
def UnsavedOff (input : String) : Prop :=
  RefusedOn (fun p => p.simpleKeyAllowed = false ∧ p.implicitValueLine ≠ some p.line) input

/-- Route compiles, not a payment.  On an implicit value's line the restored key is on the open's
line, so is the `:`, and the scanner refuses a second block `:` there (`a: &x [b]: c`; item 803's
argument without the key saved at the open). -/
lemma refused_valueLine (input : String) :
    RefusedOn (fun p => p.implicitValueLine = some p.line) input := by
  intro p s' q s'' ⟨sc0, c, path0, h00, hp0, _⟩ hv _ h0' he hiv _ hline hq hi hqk hposs h_cl h_kk
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, h0']; rfl
  have h_kp : p.simpleKey.pos.line ≤ p.line := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp0 with h | h
    · rw [h.2]; exact Nat.le_refl _
    · have hb := (bundle_of_prefix path0).cf.key (by rw [← h, ← he, ← hqk]; exact hposs)
      unfold L4YAML.Proofs.ColFloor.Behind at hb
      have := preprocess_line_ge hp0
      rw [h]; omega
  have h_ql := preprocess_line_ge hq
  rw [hqk, he] at h_cl
  have h1 : q.implicitValueLine = some q.line := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hq, hiv, hv]
    congr 1; omega
  have hmain : ∀ sd : ScannerState, sd.implicitValueLine = q.implicitValueLine → sd.line = q.line →
      sd.inFlow = false → scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s'') → False := by
    intro sd h_i h_l h_f hdd
    have := (L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd) h_f).1
    rw [h_i, h_l, h1] at this
    simp at this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nfq ⊢; split <;> exact h_nfq) hi.2

/-- **The skeleton**: `SideCloseKeyRest` off `CloseLine`, `SavedOff` and `UnsavedOff`.  A reduction;
none of the three is proved. -/
lemma sides_of_goals {input : String} (L : CloseLine input) (S : SavedOff input)
    (U : UnsavedOff input) : SideCloseKeyRest input := by
  intro sc s' C hk
  obtain ⟨p, hO, ⟨hnv, hns⟩, he, hiv, hind, hline⟩ := L _ sc s' C hk
  have path' : ScanPrefix input s' := C.2.2.2.1.step C.1
  refine .inr fun q s'' hq hi => ?_
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, C.2.2.1]; rfl
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  by_cases ha : p.simpleKeyAllowed = true
  · exact S p s' q s'' hO ⟨ha, hnv, hns⟩ path' C.2.2.1 he hiv hind hline hq hi h hposs h_cl h_kk
  · replace ha : p.simpleKeyAllowed = false := by simpa using ha
    by_cases hv : p.implicitValueLine = some p.line
    · exact refused_valueLine input p s' q s'' hO hv path' C.2.2.1 he hiv hind hline hq hi h hposs h_cl h_kk
    · exact U p s' q s'' hO ⟨ha, hv⟩ path' C.2.2.1 he hiv hind hline hq hi h hposs h_cl h_kk

end Tests.AdversarialInstantiation.P957
