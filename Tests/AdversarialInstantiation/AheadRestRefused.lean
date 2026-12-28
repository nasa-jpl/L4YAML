module

public import Std.Data.HashMap
public import Tests.AdversarialInstantiation.AheadRestClasses
public meta import Tests.AdversarialInstantiation.AheadRestClasses

@[expose] public section

/-!
# Item 1012 — `aheadRest` at the refused inputs: the asked rows by the disjunct of `KeyOwed`

Predictions, written before any build or instrument ran on this tree (caf3f47c).  A *row* is a base
property's step the walk of item 957 asks the side at, under the narrowed run (`P1003.ownRunClearB`).
Members are the accepted inputs (`P869.cls` 0), non-members the refused ones.

* R1: the walk repeats item 1010's rows: "asked, no inherited key's `:` … the `:` refused" at (0, 495) on
  `P926.pop` and (0, 576) on `P957.two`, no stop of the side on either.
* R2: at those rows one disjunct of `KeyOwed` holds at 90% or more of each population: off a mapping
  level's column and off the sequence's (`¬ map ∧ ¬ SeqTop`), `KeyResidue` by `KeyWhiteRun` on the park's
  own line.  `|`, `>` and the later line never hold (a property is one line); `KeyResidue`'s fourth side
  never holds there (it wants the mapping level's column the disjunct denies); `SeqTop` and the mapping
  level's column hold at no row; `OpenFinished`'s necessary half (`FinishedLast`) at fewer than 10%.
* R3: the side's other premise is vacuous at every such row: `PropStepClear` is false (the run's first
  property was owed already), so no row reads a disjunct of `PropRunOwed`.
* R4: the scanner's refusals are of at most three kinds; the most rows of `P926.pop` are refused as a
  second block mapping on an implicit value's line, the most of `two` at a sequence level's column.
* R5: at every row one of three facts of the property's own landing gives the refusal: its line is the
  implicit value's; its saved key stands at the top sequence level's column; its line is the `---`'s.
* R6: with the first disjunct split by R5's facts, the value line's part is proved by the last third of
  `sideAheadValue` with no key saved at the property (at most 90 lines); the disjunct whole is over 150.
* R7: no part needs a new premise at a caller; the statement of `SideAheadRest` need not change if all
  its disjuncts are paid in one lemma, and must be split (a ruling) to land one of them alone.

Readings on this tree, provisional until repeated on the integration base.  `aheadrestrefused MODE POP`, each population
twice, byte-identical; (members, non-members):

* asked rows: (585, 1830) on `P926.pop`, (3232, 2579) on `two`; the refused `:` at (0, 495) and (0, 576), as item 1010's `flip` reads.
* `KeyOwed` at every asked row of both: `KeyWhiteRun` on the park's own line, off both columns.  `OpenFinished`'s
  necessary half beside it at (0, 495) of (0, 495) and (0, 192) of (0, 576), all at a sequence level's column.
* the refused rows, all behind a property with no key saved at it and no clear run: the key at the sequence's
  column (0, 495) and (0, 192), `trailingContent`; the value's line (0, 0) and (0, 384), `nestedMappingOnLine`.
* `directed` (8,424 inputs): (0, 372) refused rows, a second disjunct (`KeyWhiteRun` by a tab from a line's start, 48)
  and two more facts (the `---`'s line, a tab before the key).  No row there reads "no named fact".
* `alone`: no step where a fact of `landingFacts` holds has its `:` taken, on the six populations.

Scored: R1 HELD.  R2 HELD on the disjunct (all rows, not 90%), REFUTED on `OpenFinished` (its necessary half holds at more
than 10%).  R3 HELD.  R4 HELD on the count (two kinds), REFUTED on which leads: the sequence's column on `P926.pop`, the
value's line on `two`.  R5 HELD on the two populations, REFUTED on `directed` (a fourth fact, the tab).  R6, R7: prices,
no proof written.

Second round, predictions written before its instrument exists: the same rows by the input's class (`P869.cls`: 0 parses,
1 scans and does not parse, 2 the scan errors) and by the steps left to the scan's refusal.

* S1: every row whose `:` is refused is at an input of class 2, on every population; none at class 1 or 0.
* S2: exactly one accepted step (the scalar's) stands between the asked step and the scan's refusal at every such row.
* S3: at classes 0 and 1 the side has no stop.  Class 0 is asked at 585, 3232 and 541 rows (`P926.pop`, `two`,
  `directed`), class 1 at no more than 50 on each.
* S4: no input of the six populations is of class 1 (read before this line was written), so S3 at class 1 is vacuous
  there.  `undeclared` reads each population's `!t` as `!e!t`, a tag whose handle no directive declares: the scanner takes
  it, the parser refuses it.  Predicted there: every class-0 input holding `!t` becomes class 1 with its asked rows, and
  the side has no stop at class 1.

Second round, read (`cls`, `left`, `inputs`, `askedcls`; provisional as above):

* the refused rows, (0, 495), (0, 576) and (0, 372): all at class 2, all with one accepted step left.
* class 0: (585, 0), (3232, 0) and (541, 0) asked rows, no stop.  Class 1: no input of the six populations.
* `undeclared`, class 1: (0, 585), (0, 3232) and (0, 481) asked rows, no stop and no refused `:`.

Scored: S1, S2 HELD.  S3 HELD at class 0, vacuous at class 1 on the six populations.  S4 HELD on the stops and on `P926.pop` and
`two`; REFUTED on `directed`, where `&x!e!t` is one anchor's name and the input still parses (488 inputs, 30 asked rows).
-/

namespace Tests.AdversarialInstantiation.P1012
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The characters between two offsets of one input. -/
def between (cs : List Char) (a b : Nat) : List Char :=
  let f := cs.foldl (fun (o, out) c =>
    (o + c.utf8Size, if a ≤ o && o < b then c :: out else out)) (0, [])
  f.2.reverse

def white (l : List Char) : Bool := l.all fun c => c == ' ' || c == '\t'

/-- `KeyWhiteRun`'s first side: whites from the park's cursor, off a line's start. -/
def ownLineB (s p : ScannerState) : Bool :=
  s.col != 0 && s.line == p.line && white (between p.input.toList s.offset p.offset)

/-- `KeyWhiteRun`'s second side: from a line's start at or behind the park, whites with a tab. -/
def tabRunB (s p : ScannerState) : Bool :=
  p.col ≤ p.offset && s.offset ≤ p.offset - p.col &&
    (let w := between p.input.toList (p.offset - p.col) p.offset
     w.length == p.col && white w && w.contains '\t')

/-- `CompactGuard`, decided on the deciders of its parts. -/
def compactGuardB (s p : ScannerState) : Bool :=
  s.allowDirectives || !P165.entryLastB s || P278.topB p || decide (s.line < p.line) || !P285.noRunTabB s p

/-- The sides of `KeyOwed` that hold at a one-line property landing at `p` off the park `s`, by name.
`OpenFinished` is read by its necessary half (`0 < offset`, `FinishedLast`). -/
def owedSides (s p : ScannerState) (c : Char) : List String :=
  let lvl := if P278.topB p then "map column" else if P278.seqTopB p then "`SeqTop`" else "off both columns"
  let w := (if ownLineB s p then ["whites on the park's line"] else []) ++
    (if tabRunB s p then ["a tab from a line's start"] else [])
  let ks := (if c == '|' || c == '>' then ["a block scalar"] else []) ++
    (if P278.topB p || P278.seqTopB p then w
     else (if s.offset != 0 && P269.finLastB s then ["`OpenFinished`?"] else []) ++
      (if s.col == 0 && !s.allowDirectives then ["the park at a line's start"] else []) ++
      (if compactGuardB s p then w else []) ++
      (if decide ((p.col : Int) ≤ p.currentIndent) then ["at or left of the level"] else []))
  if ks.isEmpty then [s!"{lvl}: NONE"] else ks.map fun k => s!"{lvl}: {k}"

/-- The side's second premise at the step: vacuous, or the disjuncts of `PropRunOwed` that hold. -/
def runSides (s p : ScannerState) (c : Char) (b : Bool) : String :=
  if !b then "no clear run" else
  "clear run, " ++ ", ".intercalate (
    (if decide (s.line < p.line) then ["a later line"] else []) ++ (if s.col == 0 then ["column 0"] else []) ++
    (if p.offset == s.offset then ["right behind"] else []) ++ (if P1003.gap s == some 0 then ["the run full"] else []) ++
    (if c == '&' && P287.anchorLastB s || c == '!' && P287.tagLastB s then ["the same kind"] else []))

/-- The facts of a property's landing `p` a refused `:` is read off: `scanValueValidate`'s two line
checks, its sequence-column check (`SeqTopKey`), `scanValueIndentTabCheck`. -/
def landingFacts (p : ScannerState) : List String :=
  (if p.implicitValueLine == some p.line then ["the value's line"] else []) ++
    (match p.indents.back? with
      | some e => if e.isSequence && e.column == (p.simpleKey.pos.col : Int) then ["the key at the sequence's column"] else []
      | none => []) ++
    (if p.docStartLine == some p.line then ["the `---`'s line"] else []) ++
    (if ScannerState.hasTabInPrecedingWhitespaceLoop p.input p.simpleKey.pos.offset p.simpleKey.pos.offset then
      ["a tab before the key"] else [])

/-- `landingFacts` at `p`, and whether the `:` behind the scalar's step to `u` is off its key's line. -/
def facts (p u : ScannerState) : List String :=
  let q := P205.prepS u
  let fs := landingFacts p ++ (if q.simpleKey.pos.line != q.line then ["the `:` off the key's line"] else [])
  if fs.isEmpty then ["no named fact"] else fs

/-- The row's class behind its outcome: sides, the run's premise, the park; at a refused `:` the
facts and the error. -/
def rowClass (short : Bool) (s : ScannerState) (b : Bool) : String :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some t) =>
    let k := " + ".intercalate (owedSides s p c)
    let refused := match scanNextToken t with
      | .ok (some u) => if P757.noColonWhy u == "the `:` refused" && !u.simpleKeyAllowed then
          s!" | {" + ".intercalate (facts p u)} | {P957.why u}" else ""
      | _ => ""
    if short then k else
      s!"{k} | {runSides s p c b} | behind {P957.parkKind s}, key {if p.simpleKeyAllowed then "saved" else "not saved"} at it{refused}"
  | _, _ => "no step"

/-- The asked rows of the side at `r`: (outcome, class). -/
def rows (short : Bool) (r : String) : List (String × String) :=
  (P957.arms r P1003.ownRunClearB fun s b => " || " ++ rowClass short s b).filterMap fun l =>
    if P957.sideOf l == "aheadRest" && P957.asked l then
      match l.splitOn " || " with
      | [o, k] => some ((o.splitOn "aheadRest | ").getLastD "", k)
      | _ => some ("unread", l)
    else none

/-- Parks the two large populations do not land a property on: markers, tabs, explicit values, finished
nodes, sequence levels; each × runs of one to three properties × what follows. -/
def parks : List String :=
  ["", " ", "\t", " \t", "- ", "-\t", "- \t", "-\n", "-\n  ", "-\n\t", "- - ", "- -\t", "? ", "?\t", "? a\n: ", "? a\n:\t",
   "?\n: ", "a: ", "a:\t", "a:\n  ", "a:\n  \t", "a:\n- ", "a:\n- b\n", "a:\n  - b\n  ", "a:\n  b\n", "a: b\n", "a: b\n ",
   "- a\n", "- a\n ", "--- ", "---\t", "---\n", "---\n ", "---\n\t", "a\n...\n", "a\n...\n ", "%YAML 1.2\n--- ", "\"a\" ",
   "[a] ", "&z a ", "a: &z b ", "a: |\n  x\n", "a: |\n  x\n ", "- |\n x\n", "- |\n x\n ", "# c\n", "&z\n", "- &z\n", "- &z\n  ",
   "a: &z\n", "a: &z\n  ", "- a: ", "- a:\n  ", "- a: b\n  "]

def runs3 : List String :=
  ["&x", "!t", "&x !t", "!t &x", "&x\t!t", "&x &y", "!t !u", "&x !t &y", "&x\n!t", "&x\n  !t", "&x !t\n!u &y", "&x!t"]

def tails : List String :=
  [" b: c", " b : c", " \"b\": c", " b\n: c", "\tb: c", "\n b: c", " b", " b\n  c: d", " :", " - b", " *z : c", " [b]: c", "b: c"]

def directed : List String :=
  parks.flatMap fun p => runs3.flatMap fun r => tails.map fun t => p ++ r ++ t

structure Cell where
  key : String
  yes : Nat := 0
  no : Nat := 0
  yesFirst : Option String := none
  noFirst : Option String := none
deriving Repr, BEq

/-- Count the labels `f` gives per input, members (accepted) and non-members apart, first input of each. -/
def hist (f : String → List String) (rs : List String) : List Cell := Id.run do
  let mut m : Std.HashMap String Cell := {}
  let mut order : List String := []
  for r in rs do
    let ls := f r
    if ls.isEmpty then continue
    let ok := P869.cls r == 0
    for l in ls do
      let e := match m[l]? with | some e => e | none => { key := l }
      if !m.contains l then order := l :: order
      m := m.insert l (if ok then { e with yes := e.yes + 1, yesFirst := e.yesFirst <|> some r }
        else { e with no := e.no + 1, noFirst := e.noFirst <|> some r })
  return (order.filterMap (m[·]?)).mergeSort fun a b => a.key ≤ b.key

def isRefused (o : String) : Bool := (o.splitOn "the `:` refused").length > 1

/-- Every asked row, by its outcome. -/
def outcomes : List String → List Cell := hist fun r => (rows true r).map (·.1)
/-- Every asked row, by the sides of `KeyOwed` that hold, whatever the outcome. -/
def bySide : List String → List Cell := hist fun r => (rows true r).map (·.2)
/-- The rows whose `:` is refused, by the sides of `KeyOwed`. -/
def refusedBySide : List String → List Cell :=
  hist fun r => ((rows true r).filter (isRefused ·.1)).map (·.2)
/-- The rows whose `:` is refused, by everything read. -/
def refusedFull : List String → List Cell :=
  hist fun r => ((rows false r).filter (isRefused ·.1)).map (·.2)
/-- Every asked row, by its outcome and its sides. -/
def full : List String → List Cell := hist fun r => (rows true r).map fun x => s!"{x.1} | {x.2}"

/-- The asked rows no premise of `PropAheadFree` clears, by the landing's facts, whatever follows the scalar. -/
def unclearedByFact : List String → List Cell := hist fun r =>
  (P957.arms r P1003.ownRunClearB fun s _ =>
      let fs := landingFacts (P205.prepS s)
      " || " ++ if fs.isEmpty then "no named fact" else " + ".intercalate fs).filterMap fun l =>
    if (l.splitOn "aheadRest | asked, no inherited key's `:`").length > 1 then (l.splitOn " || ").getLast? else none

/-- Each fact as a premise by itself: over every base property's step, asked or not, with a scalar next
off `PropOwed` and a `:` handed behind it whose key is before it, the fact and whether the `:` is taken.
A taken `:` with no key's state is a counterexample to the refusal; one is counted wherever it is taken. -/
def factAlone : List String → List Cell := hist fun r => Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      match scanNextToken_preprocess s, scanNextToken_preprocess t, scanNextToken t with
      | .ok (some (p, c)), .ok (some (q, d)), .ok (some u) =>
        if s.flowLevel == 0 && (c == '&' || c == '!') && P287.contentArmB s c && P287.contentArmB t d &&
            !u.simpleKeyAllowed && P281.propClearB t q u d then
          let w := P757.noColonWhy u
          if P287.keyColonB u then out := out ++ (landingFacts p).map (· ++ ": the `:` TAKEN")
          else if w == "the `:` refused" then out := out ++ (landingFacts p).map (· ++ ": the `:` refused")
      | _, _, _ => pure ()
      s := t
    | _ => fuel := 0
  return out

/-- The accepted steps from `t` to the scan's error (0: the next step refuses); `none` where the steps end without one. -/
def stepsLeft (fuel : Nat) (t : ScannerState) (n : Nat := 0) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match scanNextToken t with
    | .error _ => some n
    | .ok none => none
    | .ok (some u) => stepsLeft fuel u (n + 1)

/-- The asked rows of the side at `r`: (outcome, what `f` reads at the asked step). -/
def rowsBy (f : ScannerState → String) (r : String) : List (String × String) :=
  (P957.arms r P1003.ownRunClearB fun s _ => " || " ++ f s).filterMap fun l =>
    if P957.sideOf l == "aheadRest" && P957.asked l then
      match l.splitOn " || " with
      | [o, k] => some ((o.splitOn "aheadRest | ").getLastD "", k)
      | _ => some ("unread", l)
    else none

def clsLabel (r : String) : String := s!"cls {P869.cls r}"

/-- The refused rows by the input's class, the sides of `KeyOwed` and the scanner's refusal. -/
def refusedByCls : List String → List Cell := hist fun r =>
  ((rows false r).filter (isRefused ·.1)).map fun x =>
    let ks := x.2.splitOn " | "
    s!"{clsLabel r} | {ks.headD ""} | {ks.getLastD ""}"

/-- The refused rows by the accepted steps left, with the scanner's refusal. -/
def refusedByLeft : List String → List Cell := hist fun r =>
  ((rowsBy (fun s => match scanNextToken s with
    | .ok (some t) =>
      let e := match scanNextToken t with | .ok (some u) => P957.why u | _ => "no scalar's step"
      (match stepsLeft ((r.utf8ByteSize + 1) * 4) t with | some n => s!"{n} left" | none => "no refusal") ++ s!" | {e}"
    | _ => "no step") r).filter (isRefused ·.1)).map (·.2)

/-- The inputs by class. -/
def inputsByCls : List String → List Cell := hist fun r => [clsLabel r]

/-- Every asked row by the input's class and the outcome: `STOP` is a row no mirror clears. -/
def askedByCls : List String → List Cell := hist fun r => (rows true r).map fun x => s!"{clsLabel r} | {x.1}"

/-- The inputs holding `!t`, each with its handle undeclared: `P869.cls` 1 where the original parses. -/
def undeclared (rs : List String) : List String :=
  (rs.filter fun r => (r.splitOn "!t").length > 1).map (·.replace "!t" "!e!t")

/-- The first input of every class the readings name, members and non-members, and three inputs the side is not asked at. -/
def pinned : List String :=
  ["- &x\n  !t\n&y !u b: c", "- &x !t\n!u &y b: c", "a: &x !t b: c", "a: &x !t b", "a: &x !t\nb: c", "a: &x !t\n  &y\nb: c",
   "a: &x !t\n[b]: c", "a: &x !t - b", "- &x !t\n!u &y b", "- a\n&x !t b: c", "\t&x b: c", "\t&x b", "\t&x\n b: c", "a:\n  \t&x b: c",
   "---\n\t&x b: c", "--- &x b: c", "--- &x b", "---\t&x b: c", "-\t&x b: c", "\t&x !t b: c", "--- &x !t b: c", "---\t&x !t b: c",
   "a:\t&x !t b: c", "a: &x !t b\n: c", "a: &z !s b &x b: c", "&x !t b: c", "a: &x b: c", "-\n&x b: c"]

def tally (cs : List Cell) : List (String × Nat × Nat) := cs.map fun c => (c.key, c.yes, c.no)

/-! ## The pins: Boolean mirrors on 28 inputs, a search, not a proof

Members first, non-members second.  The large populations are read by `aheadrestrefused` only, not pinned. -/

#guard tally (outcomes pinned) ==
  [("asked, `PropOwed` at the next step", 2, 4),
    ("asked, no inherited key's `:` behind the next step: no `:` next", 3, 1),
    ("asked, no inherited key's `:` behind the next step: the `:` refused", 0, 15),
    ("asked, no inherited key's `:` behind the next step: the key saved at the `:`", 1, 0), ("asked, no next step", 0, 1),
    ("asked, the next step is no content's", 1, 0)]

#guard tally (refusedBySide pinned) ==
  [("off both columns: `OpenFinished`? + off both columns: whites on the park's line", 0, 3),
    ("off both columns: a tab from a line's start", 0, 3), ("off both columns: whites on the park's line", 0, 9)]

#guard tally (unclearedByFact pinned) ==
  [("a tab before the key", 1, 5), ("the `---`'s line", 1, 2), ("the `---`'s line + a tab before the key", 0, 2),
    ("the key at the sequence's column", 0, 4), ("the value's line", 2, 2), ("the value's line + a tab before the key", 0, 1)]

#guard tally (factAlone pinned) ==
  [("a tab before the key: the `:` refused", 0, 8), ("the `---`'s line: the `:` refused", 0, 4),
    ("the key at the sequence's column: the `:` refused", 0, 4), ("the value's line: the `:` refused", 0, 4)]

#guard tally (inputsByCls pinned) == [("cls 0", 8, 0), ("cls 2", 0, 20)]

#guard (tally (refusedByCls pinned)).all (fun x => x.1.startsWith "cls 2") &&
  ((refusedByCls pinned).map (·.no)).sum == 15

#guard tally (refusedByLeft pinned) ==
  [("1 left | the `:` refused (contentOnDocumentStartLine)", 0, 4), ("1 left | the `:` refused (nestedMappingOnLine)", 0, 3),
    ("1 left | the `:` refused (tabInIndentation)", 0, 5), ("1 left | the `:` refused (trailingContent)", 0, 3)]

#guard tally ((askedByCls pinned).filter fun c => !c.key.startsWith "cls 2") ==
  [("cls 0 | asked, `PropOwed` at the next step", 2, 0),
    ("cls 0 | asked, no inherited key's `:` behind the next step: no `:` next", 3, 0),
    ("cls 0 | asked, no inherited key's `:` behind the next step: the key saved at the `:`", 1, 0),
    ("cls 0 | asked, the next step is no content's", 1, 0)]

#guard tally (inputsByCls (undeclared pinned)) == [("cls 1", 0, 5), ("cls 2", 0, 11)]

#guard tally ((askedByCls (undeclared pinned)).filter fun c => c.key.startsWith "cls 1") ==
  [("cls 1 | asked, `PropOwed` at the next step", 0, 1),
    ("cls 1 | asked, no inherited key's `:` behind the next step: no `:` next", 0, 1),
    ("cls 1 | asked, no inherited key's `:` behind the next step: the key saved at the `:`", 0, 1),
    ("cls 1 | asked, the next step is no content's", 0, 1)]

end Tests.AdversarialInstantiation.P1012
