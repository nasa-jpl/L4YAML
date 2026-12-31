module

public import Tests.AdversarialInstantiation.TraceSidePrice
public meta import Tests.AdversarialInstantiation.TraceSidePrice

/-!
# Item 960 — `closeKeyRest`'s three facts: `CloseLine` proved, `SavedOff` and `UnsavedOff` priced

Rows first: every base close of a flow collection, by the line of its open's landing and its own
(`CloseKeySide.CloseLine`'s last conjunct), on closes behind a line feed, a carriage return and both, at
depths one to four, nested and across lines.  A search over this population; the proof
(`closeLine`, `savedOff_of_line`, `unsavedOff_of_line`) moved to
`L4YAML.Proofs.Serialization.TraceOf.CloseKeySide` (item 1058).  Only rows are left here.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P960
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.CloseKeySide

/-- A flow collection at depth `d` whose brackets stand apart by `br`. -/
def nest (br : String) : Nat → String
  | 0 => "a"
  | d + 1 => "[" ++ br ++ nest br d ++ br ++ "]"

/-- Flow keys closed on their open's line and on a later one, by break and by depth. -/
def flows : List String :=
  (["", " ", "\n ", "\r ", "\r\n ", "\n\n ", " # c\n ", "\n\t"].flatMap fun br =>
    [1, 2, 3, 4].map (nest br)) ++
  ["[a,\n b]", "{a: b,\n c: d}", "[[a],\n [b]]", "[{a: [b,\n c]}]", "[a\r\n ,b]", "{a:\r b}",
   "[\"a\n b\"]", "['a\r\n b']", "[[a]\n ]", "{a: [b\n ]\n }", "[[[a]\n ]\n ]", "[]", "{}", "[\n]"]

/-- Where a flow key lands. -/
def heads : List String :=
  ["", "- ", "a: ", "? ", "--- ", "&x ", "a: &x ", "- &x !t ", "a:\n  ", "-\n", "- - ", "\t", "a: b\n",
   "- &x b: &y\n  !u ", "a:\r\n  ", "- a\r- "]

def tails : List String := [": b", "", ":\n  b", "\n: b", " : b", ":\r\n  b"]

def pop : List String :=
  heads.flatMap fun h => flows.flatMap fun f => tails.map fun t => h ++ f ++ t

/-- Flow keys behind an open that saved no key off a value's line (`UnsavedOff`'s rows). -/
def unsaved : List String :=
  ["a:\n  - &x !t b: &y\n  !u ", "a:\n  - &x\n    !t b: &y\n  !u ", "--- &x ", "--- &x !t ",
   "a:\r\n  - &x !t b: &y\r\n  !u ", "- - &x b: &y\n  !u "].flatMap fun h =>
    flows.flatMap fun f => tails.map fun t => h ++ f ++ t

/-- Flow keys with a document marker's text inside: in a scalar, alone on a line at column 0, behind
a break of either kind, in quotes. -/
def markers : List String :=
  ["", "--- ", "a: b\n--- ", "\t", "- ", "--- &x "].flatMap fun h =>
    ["[---]", "[a\n---\n]", "[\n--- a\n]", "[a\r\n---\r\n]", "[a\r---\r]", "{a: b\n...\n}", "[---\n]", "[a,\n ---]",
     "[a\n --- \n]", "['a\n---\nb']", "[\"\n--- \"]", "[a, --- ]", "{---: a}", "[[a\n---\n]]", "[a\n...\n--- \n]",
     "[a] # ---", "[a\n# ---\n]", "[- --]", "[a\n--- [b]\n]"].flatMap fun f => tails.map fun t => h ++ f ++ t

/-- At every base close of an owed open: the marker's line is the one read at the open's landing. -/
def docKept (r : String) : List Bool := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut od : Option Nat := none
  let mut out : List Bool := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if s.flowLevel == 0 && t.flowLevel != 0 then od := (P205.prepS s).docStartLine
      if s.flowLevel != 0 && t.flowLevel == 0 && b then out := out ++ [t.docStartLine == od]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

/-- In accepted and in refused inputs: (closes of an owed open, those that kept the marker's line). -/
def docTally (rs : List String) : (Nat × Nat) × (Nat × Nat) :=
  rs.foldl (fun a r =>
    let l := docKept r
    let n := l.length
    let k := (l.filter id).length
    if P869.cls r == 0 then ((a.1.1 + n, a.1.2 + k), a.2) else (a.1, (a.2.1 + n, a.2.2 + k))) ((0, 0), (0, 0))

/-- `markers` by what the scan does: (accepted, refused with a close row, refused before any close). -/
def markerReach : Nat × Nat × Nat :=
  ((markers.filter (P869.cls · == 0)).length,
   (markers.filter fun r => P869.cls r != 0 && !(docKept r).isEmpty).length,
   (markers.filter fun r => P869.cls r != 0 && (docKept r).isEmpty).length)

/-- At every base close: (the open's landing line, the close's line, the open owed the key's state). -/
def closes (r : String) : List (Nat × Nat × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut ol := 0
  let mut out : List (Nat × Nat × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if s.flowLevel == 0 && t.flowLevel != 0 then ol := (P205.prepS s).line
      if s.flowLevel != 0 && t.flowLevel == 0 then out := out ++ [(ol, t.line, b)]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

/-- In accepted and in refused inputs: (base closes, those of an owed open, those of an owed open on
a later line than its landing, those of any open the landing's line is behind). -/
def tally (rs : List String) : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  rs.foldl (fun a r =>
    let l := closes r
    if l.isEmpty then a else
    let add := fun (x : Nat × Nat × Nat × Nat) =>
      (x.1 + l.length, x.2.1 + (l.filter (·.2.2)).length,
        x.2.2.1 + (l.filter fun c => c.2.2 && c.1 < c.2.1).length,
        x.2.2.2 + (l.filter fun c => c.1 ≤ c.2.1).length)
    if P869.cls r == 0 then (add a.1, a.2) else (a.1, add a.2)) ((0, 0, 0, 0), (0, 0, 0, 0))

/-- The first `n` inputs with a close of an owed open on a later line. -/
def later (n : Nat) (rs : List String) : List String :=
  (rs.filter fun r => (closes r).any fun c => c.2.2 && c.1 < c.2.1).take n

/-- `closeKeyRest`'s asked rows only. -/
def off (rs : List String) : List (String × Nat × Nat) :=
  (P957.classHist rs).filter fun e => e.1.startsWith "closeKeyRest"

/-! ## The pins.  A search, not a proof

`tally`: in accepted and in refused inputs, (base closes, those of an owed open, those of an owed open
on a later line than its landing, those the landing's line is behind): the last equals the first on
every row, so `CloseLine`'s last conjunct has no refuter; then by break (line feed, carriage return,
both) and by depth one to four.  `off`: `closeKeyRest`'s asked rows by class; `pop` reaches `SavedOff` (a tab,
`---`) and the paid value's line; `unsaved` reaches `UnsavedOff`.  No row is a `STOP`: at each the `:`
is absent, refused, or saves its own key (the open on an earlier line than the `:`). -/

#guard (pop.length, (pop.filter (P869.cls · == 0)).length) ==
  (4416, 1007)

#guard tally pop ==
  ((1007, 256, 196, 1007), 2677, 1034, 794, 2677)

#guard ["\n ", "\r ", "\r\n "].map (fun b => tally (pop.filter fun r => (r.splitOn b).length > 1)) ==
  [((622, 156, 156, 622), 2222, 794, 694, 2222),
  ((85, 30, 30, 85), 335, 120, 120, 335),
  ((222, 36, 36, 222), 987, 329, 279, 987)]

#guard [1, 2, 3, 4].map (fun d => tally (heads.flatMap fun h => tails.map fun t => h ++ nest "\n " d ++ t)) ==
  [((17, 6, 6, 17), 67, 24, 24, 67),
  ((17, 6, 6, 17), 67, 24, 24, 67),
  ((17, 6, 6, 17), 67, 24, 24, 67),
  ((17, 6, 6, 17), 67, 24, 24, 67)]

#guard off pop ==
  [("closeKeyRest | a tab in the landing's run, key saved at the open | no `:` next", 46, 0),
  ("closeKeyRest | a tab in the landing's run, key saved at the open | the `:` refused (invalidImplicitKey)", 0, 144),
  ("closeKeyRest | a tab in the landing's run, key saved at the open | the `:` refused (tabInIndentation)", 0, 40),
  ("closeKeyRest | a tab in the landing's run, key saved at the open | the key saved at the `:`", 0, 46),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | no `:` next", 46, 0),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | the `:` refused (contentOnDocumentStartLine)",
   0,
   40),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | the `:` refused (invalidImplicitKey)",
   0,
   144),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | the key saved at the `:`", 0, 46),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | no `:` next",
   41,
   0),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the `:` refused (invalidImplicitKey)",
   0,
   124),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the `:` refused (nestedMappingOnLine)",
   0,
   40),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the key saved at the `:`",
   41,
   0)]

#guard (unsaved.length, tally unsaved) ==
  (1656, (92, 92, 72, 92), 700, 700, 360, 700)

#guard off unsaved ==
  [("closeKeyRest | on the park's line behind a property, key not saved at the open | no `:` next", 92, 40),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (contentOnDocumentStartLine)",
   0,
   80),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (invalidImplicitKey)",
   0,
   288),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (trailingContent)",
   0,
   160),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the key saved at the `:`", 0, 132)]

#guard ([pop, unsaved, markers].map docTally, markers.length, markerReach) ==
  ([((256, 256), 1034, 1034), ((92, 92), 700, 700), ((40, 40), 152, 152)], 684, 75, 152, 457)

#guard ["\n ", "\r ", "\r\n "].map (fun b => docTally (pop.filter fun r => (r.splitOn b).length > 1)) ==
  [((156, 156), 794, 794), ((30, 30), 120, 120), ((36, 36), 329, 329)]

open P957

/-! ## `CloseLine`, proved in the test tree (no library line; `TraceSidesCensus` reads none of it) -/














/-! ## `SavedOff` and `UnsavedOff`, priced: each reduced to its opens with the `:` on the open's line

Route compiles, not a payment; `SavedOnLine` and `UnsavedOnLine` are OPEN. -/






/-- Route compiles, not a payment: `SideCloseKeyRest` off the two OPEN facts, `CloseLine` proved. -/
lemma sides_of_lines {input : String} (S : SavedOnLine input) (U : UnsavedOnLine input) :
    SideCloseKeyRest input :=
  sides_of_goals (closeLine input) (savedOff_of_line S) (unsavedOff_of_line U)

end Tests.AdversarialInstantiation.P960
