module

public import Tests.AdversarialInstantiation.StartCursorRows
public meta import Tests.AdversarialInstantiation.StartCursorRows
public import Tests.Guards.Proofs.StartBehindGap
public meta import Tests.Guards.Proofs.StartBehindGap

/-!
# Item 1053 — rows for `CommentBlank`, the one premise of `gap`

Read over EVERY state of a scan, the last one included.  The rows first read for this item (84 inputs) read only
the states that step on, and so missed `"a"#` and `'a'#`: a scalar last, at `#` off column 0, the quote behind,
the gate closed.  Membership is `Tests.TraceEnum.traces`, a search not proved against `TraceOf`.
-/

@[expose] public section

open Tests.AdversarialInstantiation.P1040 L4YAML L4YAML.Scanner L4YAML.Tests.Guards.OwedStatement
open L4YAML.CharPredicates

namespace Tests.AdversarialInstantiation.P1053

def hashRows : List String := ["a#b", "a #b", "a\t#b", "\"a\"#", "\"a\"#b", "\"a\" #b", "\"a\"\t#b", "'a'#", "'a'#b", "'a' #b",
  "*a#", "*a #b", "&a x: *a#", "&a x: *a #b", "- &a x\n- *a#b", "- &a x\n- *a #b", "- &a x\n- *a\t#b", "[a]#", "[a]#b", "[a] #b", "{a: b}#", "{a: b}#b", "{a: b} #b",
  "|#", "|#b", "| #b", "a: |#b\n c", "a: | #b\n c", "a: |\t#b\n c", "&a#", "&a#b", "&a #b\nc", "!t#", "!t#b", "!t #b\nc",
  "a\n#b", "\"a\"\n#b", "'a'\n#b", "- &a x\n- *a\n#b", "a: |\n c\n#b", "a: |\n c\n#b\nd: e", "[a]\n#b", "a\n#b\nc", "\"a\"\n#b\n\"c\"",
  "a: b\n#c\nd: e", "a: b #c\nd: e", "a: \"b\"#c\nd: e", "a: \"b\" #c\nd: e", "a: 'b'\t#c\nd: e", "a: b\n  #c\nd: e", "a: b\n\t#c\nd: e",
  "a", "\"a\"", "'a'", "a: |", "a: |\n b", "- &a x\n- *a", "a #", "\"a\" #", "a: \uFEFF#c", "- \uFEFF# c", "a\uFEFF#c", "\"a\"\uFEFF#c", "\uFEFF#c\na", "\uFEFFa #c", "a\uFEFF", "a\uFEFF #c", "a\uFEFF: b", "- &a\uFEFF x\n- *a\uFEFF #b", "- &a\uFEFF x\n- *a\uFEFF", "a \uFEFF", "\"a\" \uFEFF", "a: b \n", "a: \"b\" \n", "- &a x\n- *a \n", "a: b\t\nc: d",
  "a\uFEFF#c", "a: b\uFEFF#c\nd: e", "\"a\"\uFEFF#c", "'a'\uFEFF#c", "- &a x\n- *a\uFEFF#c", "a: |\uFEFF#c\n d", "a: b \uFEFF#c\nd: e", "a: b\uFEFF #c\nd: e"]


def start (i : String) : ScannerState :=
  let s := (ScannerState.mk' i).emit .streamStart
  match s.peek? with | some '\uFEFF' => s.consumeBOM | _ => s

def walkS (s : ScannerState) : Nat → List ScannerState
  | 0 => []
  | n + 1 => match scanNextToken s with
    | .ok (some s') => s' :: walkS s' n
    | _ => []

def extra : List String := ["\"a\"#", "'a'#", "\"a\uFEFF\" #c", "\"a\uFEFF\"#c", "'a\uFEFF' #c", "\"\uFEFF\" #c", "a: \"b\uFEFF\" #c\nd: e",
  "- &a x\n- *a #c", "a \uFEFF #c", "a\uFEFF", "a: b\n\uFEFF#c", "a: |\n b\n#c", "a: |\n b\uFEFF\n#c", "a: |\n b\uFEFF", "a: >\n b\n\uFEFF#c",
  "\uFEFFa #c", "\uFEFF\"a\" #c", "\uFEFF\"a\"#c", "\uFEFFa#c", "\"a\"\uFEFF", "'a'\uFEFF #c", "a\t\uFEFF#c", "a: 'b\uFEFF'\t#c"]

/-- Inputs that are no members and hold a plain scalar with a comment behind a blank: without them the gate is
open at no state of the others. -/
def more : List String := ["a #b\n]", "a: b #c\n}", "- a #b\n  ]", "a\t#b\n]", "a #b\n\"c\" \"d\"", "a: b #c\n- d",
  "a #b\n\t- c", "a: b\t#c\n\td: e", "- a #b\n-c: [", "a #b\n%c"]

/-- The comment gate (`ScannerCoupling.CommentOk`), as a `Bool`. -/
def gate (s : ScannerState) : Bool := s.col == 0 || match s.peekBack? with
  | none => true
  | some c => isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF'

/-- every state of a scan: 0 states; 1 a scalar or an alias last outside flow; 2 of those at `#` off column 0;
3 of those with the gate open; 4 of those with no blank behind (`CommentBlank` false); 5 of (2) with the gate
closed; 6 of (2) with a byte order mark behind -/
def hRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 7 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for s in walkS (start i) (4 * i.utf8ByteSize + 8) do
        let b (x : Bool) (k : Nat) (t : Array Nat) := t.modify k (· + x.toNat)
        t := b true 0 t
        if let some v := s.tokens.toList.getLast? then
          let body := v.val.isNodeBody && s.flowLevel == 0
          let hsh := body && s.col != 0 && s.peek? == some '#'
          t := b body 1 t |> b hsh 2 |> b (hsh && gate s) 3
            |> b (hsh && gate s && !L4YAML.Tests.Guards.StartBehindGap.blankOf i s) 4 |> b (hsh && !gate s) 5
            |> b (hsh && s.peekBack? == some '\uFEFF') 6
  return t.toList

/-! **H1 HELD**: `CommentBlank` is false at no state (4).  **H2 HELD**: the gate is closed at `#` behind a body at
some state (5: `"a"#`, `'a'#` and their kin, where the next step refuses).  **H3 HELD**: no byte order mark
behind (6).  Without `more` the gate is open at none of the others' states (3), a vacuous row. -/
#guard hRow true (hashRows ++ extra ++ more) == [164, 95, 6, 6, 0, 0, 0]
#guard hRow false (hashRows ++ extra ++ more) == [91, 53, 19, 10, 0, 9, 0]
#guard hRow false (hashRows ++ extra) == [72, 39, 9, 0, 0, 9, 0]
#guard more.all fun i => (Tests.TraceEnum.traces i).isEmpty

end Tests.AdversarialInstantiation.P1053
