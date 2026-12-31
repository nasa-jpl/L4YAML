module

public import Tests.AdversarialInstantiation.StartBehindGapRows
public meta import Tests.AdversarialInstantiation.StartBehindGapRows

/-!
# Item 1056 — rows for what stands behind the cursor behind a scalar or an alias

Read over every state of a scan, the last one included.  Membership is `Tests.TraceEnum.traces`, a search not
proved against `TraceOf`.
-/

@[expose] public section

open Tests.AdversarialInstantiation.P1040 L4YAML L4YAML.Scanner L4YAML.Tests.Guards.OwedStatement
open L4YAML.CharPredicates

namespace Tests.AdversarialInstantiation.P1056
open P1053 (hashRows extra more start walkS)

/-- A byte order mark behind the cursor off column 0: at the end of a block scalar's header comment at the end
of input, on a directive line, and inside and behind each kind of body. -/
def bomRows : List String := ["| #\uFEFF", "| #a\uFEFF", " | #\uFEFF", "a: | #\uFEFF", "- > #\uFEFF", "%\uFEFF", "%a\uFEFF", "%\uFEFF\n---\na",
  "%YAML 1.2\uFEFF\n---\na", "a \uFEFF#c", "a\uFEFF #c", "a: b\uFEFF\t#c", "- a\uFEFF\n- b #c", "\"a\"\uFEFF #c", "'a' \uFEFF#c",
  "- &a x\n- *a\uFEFF#c", "- &a x\n- *a \uFEFF#c", "- &a x\n- *a\uFEFF #c", "a: |\uFEFF#c\n d", "a: | \uFEFF#c\n d", "a: |\n b\uFEFF\nc: d #e",
  "a: \"b\uFEFF\"\n", "a\uFEFFb #c", "a: b\n\uFEFFc: d #e", "# c\uFEFF\na #b"]

/-- every state of a scan: 0 states; 1 a byte order mark behind off column 0; 2 a scalar or an alias last
outside flow; 3 of those at `#` off column 0; 4 of those with the mark behind; 5 of (2) off column 0 with the
mark behind; 6 a quoted scalar last; 7 of those, its quote not behind; 8 a plain scalar last; 9 of those off
column 0 with the mark behind; 10 an alias last; 11 of those with the mark behind -/
def gRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 12 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for s in walkS (start i) (4 * i.utf8ByteSize + 8) do
        let b (x : Bool) (k : Nat) (t : Array Nat) := t.modify k (· + x.toNat)
        let bom := s.peekBack? == some '\uFEFF'
        let pos := s.col != 0
        let hash := s.peek? == some '#'
        t := b true 0 t |> b (bom && pos) 1
        if let some v := s.tokens.toList.getLast? then
          let body := v.val.isNodeBody && s.flowLevel == 0
          t := b body 2 t |> b (body && pos && hash) 3 |> b (body && pos && hash && bom) 4 |> b (body && pos && bom) 5
          match v.val with
          | .scalar _ .doubleQuoted => t := b true 6 t |> b (s.peekBack? != some '"') 7
          | .scalar _ .singleQuoted => t := b true 6 t |> b (s.peekBack? != some '\'') 7
          | .scalar _ .plain => t := b true 8 t |> b (pos && bom) 9
          | .alias _ => t := b true 10 t |> b bom 11
          | _ => pure ()
  return t.toList
/-! **B1 HELD**: a byte order mark behind off column 0 exists (1), so "no state off column 0 has the mark
behind" is false.  **B2 HELD**: never at `#` behind a body (4), never behind a quoted scalar's quote (7), a plain
scalar (9) or an alias (11).  No alias is last at a state of the others (10): that row is vacuous there. -/
#guard gRow true (hashRows ++ extra ++ more ++ bomRows) == [179, 6, 105, 7, 0, 5, 18, 0, 71, 0, 7, 0]
#guard gRow false (hashRows ++ extra ++ more ++ bomRows) == [123, 2, 68, 19, 0, 0, 10, 0, 60, 0, 0, 0]
/-! The two witnesses: a member, a block scalar at the end of input whose header comment ends in the mark; and
no member, a directive line. -/
#guard gRow true ["| #\uFEFF"] == [1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]
#guard gRow false ["%\uFEFF"] == [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end Tests.AdversarialInstantiation.P1056
