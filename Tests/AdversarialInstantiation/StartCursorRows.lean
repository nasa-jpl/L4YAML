module

public import Tests.AdversarialInstantiation.StartBehindLineRows
public meta import Tests.AdversarialInstantiation.StartBehindLineRows

/-!
# Item 1055 — rows for the replayed column of a line's start

Rows read before the proofs of `Tests/Guards/Proofs/StartCursor.lean`.  Membership is
`Tests.TraceEnum.traces`, a search over the grammar's mirror not proved against `TraceOf`.
-/

@[expose] public section

open Tests.AdversarialInstantiation.P1040 L4YAML L4YAML.Scanner L4YAML.Tests.Guards.OwedStatement
open Tests.AdversarialInstantiation.P930 (steps)
open L4YAML.Tests.Guards.PositionalStepFacts (cursorOf)

namespace Tests.AdversarialInstantiation.P1055

/-- Item 1052's rows, and multi-byte characters ahead of the blank run, a tab in the run, a byte order mark in
front, `\r\n` and a lone `\r`. -/
def colRows : List String := P1052.lineRows ++ ["é: \"é\" x", "é: b", "\"é\"\n  x", "- \"é\"\n- x", "é\n \t x", "\"é\"\n\t x",
  "é: é\n  é: é", "- é\n\t- é", "\uFEFFa: b\n  c", "\uFEFF  a", "\uFEFF\ta", "\uFEFF\"é\" x", "\uFEFFé: \"é\"\n \tx",
  "a\r\n  b", "\"é\"\r\n \tb", "a: \"é\"\r\nb: c", "- \"é\"\r\n- \t\"é\"", "a\r  b", "\"a\"\r\n\r\n  b", "é: |\r\n é\r\n\tb",
  "\"日本\" x", "\"日本\"\n \t x", "日: 本\n  語: x", "\"a\"  \"b\"", "\"é\" \t\"b\"", "- \"é\" # é\n  \tx", "\"é\"\n# é\n \tx",
  "\uFEFF\"é\"\n\uFEFFx", "a: \"é\"\n...\n \tb", "\"😀\" x", "\"😀\"\n\t\tx"]

/-- The `n` bytes in front of byte `off` are blanks. -/
def blanksBack (i : String) (off n : Nat) : Bool :=
  (List.range n).all fun j => let b := i.toUTF8.get! (off - 1 - j); b == 32 || b == 9

/-- every state whose preprocessing lands on a character: 0 states; 1 only blanks between `offset - col` and the
landing, none of them in front of the state; 2 of those, replayed column of `offset - col` not 0; 3 the others;
4 of those, replayed column not 0 -/
def cRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 5 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, _) in (steps i).1 do
        if let .ok (some (p, _)) := scanNextToken_preprocess s then
          let b (x : Bool) (k : Nat) (t : Array Nat) := t.modify k (· + x.toNat)
          let w := decide (s.offset + p.col ≤ p.offset) && blanksBack i p.offset p.col
          let z := (cursorOf i (p.offset - p.col)).2 != 0
          t := b true 0 t |> b w 1 |> b (w && z) 2 |> b (!w) 3 |> b (!w && z) 4
  return t.toList

/-! **C1 HELD**: where only blanks stand between `offset - col` and the landing, the replayed column is 0 at
every state (2).  **C2 HELD**: elsewhere it is not always 0 (4), so the fact needs the blanks. -/
#guard cRow true colRows == [296, 118, 0, 178, 2]
#guard cRow false colRows == [135, 74, 0, 61, 8]

/-- The refutation of the fact as first stated (for every landing): `é: "é" x`, the state at `:` — offset 2,
landing offset 2, column 1, and byte 1 replays to column 1.  The input is no member; membership is no premise. -/
def refuted : List (Nat × Nat × Nat × Nat) := Id.run do
  let i := "é: \"é\" x"
  let mut o := []
  for (s, _) in (steps i).1 do
    if let .ok (some (p, _)) := scanNextToken_preprocess s then
      o := o ++ [(s.offset, p.offset, p.col, (cursorOf i (p.offset - p.col)).2)]
  return o

#guard refuted == [(0, 0, 0, 0), (2, 2, 1, 1)]
#guard (Tests.TraceEnum.traces "é: \"é\" x").isEmpty

end Tests.AdversarialInstantiation.P1055
