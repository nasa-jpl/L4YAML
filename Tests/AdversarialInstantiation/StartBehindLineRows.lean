module

public import Tests.AdversarialInstantiation.StartBehindColonRows
public meta import Tests.AdversarialInstantiation.StartBehindColonRows
public import Tests.Guards.Proofs.StartBehindLine

/-!
# Item 1052 — rows for the line behind a scalar or an alias

Rows read before the proofs of `Tests/Guards/Proofs/StartBehindLine.lean`.  Membership is
`Tests.TraceEnum.traces`, a search over the grammar's mirror not proved against `TraceOf`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1052
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (adOf)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1040

/-- Item 1051's rows, and every kind of body with a step behind it on its line and on a later one: aliases defined
and not, block scalars at the end of input, a non-printable character or a byte order mark behind a body. -/
def lineRows : List String := P1051.colonRows ++ ["*a b", "\"a\" b", "'a' b", "\"a\" \"b\"", "\"a\" &x b", "a: *b c", "- *a *b",
  "\"a\"\tb", "\"a\" |", "? \"a\" b", "&x a\n- *x b", "a: |\n b\nc: d", "a: \"b\n c\"\nd: e", "a: 'b\n\n c'\nd: e", "- a\n- b",
  "a\n---\nb", "- |\n a\n- b", "- >\n a\n\n- *x", "a: b\nc: d", "- \"a\"\n- 'b'\n- !t c\n- &x d\n- *x", "a: \"b\" # c\nd: e",
  "\"a\n b\" c", "'a\n b' c", "- \"a\n b\"\n- c", "a: b\n !t c", "a: *x\n&y b: c", "- |\n a\nb", "- |\n a\n b", "- |-\n a\n\"b\"",
  "a:\n  b\n  c: d", "\"a\"\n\"b\"", "*a\n*b", "a: \"b\"\n\"c\": d", "a: |\n b\n\"c\": d", "- >\n a\n- |\n b",
  "- &a x\n- *a b", "&a x: *a b", "- &a x\n- *a \"b\"", "- &a x\n- *a *a", "- &a x\n- *a &b c", "- &a x\n- *a !t c",
  "- &a x\n- *a |\n  c", "&a x: *a\n*a : c", "- &a x\n- *a\n- *a", "&a x: *a\ny: *a", "- &a x\n- *a\n  b", "&a a: b\n*a : c",
  "&a a: b\n*a b: c", "&a a: b\n? *a c", "\"a\" \u0001", "a: \"b\" \uFEFFc", "- |\n a\n\u0001", "a\u0001b", "a \uFEFFb", "a: |",
  "a: |\n", "a: >-", "- |\n\n", "a\n...\nb", "a # c\nb", "a: b # c\n\"d\""]

def stop (q : ScannerState) : Bool := match q.peek? with
  | none => true
  | some c => c == ':' || c == '#' || isLineBreakBool c || !isPrintableBool c || c == '\uFEFF'

/-- states with a body last outside flow: 0 states; 1 G false; 2 later line; 3 stop holds; 4 stop char nonprintable/BOM;
content steps there: 5 steps; 6 with p.line = s.line; 7 of those c nonprintable or BOM; 8 of those c = ':' -/
def gRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 9 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, _) in (steps i).1 do
        if let some v := s.tokens.toList.getLast? then
          if v.val.isNodeBody && s.flowLevel == 0 then
            let b (x : Bool) (k : Nat) (t : Array Nat) := t.modify k (· + x.toNat)
            let q := skipWhitespace s
            let later := decide (v.pos.line < s.line)
            let np := match q.peek? with | some c => !isPrintableBool c || c == '\uFEFF' | none => false
            t := b true 0 t |> b (!later && !stop q) 1 |> b later 2 |> b (stop q) 3 |> b np 4
            if let some a := armOf s then
              if L4YAML.Tests.Guards.OwedStart.content.contains a then
                if let .ok (some (p, c)) := scanNextToken_preprocess s then
                  let same := p.line == s.line
                  t := b true 5 t |> b same 6 |> b (same && (!isPrintableBool c || c == '\uFEFF')) 7 |> b (same && c == ':') 8
  return t.toList

/-! **X1, X3 HELD**: `G` is false at no state with a body last outside flow (1); a content step there stays on the
state's line (6) only behind a block scalar, never at a non-printable character or a byte order mark (7), never
at `:` (8). -/
#guard gRow true lineRows == [73, 0, 9, 67, 22, 14, 3, 0, 0]
#guard gRow false lineRows == [29, 0, 2, 27, 12, 6, 2, 0, 0]

/-! The axiom profile of item 1052's lemma: the standard three and four `native_decide` sites of the library
(kept here, not in the proof file, which holds to 500 lines). -/
/-- info: 'L4YAML.Tests.Guards.StartBehindLine.behind_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_2,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_3,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_1,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_2] -/
#guard_msgs in
#print axioms L4YAML.Tests.Guards.StartBehindLine.behind_body

end Tests.AdversarialInstantiation.P1052
