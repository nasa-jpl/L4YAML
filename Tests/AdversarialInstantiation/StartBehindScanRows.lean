module

public import Tests.AdversarialInstantiation.StartBehindRows
public meta import Tests.AdversarialInstantiation.StartBehindRows

/-!
# Item 1042 — rows for the scanner's refusals in `StartBehindNode`

Rows only, read before the proofs of `Tests/Guards/Proofs/StartBehindScan.lean`.  Membership is
`Tests.TraceEnum.traces`, a search over the grammar's mirror not proved against `TraceOf`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1042
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1040

/-- Directives, `:` in every place a plain scalar may start, flow indicators behind a node, dedents. -/
def scanRows : List String := ["%YAML 1.2\n---\na", "%FOO bar\n---\na", "%FOO bar\na", "%YAML 1.2\na: b",
  "%TAG !e! tag:e,2000:\n--- !e!x a", "a: b\n...\n%YAML 1.2\n---\nc", "a: b\n...\nc", "[a: b]", "[a, :b]", "[:b]",
  "{a: :b}", "[\"a\":b]", "{\"a\":b}", "[a,:]", "a: :", ":", ": a", ":a", "- :a", "a: ,b", "- ]a", "- }a", "a: b: c",
  "[a ,b]", "[ :a]", "{:}", "{: a}", "[\"a\" :b]", "? :a", "a:\n :b", "\"a\":b", "'a':b", "[a]:b", "a: [b]\n:c: d",
  "a: 'b'\n:c: d\n", "[a\n:b]", "{a\n:b}", "- a\n- b\nc", "a:\n  - b\nc: d"]

/-- Over the states of the scans of members (`mem`) or of the others: 0 states; the last token is 1 a placeholder,
2 a block start or block end, 3 the stream's start and not alone, 4 the stream's end, 5 a directive.  Over the
steps of a content arm: 6 steps; 7 a plain scalar at `:`; 8 of those, `isValueCandidate` in front; 9 the character
is a blank, a break or `#`; 10 the last token in front is the stream's end, a directive or a placeholder; 11 the
character is `,` `]` or `}` inside flow; 12 the same outside flow; 13 a plain scalar at `:` inside flow. -/
def scanRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 14 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, _) in (steps i).1 do
        let v := s.tokens.toList.getLast?.map (·.val)
        let b (x : Bool) (k : Nat) (t : Array Nat) := t.modify k (· + x.toNat)
        let dir := match v with | some (.versionDirective ..) | some (.tagDirective ..) => true | _ => false
        let ph := v == some .placeholder
        let bl := v == some .blockEnd || v == some .blockSequenceStart || v == some .blockMappingStart
        t := b true 0 t |> b ph 1 |> b bl 2 |> b (v == some .streamStart && s.tokens.size != 1) 3
          |> b (v == some .streamEnd) 4 |> b dir 5
        if let some a := armOf s then
          if L4YAML.Tests.Guards.OwedStart.content.contains a then
            if let .ok (some (p, c)) := scanNextToken_preprocess s then
              let pc := a == .plain && c == ':'
              let vc := pc && isValueCandidate (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf p)
              let ws := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '#'
              let fc := c == ',' || c == ']' || c == '}'
              t := b true 6 t |> b pc 7 |> b vc 8 |> b ws 9 |> b (v == some .streamEnd || dir || ph) 10
                |> b (fc && s.flowLevel != 0) 11 |> b (fc && s.flowLevel == 0) 12 |> b (pc && s.flowLevel != 0) 13
  return t.toList

/-! **V1, V2, V4 HELD; V5 REFUTED**: at 48 member and 10 other content steps, no plain scalar at `:` is a value
candidate, no character is a blank, a break or `#`, none is `,` `]` or `}` in or out of flow, and none stands
behind the stream's end, a directive or a placeholder.  **V3 HELD**: a placeholder is last at one state; no block
start, block end or second stream start is. -/
#guard scanRow true scanRows == [113, 1, 0, 0, 0, 3, 48, 10, 0, 0, 0, 0, 0, 4]
#guard scanRow false scanRows == [21, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0]

end Tests.AdversarialInstantiation.P1042
