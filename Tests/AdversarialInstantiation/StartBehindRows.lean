module

public import Tests.AdversarialInstantiation.OwedStartPrice
public meta import Tests.AdversarialInstantiation.OwedStartPrice

/-!
# Item 1041 — rows for the front of `StartBehindNode`

Rows only, read before the proofs of `Tests/Guards/Proofs/StartBehindNode.lean`.  The instruments are item 1040's
(`P1040.skelRow`, `P1040.behindAt`); membership is `Tests.TraceEnum.traces`, a search over the grammar's mirror not
proved against `TraceOf`, and the parser's verdict is `TokenParser.parseYaml`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1041
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1040 (behindAt skelRow behindMembers closeMembers)

/-- The states with `StartBehindNode`'s two hypotheses whose last token is `]` or `}`: 0 states; 1 the saved key
is live (`keyOk`); 2 inside flow; 3 the cursor is not one byte behind the closer (`behind_closer`'s `ho` false). -/
def keyRow (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 4 0
  for i in rows do
    for x in (steps i).1 do
      let s := x.1
      if behindAt s && (s.tokens.toList.getLast?.map fun (v : Positioned YamlToken) =>
          v.val == .flowSequenceEnd || v.val == .flowMappingEnd).getD false then
        let o := s.tokens.toList.getLast?.map fun (v : Positioned YamlToken) => v.pos.offset + 1
        t := (((t.modify 0 (· + 1)).modify 1 (· + (keyOk s).toNat)).modify 2 (· + (s.flowLevel != 0).toNat)).modify 3
          (· + (o != some s.offset).toNat)
  return t.toList

/-- members with a plain scalar that starts at `:` behind a finished node, on a later line -/
def colonMembers : List String := ["a: [b]\n:c: d\n", "a: \"b\"\n:c: d\n", ":c: d\n"]
/-- non-members: a `#` or a `:` directly behind a finished node, and a `:`-plain that is no key -/
def colonOthers : List String := ["[a]#b", "a: [b]#c\n", "[a] :b", "a: [b] :c\n", "\"a\"#b", "a: [b]\n:c\n", "- [a]\n:b"]
/-- item 1040's non-members at which the start twin is false behind `]` (item 943's four and a blank) -/
def seqEndFive : List String := ["&x a: []:", "&x a: []: ", "&x a: [a]:", "- \n[]", "k: \n[]"]

def isMember (i : String) : Bool := !(Tests.TraceEnum.traces i).isEmpty && (L4YAML.TokenParser.parseYaml i).isOk
def isRefused (i : String) : Bool := (Tests.TraceEnum.traces i).isEmpty && !(L4YAML.TokenParser.parseYaml i).isOk

/-! **P2 HELD**: behind a closer the saved key is live at every state (11 of 11, 2 inside flow), so S1 is not a
copy of `start_behind_indicator`; the cursor is one byte behind the closer at all 11. -/
#guard keyRow (behindMembers ++ closeMembers ++ colonMembers) == [11, 11, 2, 0]

/-! **Why `CP` cannot refute the key's `:`**: three members take a plain scalar at `:`, one of them behind a
closer; the five statements of item 1040's split are false at none of the two steps. -/
#guard colonMembers.all isMember && colonOthers.all isRefused
#guard (skelRow true colonMembers).getLast? == some [2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]
/-! off the language the start twin is false behind the closer at both `:`-plain steps -/
#guard (skelRow false colonOthers).getLast? == some [2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0]

/-! **Second reading of item 1040's `seqEnd` witnesses**: no trace by the enumerator and refused by the parser,
each.  They fail the leaf's premise `∃ ev, TraceOf i ev` by instrument only: neither reading is a `Prop`. -/
#guard seqEndFive.all isRefused

end Tests.AdversarialInstantiation.P1041
