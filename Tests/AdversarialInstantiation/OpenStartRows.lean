module

public import Tests.AdversarialInstantiation.OpensFrameRows
public meta import Tests.AdversarialInstantiation.OpensFrameRows

/-!
# Item 1072 — rows for the opener's start

Rows only, on every opener step.  The start of the collection an opener opens is `rewind` off the state closed
once behind it.  By the last token in front: a property (the start the state in front owed), an indicator of a
width (the state in front), the rest (the open premise `OpenRest`).  The sweeps are read by
`lake -d suite exe startrestsweep openstart POP`.
-/

@[expose] public section

open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.PositionalStepFacts (PT)

namespace Tests.AdversarialInstantiation.P1072
open P1040 (closeMembers closeOthers behindMembers behindOthers closeTop)
open P930 (steps)
open P1061 (cls)

def sig (r : Option ScannerState) : Option (Nat × Nat) := r.map fun r => (r.tokens.size, r.offset)

/-- The closed state stands over the state in front as a content step's does: target, flow, a node pending. -/
def overB (s x : ScannerState) : Bool :=
  target x == ((realToks s).dropWhile (·.val.isNodeProperty)).length && x.flowLevel == s.flowLevel &&
    x.flowStack == s.flowStack && target x != (realToks x).length

/-- opener steps; `overB` false; a property in front, its start not the one owed in front; an indicator in front,
its start not the state in front; the rest; the cursor twin false at the start.  `mem`: members or the others;
`own`: only from a state on `Owed`'s twin. -/
def openRow (mem own : Bool) (rows : List String) : List Nat := Id.run do
  let mut n := Array.replicate 8 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, s') in (steps i).1 do
        if cls s == some 0 && (!own || P868B.owedB i s) then
          let x := closeTop s'
          let st := rewind i x
          n := (n.modify 0 (· + 1)).modify 1 (· + (!overB s x).toNat)
          n := n.modify 7 (· + (!(st.map (P868B.cursorB i ·)).getD false).toNat)
          let last := s.tokens.toList.getLast?
          if ((realToks s).head?.map (·.val.isNodeProperty)).getD false then
            n := (n.modify 2 (· + 1)).modify 3 (· + (sig st != sig (rewind i s)).toNat)
          else if (last.bind fun v => L4YAML.Tests.Guards.OwedStart.indicator v.val).isSome then
            n := (n.modify 4 (· + 1)).modify 5 (· + (sig st != some (s.tokens.size, s.offset)).toNat)
          else n := n.modify 6 (· + 1)
  return n.toList

def openMembers : List String :=
  ["k: v\n[a]: w\n", "k: v\n{a: b}: w\n", "- [a, [b, {c: d}], e]\n", "# c\n\n[a]\n", "--- [a]\n...\n--- {b: c}\n",
   "é: [a, é]\n", "a:\t[b]\n", "? [a\n  ,b]\n: c\n", "a: [b]\r\nc: {d: e}\r\n", "&x\n[a]\n", "[]\n", "{}\n",
   "[&x a, !t [b], *x]\n", "k: 'v'\n# c\n\n[a]: w\n", "{a: [b], ? c : {d: e}}\n", "[a: b, {c}, [d]: e]\n",
   "a: [b]\n[c]: d\n", "\uFEFF# c\n[a]\n", "- - [a]\n  - {b: c}\n", "[[[[a]]]]\n", "k: *x\n[a]: w\n", "k: |\n v\n[a]: w\n",
   "k: v\n!t [a]: w\n", "a\n[b]\n", "&x !t\n  [a]\n", "- &x [a]\n", "[ &x [a] ]\n"]
def openOthers : List String :=
  ["[a]\n[b]\n", "\"a\" [b]\n", "- a\n[b]\n", "[a] [b]\n", "k: v\n [a]: w\n", "[a\n", "{a: [b}\n",
   "&x &y [a]\n", "k: [a]\n[b]\n", "*x [a]\n", "k:\n[a]\n: w\n", "k: v\n  \n[\na\n]: w\n"]

def directed : List String := closeMembers ++ behindMembers ++ openMembers ++ closeOthers ++ behindOthers ++ openOthers

#guard (openMembers.all fun i => !(Tests.TraceEnum.traces i).isEmpty) && openOthers.all fun i => (Tests.TraceEnum.traces i).isEmpty

/-! **O HELD** (predicted before the reading: `overB` false at 0 and both starts as stated at every opener step of
every input, the three classes reached, the cursor twin false at 0 from a state on `Owed`'s twin).  Members: 61
opener steps, 11 behind a property, 33 behind an indicator, 17 the rest, every one from a state on the twin.  The
others: 21 opener steps, none from a state on the twin, and the cursor twin false at all 21 (the control). -/
#guard openRow true false directed == [61, 0, 11, 0, 33, 0, 17, 0]
#guard openRow true true directed == [61, 0, 11, 0, 33, 0, 17, 0]
#guard openRow false false directed == [21, 0, 0, 0, 9, 0, 12, 21]
#guard openRow false true directed == [0, 0, 0, 0, 0, 0, 0, 0]

end Tests.AdversarialInstantiation.P1072
