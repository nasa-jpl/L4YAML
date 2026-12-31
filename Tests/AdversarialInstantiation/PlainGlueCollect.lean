module

public import Tests.AdversarialInstantiation.PlainGlueInputs
public meta import Tests.AdversarialInstantiation.PlainGlueInputs
public import Tests.AdversarialInstantiation.PhasePairRowsCollect
public meta import Tests.AdversarialInstantiation.PhaseEndRowsCollect

/-! Item 1050: the rows of `PlainGlueInputs` pinned and put on the runner, chained behind `P1081.collect`.  What a
column says of `AllowedPlain`, `MarkerSide` and `KeyStop` is proved in `PlainGlueRows.lean`.  Measurements, not
proofs. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1050

/-- per column `[asked, false]` at members' plain steps then at non-members', over the 224 distinct inputs -/
def rowAll : Bool := (row all).1 ==
  [[286, 0, 34, 0], [286, 19, 34, 1], [213, 0, 31, 0], [39, 0, 4, 0], [286, 0, 34, 0], [232, 0, 32, 0],
   [90, 0, 17, 0], [232, 90, 32, 17], [42, 0, 4, 0], [213, 0, 31, 0], [213, 0, 31, 0], [213, 0, 31, 0],
   [39, 0, 4, 0], [213, 39, 31, 4]]
#guard rowAll
#guard inputs.map (·.length) == [55, 84, 8, 8, 8, 8, 8, 24, 52] && all.length == 224 && names.length == nCols

/-- the shortest input with a false reading, member then non-member: `AllowedPlain` as stated, and the two columns
that count rather than ask -/
def rowWitness : Bool := (row all).2 ==
  [("", ""), ("!t a", "- &y\n  &x !t a:b"), ("", ""), ("", ""), ("", ""), ("", ""), ("", ""), ("::", "a:\nb"),
   ("", ""), ("", ""), ("", ""), ("", ""), ("", ""), (":a", "a: :b: c")]
#guard rowWitness

/-- the `:` head on the named inputs: `(step, content character, [allowed, no marker, no built key refutes
`KeyStop`, no `:` on the line asks])`.  `:` alone, before a blank, a break, the end or a comment: no plain step,
nothing asked.  Behind a property the key is not allowed. -/
def rowColon : Bool :=
  [":a", "::", ":", ": a", ":a: b", "? :a", "- :a", "a: :b", "[:a]", "{:a: b}", "[\t:a]", "{\t:a: b}", ":\r",
   ":\r\n", ":\n", ": #", ":#", "!t :a", "&x :a", "!t :a: b"].map rd ==
  [[(0, ':', [true, true, true, true])], [(0, ':', [true, true, true, false])], [],
   [(1, 'a', [true, true, true, true])],
   [(0, ':', [true, true, true, false]), (2, 'b', [true, true, true, true])],
   [(1, ':', [true, true, true, true])], [(1, ':', [true, true, true, true])],
   [(0, 'a', [true, true, true, false]), (2, ':', [true, true, true, true])],
   [(1, ':', [true, true, true, true])],
   [(1, ':', [true, true, true, false]), (3, 'b', [true, true, true, true])],
   [(1, ':', [true, true, true, true])],
   [(1, ':', [true, true, true, false]), (3, 'b', [true, true, true, true])],
   [], [], [], [], [(0, ':', [true, true, true, true])],
   [(1, ':', [false, true, true, true])], [(1, ':', [false, true, true, true])],
   [(1, ':', [false, true, true, false]), (3, 'b', [true, true, true, true])]]
#guard rowColon

/-- the standing families one by one, `(input, rd)` summarized as `[plain steps, not allowed, marker, refuted]` -/
def tot (l : List String) : List Nat :=
  let r := l.flatMap rd
  [r.length, (r.filter fun x => !x.2.2[0]!).length, (r.filter fun x => !x.2.2[1]!).length,
   (r.filter fun x => !x.2.2[2]!).length]
def rowFamilies : Bool := inputs.map tot ==
  [[75, 3, 0, 0], [134, 9, 0, 0], [6, 0, 0, 0], [8, 8, 0, 0], [10, 0, 0, 0], [7, 0, 0, 0], [8, 0, 0, 0], [32, 0, 0, 0],
   [76, 1, 0, 0]]
#guard rowFamilies

/-- the restated `AllowedPlain` (bare walk) and the supplier `content_allowed_hd`, with their controls: behind a
property (`!t a`, `&x a`, `!t :a`) the step is not bare, neither is asked, and no key is allowed (NEGATIVE: the
restatement does not cover them); the head `:` in front of CR, CRLF, the end of input, a break -/
def rowRestated : Bool :=
  ["!t a", "&x a", "!t :a", ":a", ":a\r", ":a\r\nb", ":a\n", "::", ":a: b", "- :a", "a: :b", ":\r", ":\r\n", ":"].map rs ==
  [[(1, 'a', [false, false, true, true, true])], [(1, 'a', [false, false, true, true, true])],
   [(1, ':', [false, false, true, true, true])], [(0, ':', [true, true, true, true, true])],
   [(0, ':', [true, true, true, true, true])], [(0, ':', [true, true, true, true, true])],
   [(0, ':', [true, true, true, true, true])], [(0, ':', [true, true, true, true, true])],
   [(0, ':', [true, true, true, true, true]), (2, 'b', [true, true, true, true, true])],
   [(1, ':', [true, true, true, true, true])],
   [(0, 'a', [true, true, true, true, true]), (2, ':', [true, true, true, true, true])], [], [], []]
#guard rowRestated
/-- over the 224 inputs: `[plain steps, bare, bare with a key allowed, bare with the supplier's three premises, bare
at the head `:`, the same with a key allowed, not bare, not bare with no key allowed]` -/
def rowRestatedAll : Bool :=
  (let r := all.flatMap rs
   let n (f : List Bool → Bool) := (r.filter fun x => f x.2.2).length
   let col (c : Char) (f : List Bool → Bool) := (r.filter fun x => x.2.1 == c && f x.2.2).length
   [r.length, n (·[0]!), n fun b => b[0]! && b[1]!, n fun b => b[0]! && b[2]! && b[3]! && b[4]!,
    col ':' (·[0]!), col ':' fun b => b[0]! && b[1]!, n (!·[0]!), n fun b => !b[0]! && !b[1]!]) == [320, 244, 244, 244, 43, 43, 76, 20]
#guard rowRestatedAll

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1081.collect
  let state ← IO.mkRef ({ category := "P1050" } : Tests.TestCollector)
  check state "P1050 A 320 plain steps over 224 inputs: `AllowedPlain` as stated false at 20, restated bare false at 0 of 244; `MarkerSide` false at 0; `KeyStop` refuted at 0 of 264, 107 with a key built" rowAll
  check state "P1050 W `AllowedPlain` as stated is false at `!t a`; no other statement has a witness" rowWitness
  check state "P1050 C the `:` head, 20 named inputs: allowed wherever bare, no marker, no key refutes `KeyStop`; no plain step at `:` alone" rowColon
  check state "P1050 F the nine families: plain steps, not allowed, marker, refuted" rowFamilies
  check state "P1050 R the restated `AllowedPlain` and `content_allowed_hd`, 14 named inputs: behind a property not asked and no key allowed; the head `:` before CR, CRLF, the end: asked, allowed" rowRestated
  check state "P1050 S the same over 224 inputs: 244 bare plain steps, a key allowed and the supplier's premises at 244, 43 at the head `:`; 76 not bare, 20 of them with no key allowed" rowRestatedAll
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1050
