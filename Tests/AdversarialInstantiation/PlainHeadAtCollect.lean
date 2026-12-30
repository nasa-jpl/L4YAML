module

public import Tests.AdversarialInstantiation.PlainPieceCollect
public meta import Tests.AdversarialInstantiation.PlainPieceCollect

/-! Item 1029: `P1023H.PlainHeadAt` and `P1023H.MarkerFreeAt` read before their proofs, on the twins `armB`, `hdB`,
`markB` (tied both ways by `P1023T.arm_iff`, `hd_iff`, `mark_iff`), at every state of the scan, the last included.
A row says how many states the plain arm takes; where it takes none, nothing is asked.  Measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1029
open Tests.AdversarialInstantiation.P1023 (ats)
open Tests.AdversarialInstantiation.P1021 (pairs)
open Tests.AdversarialInstantiation.P1022 (members others none_)


/-- at the left margin, no property -/
def bare : List String := ["...", "---", "--- a", ".a", " ...", "-a", ":a", "?a"]
/-- the same behind a property -/
def prop : List String := ["!t ...", "&a ---", "!t --- a", "&a .a", "!t  ...", "&a -a", "!t :a", "&a ?a"]
/-- the same at a non-zero column -/
def cols : List String := ["- ...", "  ---", "- --- a", "a: .a", "-  ...", "- -a", "a: :a", "- ?a"]
/-- inside flow -/
def flows : List String := ["[-a]", "[:a]", "[?a]", "[...]", "[\n...\n]", "[\n--- a]", "[.a]", "{a: -b}"]
/-- rejected inputs with a plain or a marker in them -/
def rejected : List String := ["- a\nb", "a\n- b", "a: b: c", "[\n---\n]", "... a\n%", "-a: [", "a\n\t- b", "?a: 'b"]

/-- per input, per context of `P1023H.ctxNames` with a state: `(context, [states the plain arm takes, `PlainHead`
false there, a document marker there, of them last states])`; `[]` is an input where the arm takes no state -/
def rd (is : List String) : List (List (Nat × List Nat)) :=
  is.map fun i => (ats [i]).filterMap fun (k, r) =>
    if r.getD 0 0 == 0 then none else some (k, [r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 6 0])
/-- over a list: `[inputs, inputs where the arm takes a state, states it takes, `PlainHead` false, marker, last states]` -/
def tot (is : List String) : List Nat :=
  let x := (rd is).flatten.foldl (fun a (_, r) => List.zipWith (· + ·) a r) [0, 0, 0, 0]
  [is.length, ((rd is).filter (!·.isEmpty)).length] ++ x

def one (k : Nat) : List (Nat × List Nat) := [(k, [1, 0, 0, 0])]
def two (k : Nat) : List (Nat × List Nat) := [(k, [2, 0, 0, 0])]

/-- at the margin: `...` and `---` are the structural dispatcher's and the plain arm takes no state, so nothing is
asked; at `--- a` (behind the marker), `.a`, ` ...`, `-a`, `:a`, `?a` one state each, `PlainHead` true, no marker -/
def rowBare : Bool := rd bare == [[], [], one 0, one 0, one 0, one 0, one 0, one 0]
#guard rowBare
/-- behind a property: one state each, the marker's characters at a non-zero column included -/
def rowProp : Bool := rd prop == List.replicate 8 (one 1)
#guard rowProp
/-- at a non-zero column: one state each, two at `a: .a` and `a: :a` -/
def rowCols : Bool := rd cols == [one 0, one 0, one 0, two 0, one 0, one 0, two 0, one 0]
#guard rowCols
/-- inside flow: one state each at `[-a]`, `[:a]`, `[?a]`, `[...]`, `[.a]`, two at `{a: -b}`; a marker at the margin
inside flow is rejected by the structural dispatcher and nothing is asked -/
def rowFlow : Bool := rd flows == [one 2, one 2, one 2, one 2, [], [], one 2, two 2]
#guard rowFlow
/-- rejected inputs: 8 states over 6 of them; none at `[⏎---⏎]` and `... a⏎%` -/
def rowRejected : Bool := rd rejected == [two 3, one 0, two 3, [], [], one 3, one 0, one 3]
#guard rowRejected
/-- the four pairs: none at `:`, one at each of the other seven -/
def rowPairs : Bool := rd pairs == [[]] ++ List.replicate 7 (one 0)
#guard rowPairs
/-- `[inputs, inputs with a state of the plain arm, states, `PlainHead` false, marker, last states]`: the five lists
above, the pairs, item 1022's members, non-members and inputs with no step, item 1023's flow inputs and extras.
`PlainHead` false at 0 and a marker at 0 of 101 states; the arm takes no last state -/
def rowTotals : Bool := [bare, prop, cols, flows, rejected, pairs, members, others, none_, P1023.flows, P1023.extras].map tot ==
  [[8, 6, 6, 0, 0, 0], [8, 8, 8, 0, 0, 0], [8, 8, 10, 0, 0, 0], [8, 6, 7, 0, 0, 0], [8, 6, 8, 0, 0, 0],
   [8, 7, 7, 0, 0, 0], [16, 16, 26, 0, 0, 0], [9, 8, 11, 0, 0, 0], [4, 0, 0, 0, 0, 0], [5, 5, 10, 0, 0, 0],
   [8, 7, 8, 0, 0, 0]]
#guard rowTotals

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1023.collect
  let state ← IO.mkRef ({ category := "P1029" } : Tests.TestCollector)
  check state "P1029 B the margin: no state of the plain arm at `...` and `---` (nothing asked); one at `--- a` `.a` ` ...` `-a` `:a` `?a`, `PlainHead` true, no marker" rowBare
  check state "P1029 P the same behind a property: 8 states, `PlainHead` false at 0, a marker at 0" rowProp
  check state "P1029 C the same at a non-zero column: 10 states, `PlainHead` false at 0, a marker at 0" rowCols
  check state "P1029 F inside flow: 7 states, `PlainHead` false at 0; a marker at the margin inside flow: no state (nothing asked)" rowFlow
  check state "P1029 R rejected inputs: 8 states over 6, `PlainHead` false at 0, a marker at 0" rowRejected
  check state "P1029 Q the four pairs: no state at `:`, one at each of the other seven" rowPairs
  check state "P1029 T 101 states of the plain arm over 90 inputs, the empty one included: `PlainHead` false at 0, a marker at 0, no last state" rowTotals
  return { r with tests := r.tests ++ (← Tests.finish state) }
end Tests.AdversarialInstantiation.P1029
