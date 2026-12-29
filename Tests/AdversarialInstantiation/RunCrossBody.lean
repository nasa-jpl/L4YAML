module

public import Tests.AdversarialInstantiation.ContentRestSkeleton
public meta import Tests.AdversarialInstantiation.ContentRestSkeleton
public import Tests.TraceEnum
public meta import Tests.TraceEnum

/-!
# Item 922: the scanner against the grammar's mirror behind a run that crossed a line

A scanner defect FIXED by item 924, pinned at scanner = mirror: a body at an open level's column behind a
property run that crossed a line (`a: &x⏎  !t⏎b`) is refused, and the mirror (`Tests.TraceEnum`) has no
well-formed trace.  The mirror is a search over a hand-written copy of the grammar, not a proof of either
membership.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P922
open L4YAML L4YAML.Scanner

/-- Well-formed traces the mirror finds. -/
def held (r : String) : Nat := ((Tests.TraceEnum.traces r).filter Tests.TraceEnum.wf).length

/-- 0 accepts × holds, 1 accepts × NOT (the defect item 924 fixed), 2 refuses × holds (the converse), 3 refuses × NOT. -/
def cell (r : String) : Nat := (if P869.cls r == 0 then 0 else 2) + (if held r == 0 then 1 else 0)

def tally (rs : List String) : List Nat :=
  (rs.map cell).foldl (fun a k => a.mapIdx fun i x => if i == k then x + 1 else x) [0, 0, 0, 0]

/-- The table item 920 ruled on: (input, parses, well-formed traces). -/
def table : List (String × Bool × Nat) :=
  [("a: &x\n  !t\nb", false, 0), ("- &x\n  !t\nb", false, 0), ("a: &x\n  !t\n'b'", false, 0),
   ("a: &x\n  !t\nb: c", true, 1), ("a: &x\n  !t\n*x : c", true, 1), ("a: &x\n  !t\n&y b: c", true, 1),
   ("? &x\n  !t\nb: c", true, 1), ("a: &x !t\nb", false, 0), ("a: &x\nb", false, 0), ("a: c\nb", false, 0),
   ("a: &x\n  !t\n[b]", false, 0), ("a: &x\n  !t\n*x", false, 0), ("a: &x\n  !t\n  b", true, 1),
   ("- &x\n  !t\nb: c", false, 0), ("a: &x\n  !t\n  *x : c", true, 1)]

#guard table.all fun (r, a, n) => (P869.cls r == 0) == a && held r == n

def openers : List (String × Nat × List Nat) := P918.openers ++
  [("? a\n: ", 2, [0]), ("a:\n  b:\n    ? ", 6, [0, 2, 4]), ("- - - ", 6, [0, 2, 4]),
   ("a:\n  - b: ", 6, [0, 2, 4]), ("", 0, [])]
def landings : List String := P918.landings ++
  ["\"b\"", ">\n b", "{b}", "b c", "b\nc", "*x # c", "b # c", "[b, c]", "|\nb", "- b: c"]
def gaps : List String := ["\n", "\n\n", " # c\n", "\n# c\n", " \n"]

/-- Each landing at each open level's column and right of them, behind each gap, run and opener. -/
def popOf (os : List (String × Nat × List Nat)) (gs : List String) : List String :=
  os.flatMap fun (o, i, ds) => (P918.runs i).flatMap fun r =>
    (ds ++ [i]).flatMap fun d => landings.flatMap fun l => gs.map fun g => o ++ r ++ g ++ P918.sp d ++ l

def pop : List String := popOf openers gaps

-- The 2×2, scanner and parser against the mirror: [accepts × holds, accepts × NOT, refuses × holds, refuses × NOT].
-- The second cell was the scanner defect item 924 fixed; it and the third, the converse, are empty.
#guard pop.length == 111860
#guard tally pop == [29635, 0, 0, 82225]
#guard tally (P918.pop 3) == [8597, 0, 0, 11401]
#guard tally (P917.pop 3) == [1387, 0, 0, 56469]

end Tests.AdversarialInstantiation.P922
