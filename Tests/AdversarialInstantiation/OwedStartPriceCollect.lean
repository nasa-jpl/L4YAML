module

public import Tests.AdversarialInstantiation.OwedStartPrice
public meta import Tests.AdversarialInstantiation.OwedStartPrice
public import Tests.AdversarialInstantiation.ShapeFuelRows
public meta import Tests.AdversarialInstantiation.ShapeFuelRows

/-! Item 1040: the directed rows of the pricing of the nine open `start` cases, on the runner.  The same rows the
`#guard`s of `OwedStartPrice` pin; measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1040

def rowSkel : Bool := skelRow true behindMembers == expectedSkelMembers
def rowLine : Bool := (skelRow true ["a: |\n b\nc: d\n", "a: |\n b\n\"c\": d\n"]).map (fun r => (r[7]!, r[10]!)) ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)]
def rowOut : Bool := (skelRow false behindOthers).map (fun r => (r[0]!, r[9]!)) ==
  [(0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (1, 1)]
def rowClose : Bool := closeRow closeMembers == [[11, 11, 11, 11, 3], [3, 3, 3, 3, 1]] &&
  ((startRow true closeMembers).take 2).map (·.take 4) == [[11, 11, 0, 0], [3, 3, 0, 0]] &&
  opensRow true closeMembers == [12, 81, 36, 0, 0]
def rowCloseOut : Bool := ((startRow false closeOthers).take 2).map (·.take 4) == [[4, 4, 4, 0], [0, 0, 0, 0]] &&
  opensRow false closeOthers == [6, 4, 4, 4, 4]

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1038.collect
  let state ← IO.mkRef ({ category := "P1040" } : Tests.TestCollector)
  check state "P1040 L the `start` cases open at item 1040, the two close arms and the seven content arms, each with no last token; off `payment` the close arms are open and the content arms paid (item 1054)" (rowList && openStart.all fun a => a.last.isNone)
  check state "P1040 S members, a content step behind a finished node: 16 steps, 6 behind a flow closer; the five parts of `StartBehindNode` false at none but the line premise as first stated" rowSkel
  check state "P1040 R REFUTED at members, `s.line < p.line` behind a block scalar; the restated premise is not false there" rowLine
  check state "P1040 O non-members: the cursor twin at the start of the node's line is false at the three steps taken" rowOut
  check state "P1040 C the close arms at members: the candidate true in front, the start twin true behind, the start behind its innermost start" rowClose
  check state "P1040 X REFUTED off the language: at item 943's four non-members the start twin is false behind `]` and the candidate false in front" rowCloseOut
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1040
