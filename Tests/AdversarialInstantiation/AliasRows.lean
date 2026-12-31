module

public import Tests.AdversarialInstantiation.StartBehindRowsCollect
public meta import Tests.AdversarialInstantiation.StartBehindRowsCollect

/-!
# Item 1039 — leaf `shape.41` (`undefinedAlias`): the two halves, rows

Rows only.  Capstone: `parse_iff_grammar`, leaf `shape.41` of `Tests/Guards/Proofs/IffGapCensus.lean`.

The *replay* at a token is `AnchorReplay.anchorStep` folded over the tokens before it (an anchor appends its name, a
document marker empties); an array is *guarded* (`P1037.aliasGuarded`) when each alias has its name in the replay
at it.  The scanner half: a scan is guarded.  The parser half: `parseStream` refuses no guarded array with 41.
The node line the parser half is proved through: from a state whose table (`declaredIndex`) holds the replay's
names and whose tokens from the position on are guarded against the table, `parseNode` raises no 41 and returns a
state whose table holds the names it had and those of the anchors it passed.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1039
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Tests.Guards.ParseStops Tests.AdversarialInstantiation.P1037

/-- the scanner's verdict, whether the scan is guarded, the parser's verdict on the scan -/
def verdict (i : String) : String × Bool × String :=
  match scanFiltered i with
  | .error e => (s!"e{e.ctorIdx}", true, "")
  | .ok pts => ("ok", aliasGuarded (pts.map (·.val)), match parseStream pts with | .ok _ => "ok" | .error e => s!"e{e.ctorIdx}")

/-- the seven classes of the mandate, as inputs -/
def before : List String := ["*a\n", "- *a\n- &a x\n", "[*a, &a x]\n", "*a: &a x\n", "a: *a\nb: &a x\n", "{k: *a, j: &a x}\n"]
def earlier : List String := ["&a x\n---\n*a\n", "&a x\n...\n*a\n", "--- &a x\n--- *a\n", "&a x\n...\n---\n*a\n",
  "- &a x\n---\n- *a\n", "&a [x]\n---\n[*a]\n", "--- &a\n--- *a\n"]
def redefined : List String := ["- &a x\n- &a y\n- *a\n", "[&a x, &a y, *a]\n", "&a x: &a y\nz: *a\n", "- &a x\n- *a\n- &a y\n- *a\n",
  "&a [&a x, *a]\n", "{&a x: &a y, z: *a}\n"]
def inside : List String := ["&a [*a]\n", "&a\n- *a\n", "&a {k: *a}\n", "&a\nk: *a\n", "&a [[*a]]\n", "&a\n- - *a\n", "&a\n? *a\n: *a\n",
  "- &a\n  - *a\n", "&a [x, {y: *a}]\n"]
def asKey : List String := ["&a x: 1\n*a : 2\n", "- &a x\n- *a : 1\n", "- &a x\n- ? *a\n  : 1\n", "[&a x, {*a : 1}]\n", "[&a x, *a : 1]\n",
  "&a x: 1\n? *a\n: 2\n", "{&a x: 1, *a : 2}\n", "- &a x\n- {*a : *a}\n", "- &a x\n- *a : *a\n"]
def inFlow : List String := ["[&a x, *a]\n", "{k: &a x, j: *a}\n", "[&a [x], *a]\n", "[&a {k: v}, [*a]]\n", "{&a k: v, *a : w}\n",
  "[&a x, *a, *a]\n", "[[&a x], *a]\n", "[&a x,\n *a]\n", "{k: [&a x], j: {i: *a}}\n"]
def emptyAnchored : List String := ["- &a\n- *a\n", "&a : *a\n", "k: &a\nj: *a\n", "[&a , *a]\n", "{&a : *a}\n", "- &a !t\n- *a\n",
  "{k: &a , j: *a}\n", "? &a\n: *a\n", "&a\n", "- &a\n"]
def classes : List (String × List String) := [("before", before), ("earlier", earlier), ("redefined", redefined),
  ("inside", inside), ("asKey", asKey), ("inFlow", inFlow), ("emptyAnchored", emptyAnchored)]
/-- per class: the verdicts, counted -/
def tally (l : List String) : List ((String × Bool × String) × Nat) :=
  l.foldl (fun acc i => let v := verdict i; (v, (acc.lookup v).getD 0 + 1) :: acc.filter (·.1 != v)) []

/-- every concatenation of at most `n` of the pieces -/
def piecesA : List String := ["&a ", "*a", "x", ": ", "- ", "\n", "---\n", "...\n", "[", "]", ", ", "? "]
def piecesB : List String := ["&a ", "&b ", "*a", "*b", "x", ": ", "\n", "---", "...", " ", "{", "}", ","]
def sweep (ps : List String) (n : Nat) : List String := (List.range (n + 1)).flatMap fun k => (wordsOf' ps k)
where wordsOf' (ps : List String) : Nat → List String
  | 0 => [""]
  | k + 1 => (wordsOf' ps k).flatMap fun w => ps.map (w ++ ·)
/-- (inputs, scanned, scans holding an alias, scans off `aliasGuarded`, scans the parser refuses with 41,
inputs the scanner refuses with 41) -/
def half (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun (n, s, al, off, p41, s41) i =>
  match scanFiltered i with
  | .error e => (n + 1, s, al, off, p41, s41 + (e.ctorIdx == 41).toNat)
  | .ok pts =>
    let ts := pts.map (·.val)
    (n + 1, s + 1, al + (ts.any fun t => t matches .alias _).toNat, off + (!aliasGuarded ts).toNat,
      p41 + (match parseStream pts with | .error e => e.ctorIdx == 41 | .ok _ => false).toNat, s41)) (0, 0, 0, 0, 0, 0)

/-! ## The parser half, on hand-built arrays -/

def kinds6 : List T := [.anchor "a", .alias "a", .scalar "s" .plain, .documentStart, .flowSequenceStart, .flowSequenceEnd,
  .value, .blockEntry]
def kinds2 : List T := [.anchor "a", .anchor "b", .alias "a", .alias "b", .scalar "s" .plain, .documentStart, .documentEnd,
  .key, .value, .flowEntry, .flowMappingStart, .flowMappingEnd, .blockMappingStart, .blockEnd, .tag "!" "t"]
/-- the arrays: item 1037's, every word of 6 tokens over eight kinds, every word of at most 4 over fifteen kinds with
two names -/
def arrays6 : List (Array T) := (wordsOf kinds6 6).map wrap
def arrays2 : List (Array T) := ((List.range 5).flatMap (wordsOf kinds2)).map wrap
/-- no two adjacent anchors: the anchor half of `StreamShape.PropsShaped`, which a scan has -/
def shaped (ts : Array T) : Bool :=
  (List.range ts.size).all fun i => !((ts[i]? matches some (.anchor _)) && (ts[i + 1]? matches some (.anchor _)))
def arrays2s : List (Array T) := arrays2.filter shaped
/-- a directive is followed by a directive or by `---`: `ParseCheckFrom.DirectivesClosed`, which a scan has -/
def closed (ts : Array T) : Bool :=
  let dir (t : Option T) : Bool := t matches some (.versionDirective ..) | some (.tagDirective ..)
  (List.range ts.size).all fun i => !dir ts[i]? || dir ts[i + 1]? || ts[i + 1]? == some .documentStart
def kinds3 : List T := [.anchor "a", .alias "a", .scalar "s" .plain, .versionDirective 1 2, .tagDirective "!e!" "x",
  .documentStart, .documentEnd, .key, .value, .blockEnd, .flowEntry, .flowSequenceStart, .flowSequenceEnd]
/-- every word of at most 5 tokens over thirteen kinds with the two directives -/
def arrays3 : List (Array T) := ((List.range 6).flatMap (wordsOf kinds3)).map wrap
def arrays3s : List (Array T) := arrays3.filter fun ts => shaped ts && closed ts
/-- the guarded arrays refused with 41 -/
def witnesses (l : List (Array T)) : List (Array T) := l.filter fun ts => aliasGuarded ts && real ts == "e41"
/-- (arrays, guarded, guarded and refused with 41, refused with 41, off guarded and not refused with 41) -/
def parserHalf (l : List (Array T)) : Nat × Nat × Nat × Nat × Nat := l.foldl (fun (n, g, bad, e, conv) ts =>
  let gd := aliasGuarded ts
  let x := real ts == "e41"
  (n + 1, g + gd.toNat, bad + (gd && x).toNat, e + x.toNat, conv + (!gd && !x).toNat)) (0, 0, 0, 0, 0)

/-- a property run with two anchors, each followed by an alias of the first name the table would lack if the second
anchor replaced it: (arrays, the verdicts counted) -/
def twoAnchors : List (Array T) := [
  wrap [.anchor "a", .anchor "b", .scalar "s" .plain],
  wrap [.blockSequenceStart, .blockEntry, .anchor "a", .anchor "b", .scalar "s" .plain, .blockEntry, .alias "a", .blockEnd],
  wrap [.blockSequenceStart, .blockEntry, .anchor "a", .anchor "b", .scalar "s" .plain, .blockEntry, .alias "b", .blockEnd],
  wrap [.flowSequenceStart, .anchor "a", .anchor "b", .scalar "s" .plain, .flowEntry, .alias "a", .flowSequenceEnd],
  wrap [.flowSequenceStart, .anchor "a", .tag "!" "t", .anchor "b", .scalar "s" .plain, .flowEntry, .alias "a", .flowSequenceEnd],
  wrap [.flowSequenceStart, .anchor "a", .anchor "b", .flowEntry, .alias "a", .flowSequenceEnd],
  wrap [.flowSequenceStart, .anchor "a", .anchor "a", .scalar "s" .plain, .flowEntry, .alias "a", .flowSequenceEnd]]

/-! ## The node line and the first wording, at states -/

def ptsOf (ts : Array T) : Array (Positioned T) := ts.mapIdx fun k t => { pos := { offset := k, line := k, col := k }, val := t }
/-- the replay of the tokens `[i, j)` from `st` -/
def rpFrom (ts : Array T) (st : List String) (i j : Nat) : List String :=
  ((ts.toList.take j).drop i).foldl L4YAML.Proofs.AnchorReplay.anchorStep st
/-- the names of the anchors among the tokens `[i, j)` -/
def namesIn (ts : Array T) (i j : Nat) : List String :=
  ((ts.toList.take j).drop i).filterMap fun | .anchor n => some n | _ => none
/-- the tokens from `i` on are guarded against the table `st`: each alias has its name in `st` or at an anchor
between `i` and it (no reset: a node passes no document marker) -/
def guardedFrom (ts : Array T) (st : List String) (i : Nat) : Bool := Id.run do
  let mut st := st
  for t in ts.toList.drop i do
    if let .alias n := t then
      if !st.contains n then return false
    if let .anchor n := t then st := st ++ [n]
  return true
/-- the state at token `i` whose table is `st` -/
def stateAt (ts : Array T) (st : List String) (i : Nat) : ParseState :=
  st.foldl (·.declareAnchor ·) { tokens := ptsOf ts, pos := i }
/-- the node line at every position `i` of the arrays, the table being the replay at `i` and `guardedFrom` holding:
(states, raising 41, returned with a table lacking a name it had or an anchor it passed, returned with another
token array, returned at an earlier position) -/
def nodeLine (l : List (Array T)) : Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc ts =>
  (List.range (ts.size + 1)).foldl (fun (n, e, lack, arr, back) i =>
    let st := rpFrom ts [] 0 i
    if !guardedFrom ts st i then (n, e, lack, arr, back) else
    let ps := stateAt ts st i
    match parseNode ps (4 * ts.size + 4) with
    | .error er => (n + 1, e + (er.ctorIdx == 41).toNat, lack, arr, back)
    | .ok (_, ps') =>
      (n + 1, e, lack + (!(st ++ namesIn ts i ps'.pos).all ps'.declaredIndex.contains).toNat,
        arr + (ps'.tokens != ps.tokens).toNat, back + (decide (ps'.pos < i)).toNat)) acc) (0, 0, 0, 0, 0)
/-- the line without `guardedFrom`: (states off it, raising 41) -/
def nodeOff (l : List (Array T)) : Nat × Nat := l.foldl (fun acc ts =>
  (List.range (ts.size + 1)).foldl (fun (n, e) i =>
    let st := rpFrom ts [] 0 i
    if guardedFrom ts st i then (n, e) else
    (n + 1, e + (match parseNode (stateAt ts st i) (4 * ts.size + 4) with | .error er => er.ctorIdx == 41 | .ok _ => false).toNat)) acc) (0, 0)

/-- the first wording, "the table holds the replay at the parser's position", read behind the first document of an
array (the state `parseStreamLoop` builds: the table emptied): (arrays whose first document is parsed, of them
with a name in the replay at the document's end, of those standing at a document marker or at the stream's end,
of the rest refused with 36 or 30, of the rest refused with 41) -/
def firstWording (l : List (Array T)) : Nat × Nat × Nat × Nat × Nat := l.foldl (fun (n, a, mk, r, e) ts =>
  match parseDocument { tokens := ptsOf ts, pos := 1 } with
  | .error _ => (n, a, mk, r, e)
  | .ok (_, ps') =>
    if (rpFrom ts [] 0 ps'.pos).isEmpty then (n + 1, a, mk, r, e) else
    let atMark := match ts[ps'.pos]? with | some .documentStart | some .documentEnd | some .streamEnd | none => true | _ => false
    if atMark then (n + 1, a + 1, mk + 1, r, e) else
    let v := real ts
    (n + 1, a + 1, mk, r + (v == "e36" || v == "e30").toNat, e + (v == "e41").toNat)) (0, 0, 0, 0, 0)

/-! ## The rows -/

def rowClasses : Bool :=
  (before ++ earlier).all (verdict · == ("e41", true, "")) &&
  (redefined ++ inside ++ asKey ++ inFlow ++ emptyAnchored).all (verdict · == ("ok", true, "ok")) &&
  classes.map (·.2.length) == [6, 7, 6, 9, 9, 9, 10]
def rowScans : Bool := half (sweep piecesA 4) == (22621, 5169, 12, 0, 0, 3529) && half (sweep piecesB 4) == (30941, 10157, 24, 0, 0, 6496)
def rowScanShape : Bool := (sweep piecesA 4 ++ sweep piecesB 4).all fun i => match scanFiltered i with
  | .ok p => shaped (p.map (·.val)) && closed (p.map (·.val)) | .error _ => true
def rowRefuted : Bool := parserHalf arrays2 == (54241, 32853, 2, 9756, 11634) && (witnesses arrays2).map (·.toList) ==
    [[.streamStart, .anchor "a", .anchor "b", .flowMappingStart, .alias "a", .streamEnd],
     [.streamStart, .anchor "b", .anchor "a", .flowMappingStart, .alias "b", .streamEnd]] &&
  twoAnchors.map real == ["e31", "e31", "e31", "e31", "e27", "e31", "e31"]
def rowRefutedDir : Bool := parserHalf arrays3 == (402234, 286949, 672, 51701, 64256) &&
  (witnesses (arrays3.filter shaped)).length == 670 && (witnesses (arrays3.filter closed)).length == 0 &&
  real (wrap [.anchor "a", .scalar "s" .plain, .versionDirective 1 2, .alias "a"]) == "e41" &&
  [YamlToken.key, .value, .flowEntry, .blockEnd].all fun t => real (wrap [.anchor "a", .scalar "s" .plain, t, .alias "a"]) == "e30"
def rowHalf : Bool := parserHalf arrays2s == (51665, 30697, 0, 9496, 11472) && parserHalf arrays3s == (185018, 125593, 0, 24247, 35178) &&
  parserHalf (arrays6.filter shaped) == (243873, 134041, 0, 51150, 58682) && parserHalf (aliasArrays.filter shaped) == (107120, 69363, 0, 18643, 19114)
def rowNode : Bool := nodeLine arrays2s == (283641, 0, 0, 0, 0) && nodeLine arrays3s == (1231895, 0, 0, 0, 0) &&
  nodeLine aliasArrays == (729811, 0, 0, 0, 0) && nodeLine arrays2 == (300391, 2, 62, 0, 0)
def rowNodeOff : Bool := nodeOff arrays2s == (74260, 27410) && nodeOff aliasArrays == (146732, 55435)
def rowFirst : Bool := firstWording aliasArrays == (83454, 11270, 3700, 7570, 0) && firstWording arrays2s == (39999, 6630, 1524, 5106, 0) &&
  firstWording arrays3s == (149014, 15690, 3749, 11756, 37)

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1041.collect
  let state ← IO.mkRef ({ category := "P1039" } : Tests.TestCollector)
  check state "P1039 A the seven classes (56 inputs): an alias before its anchor or behind a document marker refused by the scanner with 41; the five others scanned, guarded, accepted" rowClasses
  check state "P1039 B the scanner half on two sweeps (53,562 inputs, 15,326 scanned, 36 with an alias): no scan off `aliasGuarded`, none refused by the parser with 41" rowScans
  check state "P1039 C no scan of the sweeps has two adjacent anchors or a directive not closed by `---`" rowScanShape
  check state "P1039 D REFUTED on arrays, the parser half bare: `&a &b { *a` is guarded and refused with 41 (2 of 32,853); before a scalar the run is refused with 31" rowRefuted
  check state "P1039 E REFUTED on arrays, the parser half under the anchor shape alone: `&a s %YAML *a` (670 of thirteen kinds); a key, value, entry or block end there is refused with 30" rowRefutedDir
  check state "P1039 F the parser half under both shapes: 0 guarded arrays refused with 41 on four lists (587,676 arrays, 359,694 guarded)" rowHalf
  check state "P1039 G the node line at every guarded position under both shapes: no 41, the table keeps its names and the anchors passed, same array, no step back" rowNode
  check state "P1039 H off `guardedFrom` the node raises 41 at some states and not at others: the premise is used and the converse fails" rowNodeOff
  check state "P1039 I REFUTED, the first wording: behind a first document the table is empty where the replay holds a name (11,270 arrays of item 1037's)" rowFirst
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1039
