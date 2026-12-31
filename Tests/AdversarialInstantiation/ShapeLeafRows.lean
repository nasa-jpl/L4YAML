module

public import Tests.AdversarialInstantiation.PlainHeadRepairCollect
public meta import Tests.AdversarialInstantiation.PlainHeadRepairCollect
public import Tests.TraceEnum
public meta import Tests.TraceEnum
public import L4YAML.Proofs.Scanner.AnchorReplay

/-!
# Item 1037 — the five open `shape` leaves, read on the instruments: rows

Rows only; nothing is stated as a `Prop`, nothing proved.  Capstone: `parse_iff_grammar`, leaves `shape.27`
(`expectedToken`), `shape.28` (`nestingDepthExceeded`), `shape.30` (`trailingContent`), `shape.36`
(`invalidBareDocument`) and `shape.41` (`undefinedAlias`) of `Tests/Guards/Proofs/IffGapCensus.lean`.

`IffGapCensus.ShapeAt k` reads: a member whose traces are all well formed and whose scan has a trace is not refused
by `parseStream` with the `k`-th constructor.  A row refutes it only at a scanned input that `parseStream` refuses
with `k`.  `read` counts those per list of inputs, on the constants the leaf names (`scanFiltered`, `parseStream`,
`ScanError.ctorIdx`); membership is then read by the trace mirror (`Tests.TraceEnum.traces`, a search, tied to
`ExactSurfaceLanguage` by nothing compiled).  `checkTokenGrammar` is the library's checker of the leaf's
conclusion: where it answers `true`, `TokenGrammar` holds (`checkTokenGrammar_sound`); `false` says nothing.

The arrays of the second half are hand built: they read the parser alone, off the scanner.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1037
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Tests.Guards.ParseStops

def names : List String := ["0 scanned", "1 accepted by the parser", "2 refused with 27", "3 with 28", "4 with 30",
  "5 with 36", "6 with 41", "7 with 11", "8 with 39", "9 with another constructor", "10 scanned, `checkTokenGrammar` false",
  "11 refused with one of the five and a member by the mirror", "12 accepted, `checkTokenGrammar` false"]
def nCols : Nat := 13

/-- the column of a parser refusal -/
def colOf (k : Nat) : Nat :=
  if k == 27 then 2 else if k == 28 then 3 else if k == 30 then 4 else if k == 36 then 5 else if k == 41 then 6
  else if k == 11 then 7 else if k == 39 then 8 else 9

/-- one input's columns `names` -/
def read (i : String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate nCols 0
  if let .ok pts := scanFiltered i then
    let g := L4YAML.Proofs.TokenGrammar.checkTokenGrammar pts
    t := t.modify 0 (· + 1)
    if !g then t := t.modify 10 (· + 1)
    match parseStream pts with
    | .ok _ =>
      t := t.modify 1 (· + 1)
      if !g then t := t.modify 12 (· + 1)
    | .error e =>
      let c := colOf e.ctorIdx
      t := t.modify c (· + 1)
      if c ≤ 6 then
        let tr := Tests.TraceEnum.traces i
        if !tr.isEmpty && tr.all Tests.TraceEnum.wf then t := t.modify 11 (· + 1)
  return t.toList
def sums (rows : List String) : List Nat := (rows.map read).foldl (List.zipWith (· + ·)) (List.replicate nCols 0)
/-- the inputs of a list where column `k` is positive -/
def wit (k : Nat) (rows : List String) : List String := rows.filter fun i => (read i).getD k 0 > 0

/-- no scan of the list is refused with one of the five, or with a constructor other than 11 and 39; no accepted
scan fails the checker -/
def none5 (r : List Nat) : Bool := [2, 3, 4, 5, 6, 9, 11, 12].all fun k => r.getD k 1 == 0
/-- and the checker fails only where the parser refuses with 11 -/
def checked (r : List Nat) : Bool := none5 r && r.getD 10 1 == r.getD 7 0

/-! ## The aimed inputs, one list per leaf -/

/-- 36: content behind a finished root node, by what finished it and what follows -/
def in36 : List String := [
  "a\nb", "a\n b", "\"a\"\nb", "\"a\" b", "'a'\n'b'", "\"a\"\"b\"", "a\n- b", "- a\nb", "- a\n b", "[a]\nb", "[a] b", "[a][b]",
  "{a: b}\nc", "{a}{b}", "a: b\nc", "a: b\n- c", "a:\n  b\nc", "&a\n&b c", "!t\n!u c", "&a a\n*a", "*a\n*a", "&a *a",
  "&a\n*a", "!t *a", "- &a b\n- !t *a", "|\n a\nb", ">\n a\nb\n", "- |\n a\nb", "--- |\n a\nb", "--- >\nb", "--- \"a\"\nb",
  "--- a\n...\n b", "--- a\nb\n--- c\nd", "a\n...\nb", "a\n... b", "a\n--- b\nc", "a #c\nb", "a\n#c\nb", "? a\nb", "? a\n: b\nc",
  "- a\n\tb", "a\t\nb", "[a]\n: b\nc", "[a]\n- b", "{a: b}\n- c", "\"a\"\n- b", "\"a\"\n: b", "a\n: b", "- a\n: b", "- a\n? b",
  "a: b\n? c\nd", "%YAML 1.2\n---\na\nb", "a\n%YAML 1.2\n---\nb", "---\na\n---\nb\nc: d", "--- &a\n--- *a", "- - a\n- b\nc",
  "a:\n- b\nc", "a:\n- b\n- c\nd", "? - a\n- b", "- ? a\n- b\nc", "a: [b]\nc", "a: [b] c", "a: \"b\" c", "- \"a\" b", "[a]: b\nc"]
/-- 27: a flow collection whose loop stops short of its close, or a second `:` or key in one entry -/
def in27 : List String := [
  "[a, b", "[a b]", "[a: b: c]", "{a: b: c}", "{a\nb}", "[\"a\" \"b\"]", "[\"a\"\"b\"]", "[*a *b]", "[a]b]", "[a,]", "[a,,]",
  "[? a : b : c]", "[? ? a]", "{? ? a}", "[a: b, c: d: e]", "[&a]", "[&a :b]", "[\"a\":b:c]", "[\"a\":\"b\":c]", "[[a]:b]",
  "[[a]:b:c]", "[[a] [b]]", "[{a} {b}]", "[[a]\"b\"]", "{\"a\"\"b\"}", "{[a] [b]}", "[\"a\"[b]]", "[a,\n]", "[\n? a\n: b\n: c]",
  "{a: b\n: c}", "[\"a\"\n:b]", "[\"a\":\n:b]", "[a: :b]", "{a: :b}", "{: : a}", "[: : a]", "[::]", "{::}", "[? :a :b]", "[*a:b]",
  "[&a a, *a : b : c]", "{&a a: *a: c}", "[?\n? a]", "{?\n?\na: b}", "[? a\n? b]", "{? a\n? b}", "[?\n: a\n: b]", "{?\n: a\n: b}",
  "[a: b\n: c]", "[\"a\": b\n\"c\": d]", "{\"a\": b\n\"c\": d}", "[a: [b: [c: d: e]]]", "[? [? a: b]: c: d]", "{? {? a: b}: c: d}",
  "[\"a\":b, ? c\n:d, e: f: g]", "[!t : a : b]", "{!t : a : b}", "[&a : a : b]", "[a: b,: c]", "{a: b,: c: d}", "- [a\n- b]",
  "a: [b\nc: d]", "a: {b\nc: d}", "[a]: [b: c: d]", "? [a: b: c]", "[\n]: [a: b]: c", "[---]", "[a, ---]", "[a\n---\n]", "{a: ...}",
  "[?\na: b]", "{?\na: b}", "[?\n\"a\": b]", "[?\n[x]: b]", "[x, ?\na: b]", "{?\na: b, c}", "[?\na\n: b]", "[?\n&x a: b: c]"]
/-- 30: the four sites of item 862 (a block start on a property's line; a property at or left of its key's
column on a later line; a block start on its key's line; a document that consumes nothing) -/
def in30 : List String := [
  "&a - b", "!t - a", "&a a: b", "!t a: b", "&a !t - b", "- &a - b", "a: &x - b", "a:\n&x b", "a:\n!t b", "a:\n  &x\nb: c",
  "a: &x\nb", "a:\n&x\n b", "a:\n !t\n&x b", "? a\n: &x\n- b", "- a:\n  &x b", "- a:\n &x b", "- a:\n&x b", "a:\n  b:\n  &x c",
  "a:\n  b:\n &x c", "a: !t\n&x b", "a: &x\n!t b", "&x a:\n&y b", "? &x\n: &y\n&z a", "a: - b", "a: b: c", "\"a\": - b",
  "\"a\": b: c", "? a : - b", "? a: b: c", "a: !t - b", "a: &x b: c", "[a]: - b", "[a]: b: c", "*a : - b", "&x a : *x : b",
  "a:\t- b", "a: \tb: c", "a:  - b", "a: ? b", "a: ? b\n: c", "- a: - b", "- a: b: c", "a:\n  b: - c", "? a\n: b: c", "? a\n: - b",
  ":", ",", "]", "}", "- - \n", "---\n]", "---\n,", "a\n---\n: b", "a\n...\n: b", "a\n---\n- - ", "---\n? ", "...\n...\n", "a\n...\n...\n",
  "--- #c\n", "# c\n# d\n", "\uFEFF", "\uFEFF---", "---\n---\n...\n---", "a\n---\n\n", "- \n- \n", "? \n? \n", ": \n: \n"]
/-- 41: an alias whose anchor is absent, in another document, behind it, or in a slot a later `:` rewrites -/
def in41 : List String := [
  "*a", "&a x\n---\n*a", "&a x\n...\n*a", "[*a, &a b]", "&a *a", "- &a\n- *a", "&a [*a]", "*a: &a b", "&a : *a", "&a x: *b",
  "{&a x: *a}", "? &a\n: *a", "&a x\n--- *a", "%TAG ! x\n--- &a x\n...\n*a", "&a x\n# c\n...\n*a", "&ab x\n*a", "&a x\n*ab",
  "&a x\n*a b", "&a\tx: *a", "&a x: *a\n...\n---\n*a", "&a x\n--- &b y\n- *a", "&a x: *a", "&a\n: *a", "? &a x\n: *a", "&a [x]: *a",
  "[&a x: *a]", "{&a : *a}", "[&a : *a]", "- &a x: *a", "- &a x\n- *a: *a", "&a x: [*a, {*a: *a}]", "&a x:\n  - *a\n  - &b y\n- *b",
  "&a x: *a\n--- \n&a y: *a", "--- &a x\n--- *a", "&a x\n...\n--- *a", "&a x\n--- \n...\n*a", "&a [&b x, *b]: *b", "&a {&b x: *b}: *a",
  "&a &b x: *a", "&a !t x: *a", "!t &a x: *a", "&a\n&b x: [*a, *b]", "&a x: &a y\n*a: *a", "- &a x\n- - *a\n  - &a y\n- *a",
  "&\u00e9 x: *\u00e9", "&a x: *A", "&a: x\n*a: y", "&a:b x: *a:b", "[&a x]: *a", "{&a x}: *a", "\"k\": &a x\n\"l\": *a",
  "? &a x\n? *a", "? - &a x\n: *a", "&a |\n x\n*a", "- &a |\n  x\n- *a", "&a >\n x\n...\n*a", "&a x #c\n*a : y", "&a ? x\n: *a",
  "- ? &a x\n  : *a\n- *a", "&a - x\n- *a", "&a\n- x\n- *a", "&a\n- &a x\n- *a"]
/-- 28: collections nested and repeated 200 times in ten families (fuel `4 * size + 4`) -/
def in28 : List String :=
  let n := 200
  let rep (s : String) : String := String.join (List.replicate n s)
  let ind (k : Nat) : String := String.ofList (List.replicate k ' ')
  [rep "[" ++ rep "]", rep "{a: " ++ rep "}", rep "[a, " ++ rep "]", rep "- " ++ "a", rep "? " ++ "a", rep "[a: " ++ rep "]",
   String.join ((List.range n).map fun k => ind k ++ "a:\n") ++ ind n ++ "b",
   String.join ((List.range n).map fun k => ind k ++ "-\n") ++ ind n ++ "- a",
   String.join ((List.range n).map fun k => ind k ++ "? a\n" ++ ind k ++ ":\n") ++ ind n ++ "b",
   "&a x\n" ++ rep "- *a\n", rep "- a\n", rep "a: b\n", "[" ++ rep "a, " ++ "]", "{" ++ rep "a: b, " ++ "}", rep "? a\n: b\n",
   rep "- [{a: [b]}]\n", rep "---\na\n", rep "--- a\n...\n", rep "[[a, " ++ rep "], b]" , rep "{a: [" ++ rep "]}"]
/-- every concatenation of at most `n` words of an alphabet -/
def catOf (ws : List String) : Nat → List String
  | 0 => [""]
  | n + 1 => (catOf ws n).flatMap fun w => ws.map (w ++ ·)
def upTo (ws : List String) (n : Nat) : List String := (List.range (n + 1)).flatMap (catOf ws)
/-- the flow phase (27) -/
def w27 : List String := ["[", "]", "{", "}", "? ", "?\n", "a", ": ", ":", ", ", "\n", "\"x\""]
/-- the document boundary and the block frames (36, 30) -/
def w36 : List String := ["a", "\n", "- ", ": ", "? ", " ", "---", "...", "[", "]", "&x ", "!t "]
/-- anchors and aliases across documents and keys (41) -/
def w41 : List String := ["&x ", "*x", "a", "\n", "---", "...", "[", "]", ", ", ": ", "- ", "? "]

/-! ## The scanner's side of 41: every alias of a scan stands behind its anchor -/

/-- every `.alias n` of the array has `n` among the anchors the tokens before it replay
(`AnchorReplay.anchorStep`: an anchor appends, a document marker empties) -/
def aliasGuarded (ts : Array T) : Bool := Id.run do
  let mut st : List String := []
  for t in ts do
    if let .alias n := t then
      if !st.contains n then return false
    st := L4YAML.Proofs.AnchorReplay.anchorStep st t
  return true
/-- (scanned, scans off `aliasGuarded`) -/
def guarded (rows : List String) : Nat × Nat := rows.foldl (fun (a, b) i => match scanFiltered i with
  | .ok pts => (a + 1, b + (!aliasGuarded (pts.map (·.val))).toNat) | .error _ => (a, b)) (0, 0)

/-! ## The parser alone, on hand-built arrays -/

def wrap (xs : List T) : Array T := (#[YamlToken.streamStart] ++ xs.toArray).push .streamEnd
def wordsOf (ks : List T) : Nat → List (List T)
  | 0 => [[]]
  | n + 1 => (wordsOf ks n).flatMap fun w => ks.map (w ++ [·])
/-- the kinds a nest is made of -/
def nestKinds : List T := [.blockSequenceStart, .blockMappingStart, .flowSequenceStart, .flowMappingStart, .key, .value,
  .blockEntry, .flowEntry, .scalar "s" .plain, .anchor "a"]
/-- a word repeated to `n` tokens, between the stream tokens -/
def cyc (w : List T) (n : Nat) : Array T := wrap ((List.replicate n w).flatten.take n)
/-- the periodic arrays of `n` tokens of period 1, 2 and 3 over `nestKinds` (1,110 arrays) -/
def periodic (n : Nat) : List (Array T) := ((wordsOf nestKinds 1 ++ wordsOf nestKinds 2 ++ wordsOf nestKinds 3).map (cyc · n))
/-- the parser's verdicts on a list of arrays, counted -/
def verdicts (l : List (Array T)) : List (String × Nat) :=
  l.foldl (fun acc ts => let v := real ts; (v, (acc.lookup v).getD 0 + 1) :: acc.filter (·.1 != v)) []
/-- the kinds of the alias arrays -/
def aliasKinds : List T := [.anchor "a", .alias "a", .scalar "s" .plain, .documentStart, .documentEnd, .flowSequenceStart,
  .flowSequenceEnd, .key, .value, .blockEntry]
/-- every array of at most 5 tokens over `aliasKinds` (111,111 arrays) -/
def aliasArrays : List (Array T) := ((List.range 6).flatMap (wordsOf aliasKinds)).map wrap
/-- (refused with 41, of them on `aliasGuarded`, of those off none of item 856's five flat facts) -/
def alias41 (l : List (Array T)) : Nat × Nat × Nat := l.foldl (fun (a, b, c) ts =>
  if real ts == "e41" then (a + 1, b + (aliasGuarded ts).toNat, c + (aliasGuarded ts && !P856.offFlat ts).toNat) else (a, b, c)) (0, 0, 0)

/-- `parseNode` at token `i` with fuel `f` is refused with 28 -/
def is28 (pts : Array (Positioned T)) (i f : Nat) : Bool :=
  match parseNode { tokens := pts, pos := i } f with | .error e => e.ctorIdx == 28 | .ok _ => false
/-- the least fuel at which `parseNode` at token `i` is not refused with 28, by bisection below the parser's own
`4 * size + 4` (`none`: refused there too); positions as `ParseStops.real` makes them -/
def need (ts : Array T) (i : Nat) : Option Nat := Id.run do
  let pts : Array (Positioned T) := ts.mapIdx fun k t => { pos := { offset := k, line := k, col := k }, val := t }
  let top := 4 * pts.size + 4
  if is28 pts i top then return none
  let mut lo := 0
  let mut hi := top
  for _ in [0:40] do
    if lo < hi then
      let mid := (lo + hi) / 2
      if is28 pts i mid then lo := mid + 1 else hi := mid
  return some hi
/-- over every position of every array: (positions refused with 28 at the parser's fuel, the largest of
`need - 3 * (size - i)`) -/
def slack (l : List (Array T)) : Nat × Int := l.foldl (fun acc ts => (List.range ts.size).foldl (fun (a, m) i =>
  match need ts i with
  | none => (a + 1, m)
  | some f => (a, max m ((f : Int) - 3 * ((ts.size - i : Nat) : Int)))) acc) (0, -1000)

def sets : List (String × List String) := [("in36", in36), ("in27", in27), ("in30", in30), ("in41", in41), ("in28", in28),
  ("P856.sited", P856.sited), ("P856.qRefused", P856.qRefused), ("P856.qNear", P856.qNear), ("P871.broken", P871.broken),
  ("P871.near", P871.near), ("P871.bad", P871.bad), ("P871.adjacent", P871.adjacent), ("P264.parserProbes", P264.parserProbes),
  ("P260.probes", P260.probes), ("P260.corpus", P260.corpus), ("P260.gridRows", P260.gridRows)]
def sweeps : List (String × List String) := [("w27", upTo w27 4), ("w36", upTo w36 4), ("w41", upTo w41 4)]

def main (args : List String) : IO Unit := do
  for (n, l) in (if args.contains "nosets" then [] else sets) ++ (if args.contains "sweeps" then sweeps else []) do
    let r := sums l
    IO.println s!"{n} {l.length} {r} none5={none5 r} checked={checked r} guarded={guarded l} held={P856.held (P856.tally l)} clean={P856.clean (P856.tally l)}"
    for k in [2, 3, 4, 5, 6, 9, 10, 11, 12] do
      let w := wit k l
      if !w.isEmpty then IO.println s!"   col {k}: {(w.take 12).map (·.quote)}"
  if args.contains "arrays" then
    IO.println s!"periodic 400: {verdicts (periodic 400)}"
    IO.println s!"periodic 61: {verdicts (periodic 61)} slack {slack (periodic 61)}"
    IO.println s!"alias arrays {aliasArrays.length}: {alias41 aliasArrays} verdicts {verdicts aliasArrays}"
    IO.println s!"   on aliasGuarded and refused with 41: {((aliasArrays.filter fun ts => real ts == "e41" && aliasGuarded ts).take 12).map fun ts => ts.toList.map fun t => kindName (some t)}"

/-- the readings: `(scanned, accepted, refused with 11, refused with 39)` per list; every other column of `names` is 0
and the checker fails exactly at the scans refused with 11 (`checked`) -/
def expected : List (String × Nat × Nat × Nat × Nat) :=
  [("in36", 13, 13, 0, 0), ("in27", 28, 28, 0, 0), ("in30", 23, 23, 0, 0), ("in41", 36, 36, 0, 0), ("in28", 20, 20, 0, 0),
   ("P856.sited", 69, 69, 0, 0), ("P856.qRefused", 9, 9, 0, 0), ("P856.qNear", 8, 8, 0, 0), ("P871.broken", 29, 29, 0, 0),
   ("P871.near", 21, 21, 0, 0), ("P871.bad", 2, 2, 0, 0), ("P871.adjacent", 16, 16, 0, 0), ("P264.parserProbes", 24, 17, 1, 6),
   ("P260.probes", 121, 113, 1, 7), ("P260.corpus", 625, 598, 1, 26), ("P260.gridRows", 6038, 6036, 0, 2),
   ("w27", 4721, 4721, 0, 0), ("w36", 11434, 11434, 0, 0), ("w41", 8311, 8311, 0, 0)]
def rowOf (l : List (String × List String)) : Bool := l.all fun (n, x) =>
  let r := sums x
  checked r && expected.lookup n == some (r.getD 0 0, r.getD 1 0, r.getD 7 0, r.getD 8 0)
def rowAimed : Bool := rowOf (sets.take 5)
def rowLists : Bool := rowOf (sets.drop 5)
def rowSweeps : Bool := rowOf sweeps
def rowB : Bool := (sets ++ sweeps).all fun (_, l) => P856.clean (P856.tally l)
def rowGuarded : Bool := (sets ++ sweeps).all fun (_, l) => (guarded l).2 == 0
def rowFuel : Bool := [400, 61].all fun n =>
  verdicts (periodic n) == [("e31", 10), ("ok", 40), ("e27", 278), ("e36", 278), ("e30", 504)]
def rowAlias : Bool := alias41 aliasArrays == (19044, 0, 0)
/-- the fuel a node needs: at every position of the periodic arrays of 61 tokens, at most three per token left, less 2 -/
def rowNeed : Bool := slack (periodic 61) == (0, -2)

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1030.collect
  let state ← IO.mkRef ({ category := "P1037" } : Tests.TestCollector)
  check state "P1037 A the aimed inputs of the five leaves (120 scanned of 292): no scan refused with 27, 28, 30, 36 or 41, each accepted" rowAimed
  check state "P1037 B items 856 and 871's lists, the probes, the corpus and the grid (6,962 scanned): the parser refuses a scan with 11 (3) or 39 (41) only, the checker fails at the 3" rowLists
  check state "P1037 C every concatenation of at most 4 words of three alphabets (24,466 scanned of 67,863): each accepted" rowSweeps
  check state "P1037 D item 856's facts on every list: no scan off K, A, A', E, N, the mirror on the parser, no accepted scan off B, no 27" rowB
  check state "P1037 E no scan holds an alias its tokens' anchor replay lacks" rowGuarded
  check state "P1037 F the 1,110 periodic arrays of 400 and of 61 tokens (period 1 to 3, ten kinds): none refused with 28" rowFuel
  check state "P1037 G arrays of at most 5 tokens over ten kinds: 19,044 of 111,111 refused with 41, each holding an alias the anchor replay lacks" rowAlias
  check state "P1037 H at every position of the 1,110 periodic arrays of 61 tokens `parseNode` is not refused with 28 from fuel 3 * (tokens left) - 2 on" rowNeed
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1037
