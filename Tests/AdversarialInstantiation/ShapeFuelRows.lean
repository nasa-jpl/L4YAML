module

public import Tests.AdversarialInstantiation.ShapeLeafRows
public meta import Tests.AdversarialInstantiation.ShapeLeafRows

/-!
# Item 1038 — leaf `shape.28`: the fuel bound of the eighteen node functions, rows

Rows only.  Capstone: `parse_iff_grammar`, leaf `shape.28` (`nestingDepthExceeded`) of
`Tests/Guards/Proofs/IffGapCensus.lean`; the statement these rows instantiate is
`Tests/Guards/Proofs/NestingDepthUnraised.lean`'s, one line per function of the parser's `mutual` block.

`r` is the number of tokens left at a state (`size - pos`, 0 past the end), `r₁` is `size - (pos + 1)`.  `bound`
is the least fuel that satisfies a function's line; `raises` evaluates the parser's own function and asks whether
its error is the 28th constructor.  The arrays are hand built: the bound is a fact of the parser on every array.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1038
open L4YAML L4YAML.TokenParser L4YAML.Tests.Guards.ParseStops Tests.AdversarialInstantiation.P1037

/-- the eighteen functions; the two flow loops twice, with no entry yet and with an entry behind -/
inductive Fn
  | node | content | bseq | bseqLoop | iseq | iseqLoop | bmap | entryValue | keyEntry | valueEntry | bmapLoop
  | fseq | fseqLoop | fseqLoop1 | fmap | fmapValue | explicitKey | fmapLoop | fmapLoop1 | single
  deriving Repr, BEq, DecidableEq, Inhabited
def Fn.all : List Fn := [.node, .content, .bseq, .bseqLoop, .iseq, .iseqLoop, .bmap, .entryValue, .keyEntry, .valueEntry,
  .bmapLoop, .fseq, .fseqLoop, .fseqLoop1, .fmap, .fmapValue, .explicitKey, .fmapLoop, .fmapLoop1, .single]

def e28 {α : Type} : Except ScanError α → Bool
  | .error e => e.ctorIdx == 28
  | .ok _ => false

/-- the function at `(ps, fuel)` raises 28; `b` is the Boolean argument of the two functions that take one -/
def raises (fn : Fn) (ps : ParseState) (b : Bool) (f : Nat) : Bool :=
  match fn with
  | .node => e28 (parseNode ps f)
  | .content => e28 (parseNodeContent ps f {} b)
  | .bseq => e28 (parseBlockSequence ps f)
  | .bseqLoop => e28 (parseBlockSequenceLoop ps f #[])
  | .iseq => e28 (parseImplicitBlockSequence ps f)
  | .iseqLoop => e28 (parseImplicitBlockSequenceLoop ps f #[])
  | .bmap => e28 (parseBlockMapping ps f)
  | .entryValue => e28 (parseBlockMappingEntryValue ps f b 0 0)
  | .keyEntry => e28 (handleBlockMappingKeyEntry ps f 0)
  | .valueEntry => e28 (handleBlockMappingValueEntry ps f 0)
  | .bmapLoop => e28 (parseBlockMappingLoop ps f #[])
  | .fseq => e28 (parseFlowSequence ps f)
  | .fseqLoop => e28 (parseFlowSequenceLoop ps f #[])
  | .fseqLoop1 => e28 (parseFlowSequenceLoop ps f #[emptyNode])
  | .fmap => e28 (parseFlowMapping ps f)
  | .fmapValue => e28 (parseFlowMappingValue ps f #[] "")
  | .explicitKey => e28 (parseExplicitKey ps f)
  | .fmapLoop => e28 (parseFlowMappingLoop ps f #[])
  | .fmapLoop1 => e28 (parseFlowMappingLoop ps f #[(emptyNode, emptyNode)])
  | .single => e28 (parseSinglePairMapping ps f)

/-- the least fuel that satisfies the function's line -/
def bound (fn : Fn) (ps : ParseState) : Nat :=
  let r := ps.tokens.size - ps.pos
  let r₁ := ps.tokens.size - (ps.pos + 1)
  match fn with
  | .node | .explicitKey => 3 * r + 1
  | .content => 3 * r
  | .bseq | .bmap => max 1 (3 * r₁)
  | .iseq => max 1 (3 * r)
  | .fseq | .fmap => 3 * r₁ + 3
  | .bseqLoop | .iseqLoop | .bmapLoop | .fseqLoop1 | .fmapLoop1 => 3 * r - 1
  | .entryValue | .keyEntry | .valueEntry | .fmapValue => 3 * r₁ + 1
  | .single => 3 * r₁ + 2
  | .fseqLoop | .fmapLoop => 3 * r + 2

def kinds : List T := nestKinds ++ [.flowSequenceEnd, .flowMappingEnd, .blockEnd, .alias "a", .tag "!" "t"]
/-- the arrays: the periodic ones of 12 tokens (period 1 to 3 over `nestKinds`), every word of at most 3 tokens over
fifteen kinds, bare and between the stream tokens -/
def arrays : List (Array T) :=
  periodic 12 ++ ((List.range 4).flatMap (wordsOf kinds)).flatMap fun w => [w.toArray, wrap w]
def stateOf (ts : Array T) (i : Nat) : ParseState :=
  { tokens := ts.mapIdx fun k t => { pos := { offset := k, line := k, col := k }, val := t }, pos := i }
/-- every state of the rows: each array at each position and at its end -/
def states : List ParseState := arrays.flatMap fun ts => (List.range (ts.size + 1)).map (stateOf ts)

/-- `keyEntry`, `fseq`, `fmap` and `single` take a token by `advance` without reading it: their callers peeked it.  At
the end of an array they are off the parser's path (and what they return there reads `tokens[size]!`), so the rows
read them at the states with a token left. -/
def onGrid (fn : Fn) (ps : ParseState) : Bool :=
  ps.pos < ps.tokens.size || !(fn == .keyEntry || fn == .fseq || fn == .fmap || fn == .single)
def statesOf (fn : Fn) : List ParseState := states.filter (onGrid fn)

/-- per function: (states, states raising 28 at the bound, at the bound + 1, at fuel 0, 1 or 2 where the line holds) -/
def above (fn : Fn) : Nat × Nat × Nat × Nat := (statesOf fn).foldl (fun (n, a, b, c) ps =>
  let k := bound fn ps
  let hit (f : Nat) : Nat := ([true, false].any fun x => raises fn ps x f).toNat
  (n + 1, a + hit k, b + hit (k + 1), c + ([0, 1, 2].filter (k ≤ ·)).foldl (· + hit ·) 0)) (0, 0, 0, 0)
/-- per function: (states whose bound is positive, of them raising 28 at the bound less one) -/
def below (fn : Fn) : Nat × Nat := (statesOf fn).foldl (fun (n, a) ps =>
  let k := bound fn ps
  if k == 0 then (n, a) else (n + 1, a + ([true, false].any fun x => raises fn ps x (k - 1)).toNat)) (0, 0)
/-- per function at fuel `f`: (states, states raising 28) -/
def atFuel (fn : Fn) (f : Nat) : Nat × Nat := (statesOf fn).foldl (fun (n, a) ps =>
  (n + 1, a + ([true, false].any fun x => raises fn ps x f).toNat)) (0, 0)
/-- the first wording, `3 * r ≤ fuel` at `parseNode`, read at fuel `3 * r`:
(states with `r = 0`, raising 28; states with `r ≥ 1`, raising 28) -/
def firstWording : (Nat × Nat) × (Nat × Nat) := states.foldl (fun ((n0, a0), (n1, a1)) ps =>
  let r := ps.tokens.size - ps.pos
  let x := (raises .node ps false (3 * r)).toNat
  if r == 0 then ((n0 + 1, a0 + x), (n1, a1)) else ((n0, a0), (n1 + 1, a1 + x))) ((0, 0), (0, 0))
/-- states of `parseNode` with fuels `f < f'` below the bound, 28 at `f'` and not at `f` -/
def notMonotone : Nat := states.foldl (fun n ps =>
  let k := bound .node ps
  let v := (List.range k).map (raises .node ps false)
  n + ((List.range k).any fun f => !v.getD f true && (v.drop (f + 1)).any id).toNat) 0

/-- the line predicted for `fseq` and `fmap`, `1 ≤ fuel` and `3 * r ≤ fuel`, read at fuel 2 with no token left:
(arrays, `fseq` raising 28 at the end state, `fmap` raising 28 there) -/
def predictedLine : Nat × Nat × Nat := arrays.foldl (fun (n, a, b) ts =>
  let ps := stateOf ts ts.size
  (n + 1, a + (raises .fseq ps false 2).toNat, b + (raises .fmap ps false 2).toNat)) (0, 0, 0)
/-- arrays `parseStream` refuses with 28 -/
def streams : Nat := (arrays.filter fun ts => e28 (parseStream (stateOf ts 0).tokens)).length

def report : IO Unit := do
  IO.println s!"arrays {arrays.length} states {states.length}"
  IO.println s!"above {Fn.all.map above}"
  IO.println s!"below {Fn.all.map below}"
  IO.println s!"fuel0 {Fn.all.map (atFuel · 0)}"
  IO.println s!"fuel1 {Fn.all.map (atFuel · 1)}"
  IO.println s!"fuel2 {Fn.all.map (atFuel · 2)}"
  IO.println s!"first wording {firstWording}"
  IO.println s!"not monotone {notMonotone}"
  IO.println s!"predicted line {predictedLine}"
  IO.println s!"streams {streams}"

def rowAbove : Bool := Fn.all.all fun fn => above fn == ((statesOf fn).length, 0, 0, 0)
def rowBelow : Bool := Fn.all.map below ==
  [(52294, 8934), (43952, 594), (52294, 16713), (43952, 36), (52294, 8378), (43952, 36), (52294, 16983), (52294, 38),
   (43952, 8909), (52294, 568), (43952, 317), (43952, 8909), (52294, 8934), (43952, 279), (43952, 8909), (52294, 38),
   (52294, 8934), (52294, 8934), (43952, 279), (43952, 8909)]
def rowFuel0 : Bool := Fn.all.map (fun fn => (atFuel fn 0).2) ==
  [52294, 13720, 52294, 0, 52294, 0, 52294, 2401, 42328, 31937, 0, 43952, 0, 0, 43952, 2411, 45394, 0, 0, 43952]
def rowFuel1 : Bool := Fn.all.map (fun fn => (atFuel fn 1).2) ==
  [14808, 0, 0, 2247, 0, 2064, 0, 1045, 14488, 13423, 4900, 0, 50882, 2682, 0, 1045, 14808, 50607, 2648, 39825]
def rowFuel2 : Bool := Fn.all.map (fun fn => (atFuel fn 2).2) ==
  [0, 7899, 2039, 975, 2064, 963, 4470, 0, 0, 0, 2739, 42781, 20594, 1412, 42541, 0, 0, 20524, 1463, 14433]
def rowGrid : Bool := Fn.all.map (fun fn => (statesOf fn).length) ==
  [52294, 52294, 52294, 52294, 52294, 52294, 52294, 52294, 43952, 52294, 52294, 43952, 52294, 52294, 43952, 52294,
   52294, 52294, 52294, 43952]
def rowFirstWording : Bool := firstWording == ((8342, 8342), (43952, 592))
def rowNotMonotone : Bool := notMonotone == 8666
def rowPredictedLine : Bool := predictedLine == (8342, 8342, 8342)
def rowStreams : Bool := streams == 0 && arrays.length == 8342 && states.length == 52294

def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1037.collect
  let state ← IO.mkRef ({ category := "P1038" } : Tests.TestCollector)
  check state "P1038 A at the 52,294 states of 8,342 arrays (43,952, those with a token left, for the four that `advance` unread) none of the eighteen functions raises 28 at its bound, at its bound plus 1, or at fuel 0, 1, 2 where the line holds" (rowAbove && rowGrid)
  check state "P1038 B each of the eighteen bounds is exact: some state raises 28 at the bound less one (36 to 16,983 states a function)" rowBelow
  check state "P1038 C at fuel 0 the seven entry functions raise 28 at every state, the five loops at none, the six that pass their fuel on at some" rowFuel0
  check state "P1038 D at fuel 1, per function, the states raising 28" rowFuel1
  check state "P1038 E at fuel 2, per function, the states raising 28" rowFuel2
  check state "P1038 F REFUTED the first wording, `3 * r <= fuel` at `parseNode`: 28 at fuel `3 * r` at each of the 8,342 end states and at 592 of the 43,952 others" rowFirstWording
  check state "P1038 G raising 28 is not monotone in the fuel: 8,666 states of `parseNode` have 28 at a fuel above one without" rowNotMonotone
  check state "P1038 H REFUTED the predicted line of `parseFlowSequence` and `parseFlowMapping`, `1 <= fuel` and `3 * r <= fuel`: 28 at fuel 2 at the end state of each array, a state off the parser's path; with a token left the two lines agree" rowPredictedLine
  check state "P1038 I `parseStream` refuses none of the 8,342 arrays with 28" rowStreams
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P1038
