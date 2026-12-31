module

public import Tests.AdversarialInstantiation.TraceSidePrice
public meta import Tests.AdversarialInstantiation.TraceSidePrice

@[expose] public section

/-!
# Item 1004 — `PropKey` against the `ColonKey` side of `PropColonKey` behind a property run: rows

No flip, no library edit, no proof of `PropKey`.  A step is an accepted step of an accepted input; a
MEMBER leaves, at depth 0, a state with a property's token last and a key possible.  `PropKey` is a
grammar existential: a row reads its decidable necessary conjuncts (`P287.noPropKeyB`, and the levels
conjunct of `TKeyFrames0` / `TKeyStay0`, `not_propKey_of_levels`).  "Refuted" is a `Prop`-level fact;
"not refuted" is a search reading on a Boolean mirror, not a proof that `PropKey` holds.
-/

namespace Tests.AdversarialInstantiation.P1004
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.IndentStackCover

/-- The levels conjunct of `TKeyFrames0` or of `TKeyStay0`, decided at the saved key's column. -/
def levelsB (sc : ScannerState) : Bool :=
  let k := sc.simpleKey.pos.col
  (match levelsOf sc with | [] => true | l :: _ => decide (l.width < k)) ||
  (match levelsOf sc with
    | l :: m :: _ => l == FrameLevel.map k || (l == FrameLevel.seq k && m == FrameLevel.map k)
    | l :: _ => l == FrameLevel.map k
    | [] => false)

/-- The mirror's necessary side: off the levels, no `PropKey`. -/
lemma not_propKey_of_levels {sp : SurfPos} {sc : ScannerState} (h : levelsB sc = false) :
    ¬ PropKey sp sc := by
  unfold levelsB at h
  rintro (⟨-, hl⟩ | ⟨ks, -, hs | hs⟩)
  · cases hv : levelsOf sc with
    | nil => simp [hv] at h
    | cons l ks => simp [hv, hl l ks hv] at h
  · simp [hs] at h
    cases ks <;> simp_all
  · simp [hs] at h

/-- The run: the property tokens last at `sc`, placeholders between them skipped; what is left. -/
def splitRun (sc : ScannerState) : List (Positioned YamlToken) × List (Positioned YamlToken) :=
  let real := sc.tokens.toList.reverse.filter fun t => t.val != .placeholder
  (real.takeWhile (·.val.isNodeProperty), real.dropWhile (·.val.isNodeProperty))

/-- The token in front of the key's own run (its properties at or behind the saved key). -/
def front (sc : ScannerState) : String :=
  let (run, rest) := splitRun sc
  let own := run.takeWhile fun t => decide (sc.simpleKey.pos.offset ≤ t.pos.offset)
  match (run.drop own.length ++ rest).head?.map (·.val) with
  | none | some YamlToken.streamStart | some (YamlToken.documentStart ..) | some YamlToken.documentEnd => "start"
  | some YamlToken.blockEntry | some YamlToken.key => "entry"
  | some YamlToken.value => "value"
  | some v => if v.isNodeProperty then "prop" else "key"

/-- The key's own run: its number of properties, and whether they stand on more than one line. -/
def runShape (sc : ScannerState) : Nat × Bool :=
  let own := (splitRun sc).1.takeWhile fun t => decide (sc.simpleKey.pos.offset ≤ t.pos.offset)
  (own.length, own.any fun t => own.any fun u => t.pos.line != u.pos.line)

/-- One row per accepted step that leaves a property's token last at depth 0:
`member | front | properties | lines | mirror | fold | next`; `fold`: the fold's producer of `PropKey` at
the step (`first`: `propAhead_of_prop` with `KeyOwed` refuted; `run`: `propKey_of_propKey` behind a state
with one, `PropRunOwed` refuted), or `silent` and the first disjunct of the producer's rest the deciders read. -/
def rows (r : String) : List String := Id.run do
  let mut s := scanSeed r
  let mut b := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      let fold := if P287.propStepClearB s then "first" else if b && P287.propRunClearB s then "run"
        else if b then "silent, `PropRunOwed`: " ++ (if decide (s.line < p.line) then "a later line" else if s.col == 0 then "column 0"
          else if p.offset == s.offset then "no gap" else if P287.fullB s then "`PropFull`" else "the run's kind")
        else "silent, `KeyOwed`: " ++ (if p.implicitValueLine == some p.line then "an implicit value's line"
          else if (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false) then "a sequence level's column"
          else P957.owedClass s p)
      b := P287.nextFlag s b t
      if t.flowLevel == 0 && P281.propLastB t then
        let (n, x) := runShape t
        let colon := match scanNextToken_preprocess t with | .ok (some (_, c)) => c == ':' | _ => false
        let mir := if P287.noPropKeyB t then "refuted" else if !levelsB t then "refuted-levels" else "open"
        out := out ++ [s!"{if t.simpleKey.possible then "member" else "nokey"} | {front t} | {n} | {if x then "across" else "same"} | {mir} | fold: {fold} | {if colon then "colon" else "other"}"]
      else out := out ++ [if t.flowLevel == 0 then "other" else "flow"]
      s := t
    | _ => fuel := 0
  return out

/-- The rows of the accepted inputs of `rs`, counted. -/
def hist (rs : List String) : List (String × Nat) :=
  let ls := (rs.filter (P869.cls · == 0)).flatMap rows
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- The first accepted inputs with a row that holds `pat`. -/
def examples (pat : String) (n : Nat) (rs : List String) : List String :=
  ((rs.filter (P869.cls · == 0)).filter fun r => (rows r).any fun l => (l.splitOn pat).length > 1).take n

def in994 : String := "- &x b: &y\n  &x !t [c]: d"

/-- 957's pinned sets, 961's two inputs, input 1 of item 994. -/
def pinned : List String := P957.shapes ++ P957.opens ++ P957.named ++ ["a: &x\n  !t\n&y !u b: c", "a: &x !t\n!u &y b: c", in994]

end Tests.AdversarialInstantiation.P1004

namespace Tests.AdversarialInstantiation.P1004

/-- The member rows of the pinned set (the large populations are `propkeysweep`'s, read by hand). -/
def expectedPinned : List (String × Nat) :=
  [("flow", 65),
   ("member | entry | 1 | same | open | fold: first | other", 13),
   ("member | entry | 2 | same | open | fold: run | colon", 4),
   ("member | entry | 2 | same | open | fold: run | other", 2),
   ("member | key | 1 | same | open | fold: first | other", 1),
   ("member | key | 2 | same | open | fold: run | other", 1),
   ("member | prop | 1 | same | open | fold: first | colon", 4),
   ("member | prop | 1 | same | open | fold: first | other", 14),
   ("member | prop | 2 | same | open | fold: run | other", 7),
   ("member | start | 1 | same | open | fold: first | other", 10),
   ("member | start | 2 | same | open | fold: run | colon", 1),
   ("member | start | 2 | same | open | fold: run | other", 1),
   ("member | value | 1 | same | open | fold: first | other", 7),
   ("member | value | 1 | same | open | fold: silent, `KeyOwed`: an implicit value's line | other", 21),
   ("member | value | 2 | same | open | fold: silent, `KeyOwed`: an implicit value's line | other", 6),
   ("other", 276)]

#guard hist pinned == expectedPinned
-- Input 1 of item 994: the key's run `&x !t` stands behind `&y`; its second property is the fold's run
-- (item 1043: `PropRunFull` is false behind `&y`'s reservations; the mirror read `PropFull` before).
#guard (rows in994).filter (· != "other") ==
  ["member | entry | 1 | same | open | fold: first | other",
   "member | value | 1 | same | open | fold: silent, `KeyOwed`: an implicit value's line | other",
   "member | prop | 1 | same | open | fold: first | other",
   "member | prop | 2 | same | open | fold: run | other", "flow", "flow"]
-- The first witness of the value front: silent, and no Boolean conjunct of `PropKey` refutes it.
#guard (rows "a: &x\n: c").filter (· != "other") ==
  ["member | value | 1 | same | open | fold: silent, `KeyOwed`: an implicit value's line | colon"]

end Tests.AdversarialInstantiation.P1004
