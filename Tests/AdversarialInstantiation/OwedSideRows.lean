module

public import Tests.AdversarialInstantiation.StepsPrefixRows
public meta import Tests.AdversarialInstantiation.StepsPrefixRows
public import Tests.Guards.Proofs.ScalarReadPrice

/-! Item 1021, the tier-1 standing instrument: at every step of `P930.steps`, the sides of the open `Owed` cases
that speak of scanner states only.  Each column is `decide` of the side's own text on the state's projections, or of
part of it; `OwedSideTie.lean` ties every one to the stated constant and says in which direction.  A side that names
a grammar relation is not read here (tier 2). -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1021R
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf adOf)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.PreprocessIndentStable (minContentIndentOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.ScalarReadPrice (nodeN)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation

/-- the character an arm's step reads, and the content dispatcher gives the step's state (the equality through
`P1019R.show_`): every step `a.At p c s'` of a content arm has `sel a p c s'` (`sel_of_at`), not the converse -/
def sel (a : Arm) (p : ScannerState) (c : Char) (s' : ScannerState) : Bool := (match a with
  | .anchor => c == '&' | .alias => c == '*' | .tag => c == '!' | .blockScalar => c == '|' || c == '>'
  | .doubleQuoted => c == '"' | .singleQuoted => c == '\''
  | _ => c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && c != '"' && c != '\'') &&
  match scanNextToken_dispatchContent (adOf p) c with | .ok t => P1019R.show_ t == P1019R.show_ s' | _ => false

abbrev at_ (i : String) (s : ScannerState) : SurfPos := skipSep (surf i s)
def eqP (a b : SurfPos) : Bool := a.chars == b.chars && a.col == b.col
/-- `NodeWalkPrice.BareFront` -/
def frontB (i : String) (s : ScannerState) : Bool := decide (
  (parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col) ∧
  (parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
    (surf i s).col = topWidth s + 1) ∧
  (parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
    levelsOf s = []))
/-- `PlainSides.Behind` -/
def behindB (s' : ScannerState) : Bool :=
  decide (s'.flowLevel = 0 ∧ (propsOf s').isEmpty = true ∧ parkOf s' = .finished)
/-- `PlainSides.LevelsCut` -/
def cutB (i : String) (s s' : ScannerState) : Bool := decide (levelsOf s' = cutLevels (at_ i s).col (levelsOf s))
/-- `PlainSides.KeysKept` -/
def keptB (i : String) (s s' : ScannerState) : Bool :=
  decide (∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width)
/-- the conclusion of `ScalarReadSkeleton.SurfBar` -/
def surfBarB (i : String) (s p : ScannerState) : Bool := eqP (surf i p) (at_ i s)
/-- the conclusion of `ScalarReadSkeleton.StopBar` -/
def stopBarB (i : String) (p s' : ScannerState) : Bool :=
  (blockScalarStop (minContentIndentOf p) (surf i p)).any (eqP · (surf i s'))
/-- the hypotheses of `ScalarReadSkeleton.IndentBar d` on the states, and its conclusion -/
def indentAsk (d : Bool) (s p : ScannerState) : Bool := decide (s.flowLevel = 0 ∧ (propsOf s).isEmpty = d ∧
  parkOf s ≠ .finished ∧ parkOf s ≠ .other ∧ cutLevels p.col (levelsOf s) = levelsOf s)
def indentB (s p : ScannerState) : Bool := decide (minContentIndentOf p = nodeN s)
/-- the conjuncts of `NodeWalkPrice.BareFacts`' conclusion that name no grammar relation and no `∀ w` -/
def bareFactsB (i : String) (s s' : ScannerState) : Bool := behindB s' && cutB i s s'
/-- the conclusion of `QuotedPropPrice.KeySaved`, with its `KeyCol` -/
def qSavedB (i : String) (s s' : ScannerState) : Bool := decide (keyOk s' = true ∧ s'.simpleKey.pos.col =
  if (propsOf s).any (·.pos.line == s'.line) then s.simpleKey.pos.col else (at_ i s).col)
/-- `OwedAliasRest.PropFront` -/
def propFrontB (i : String) (s : ScannerState) : Bool := decide (topWidth s < (surf i s).col ∧
  (parkOf s = .streamStart ∨ parkOf s = .documentStart → levelsOf s = []))
/-- the fields of `PropWalkPrice.PropBehind` but `explicit` (a `∀ w`) and `saved` (a grammar relation); of `run`
the lengths, of `kept` not the outermost opener -/
def propBehindB (i : String) (s s' : ScannerState) : Bool := decide (s'.flowLevel = s.flowLevel ∧
  s'.flowStack = s.flowStack ∧ (propsOf s').isEmpty = false ∧
  (levelsOf s' = levelsOf s → parkOf s' = parkOf s ∧ (propsOf s').length = (propsOf s).length + 1) ∧
  explicitKey i s' (topWidth s) = explicitKey i s (topWidth s) ∧
  (s.flowLevel = 0 → levelsOf s' = cutLevels (at_ i s).col (levelsOf s)) ∧
  (s.flowLevel ≠ 0 → levelsOf s' = levelsOf s ∧ flowExplicitOpen i s' = flowExplicitOpen i s) ∧
  (s.flowLevel = 0 → (propsOf s).isEmpty = false → s'.line = s.line → keyOk s = true →
    keyOk s' = true ∧ s'.simpleKey.pos.col = s.simpleKey.pos.col))
/-- the conclusion of `PropWalkPrice.PropStar` -/
def starB (i : String) (s' : ScannerState) : Bool :=
  decide (((surf i s').chars.dropWhile fun c => c == ' ' || c == '\t').head? ≠ some '*')
/-- the conclusion of `PropWalkPrice.PropHead` -/
def headB (i : String) (s : ScannerState) : Bool :=
  decide ((at_ i s).chars.head? = some '&' ∨ (at_ i s).chars.head? = some '!')
/-- the conjuncts of `OwedAliasRest.FlowFacts` that name no grammar relation, no `∀ w` and no position -/
def flowFactsB (i : String) (s s' : ScannerState) : Bool := decide (lastIs s (·.isNodeProperty) = false ∧
  s'.flowLevel ≠ 0 ∧ s'.flowStack = s.flowStack ∧ levelsOf s' = levelsOf s ∧ lastIs s' isAlias = true ∧
  flowExplicitOpen i s' = flowExplicitOpen i s ∧ (lastIs s entryOpen = true → keyOk s' = true))
/-- what `Field.start.Holds i s'` says without the cursor: a pending node's start is found -/
def startB (i : String) (s' : ScannerState) : Bool :=
  decide (target s' ≠ (realToks s').length → (rewind i s').isSome = true)

/-- item 1022, the conclusion of `PlainSidesCorrected.StaysOnLine`: the line is the preprocessed state's -/
def lineB (p s' : ScannerState) : Bool := s'.line == p.line
/-- item 1022, what `PlainSidesCorrected.EndNoEntry` gives without a grammar relation: the stop is behind the
content character, with no break between -/
def endB (i : String) (s s' : ScannerState) : Bool :=
  let a := (at_ i s).chars; let e := (surf i s').chars
  e.length < a.length && a.drop (a.length - e.length) == e &&
    (a.take (a.length - e.length)).all fun c => c != '\n' && c != '\r'
/-- item 1022's loop statement for `StaysOnLine`: where a `:` with a blank, a break or the end behind it stands in
front of the first break, the plain walk from the preprocessed state stops on its line -/
def loopLineB (i : String) (p : ScannerState) : Bool :=
  let cs := (surf i p).chars; let q := adOf p
  let w := cs.takeWhile fun c => c != '\n' && c != '\r'
  !((List.range w.length).any fun k => w[k]! == ':' &&
      (cs.drop (k + 1)).head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r') ||
    match collectPlainScalarLoop q "" "" ((q.inputEnd - q.offset + 1) * 2) false (max 0 (q.currentIndent + 1)).toNat q.inputEnd with
    | .ok r => r.state.line == p.line | .error _ => true
/-- item 1022's loop statement for `EndNoEntry`: a stop at a `:` has a blank, a break, a non-printable, the byte
order mark or the end behind it -/
def colonStopB (i : String) (s' : ScannerState) : Bool :=
  let cs := (surf i s').chars
  cs.head? != some ':' || match cs[1]? with
    | none => true | some n => L4YAML.CharPredicates.isBlankBool n || !L4YAML.CharPredicates.isPrintableBool n || n == '\uFEFF'
/-- item 1022's hypothesis for `EndNoEntry`: the structural dispatcher takes no step at the preprocessed state -/
def structB (p : ScannerState) (c : Char) : Bool :=
  match scanNextToken_dispatchStructural p c with | .ok none => true | _ => false

/-- per side `(open cases : side, asked at this step, read true)`; `asked` is the side's hypotheses on the states
(with `sel` for the arm), so every step the side speaks of is asked -/
def sides (i : String) (s s' p : ScannerState) (c : Char) : List (String × Bool × Bool) :=
  let bare := s.flowLevel == 0 && (propsOf s).isEmpty
  let prop := s.flowLevel == 0 && !(propsOf s).isEmpty
  let pl := bare && sel .plain p c s'
  let bs := sel .blockScalar p c s'
  [("plain: BareFront", pl, frontB i s), ("plain: Behind", pl, behindB s'), ("plain: LevelsCut", pl, cutB i s s'),
   ("plain: KeysKept", pl, keptB i s s'), ("plain: KeySavedE", pl, P1019R.savedB i s s'),
   ("blockScalar: SurfBar", c == '|' || c == '>', surfBarB i s p), ("blockScalar: StopBar", bs, stopBarB i p s'),
   ("blockScalar: IndentBar true", indentAsk true s p, indentB s p),
   ("blockScalar: IndentBar false", indentAsk false s p, indentB s p)] ++
  [(Arm.doubleQuoted, "doubleQuoted"), (.singleQuoted, "singleQuoted")].flatMap (fun (a, n) =>
    [(n ++ ": BareFacts", bare && sel a p c s', bareFactsB i s s'), (n ++ ": PropFacts", prop && sel a p c s', bareFactsB i s s'),
     (n ++ ": PropKey", prop && sel a p c s', qSavedB i s s')]) ++
  [(Arm.anchor, "anchor"), (.tag, "tag")].flatMap (fun (a, n) =>
    [(n ++ ": PropFacts", sel a p c s', propBehindB i s s'), (n ++ ": PropStar", s.flowLevel == 0 && sel a p c s', starB i s'),
     (n ++ ": PropHead", sel a p c s', headB i s)]) ++
  [("alias: AliasPropAllowed", prop && sel .alias p c s', p.simpleKeyAllowed),
   ("alias: AliasFlowStep", s.flowLevel != 0 && sel .alias p c s', flowFactsB i s s'),
   ("alias, doubleQuoted, singleQuoted: AliasPropFront", prop, propFrontB i s),
   ("start, 9 arms: Field.start.Holds", true, startB i s'),
   ("plain: StaysOnLine", pl, lineB p s'), ("plain: EndNoEntry", pl, endB i s s'),
   ("plain: EndNoEntry on the kept line", pl && lineB p s', endB i s s'),
   ("plain: the loop's line under a colon end", pl, loopLineB i p),
   ("plain: the stop at a colon", pl, colonStopB i s'), ("plain: no structural step", pl, structB p c)]

def nSides : Nat := 31

/-- per side `[asked, false]` at members' steps, the same at non-members', and the shortest member and non-member
input with a false reading -/
def row (rows : List String) : List (List Nat) × List (String × String) := Id.run do
  let mut t : Array (List Nat) := Array.replicate nSides [0, 0, 0, 0]
  let mut w : Array (String × String) := Array.replicate nSides ("", "")
  let short (a b : String) := if a == "" || b.length < a.length then b else a
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        for ((_, ask, ok), k) in (sides i s s' p c).zip (List.range nSides) do
          if ask then
            let f := (!ok).toNat
            t := t.modify k fun x => List.zipWith (· + ·) x (if mem then [1, f, 0, 0] else [0, 0, 1, f])
            if !ok then w := w.modify k fun (a, b) => if mem then (short a i, b) else (a, short b i)
  return (t.toList, w.toList)

def names : List String := (sides "" default default default ' ').map (·.1)

/-- `owedsidesweep POP K POP K …`: one table per population, in one process (the executable's start is the cost) -/
def main (args : List String) : IO Unit := do
  for j in List.range (args.length / 2) do
    let pop := P1015R.popOf (args.getD (2 * j + 1) "0").toNat! (args.getD (2 * j) "new")
    let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => row x).map (·.get)
    let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate nSides [0, 0, 0, 0])
    let pick (a c : String) := if c == "" then a else if a == "" || c.length < a.length then c else a
    let w := (rs.map (·.2)).foldl (List.zipWith fun (a, b) (c, d) => (pick a c, pick b d)) (List.replicate nSides ("", ""))
    IO.println s!"owedsides {(args.drop (2 * j)).take 2} {pop.length} inputs, at {← IO.monoMsNow} ms; per side [asked, false] members, [asked, false] non-members, shortest false member, non-member"
    for ((n, x), (a, b)) in (names.zip r).zip w do
      IO.println s!"  {n}: {x} {a.quote} {b.quote}"
end Tests.AdversarialInstantiation.P1021R
