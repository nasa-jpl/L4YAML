module

public import Tests.AdversarialInstantiation.KeyRunIndex
import all Tests.AdversarialInstantiation.KeyRunIndex
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.KeyRunIndex

/-!
# Item 983 — rows for the three facts B′'s proof lacks, and for the slot run off a later-line landing

Rows only; no proof, no library edit.  Predictions, committed before any row is read:
* T1: every token of every scan prefix stands at a surface position of the input (its `offset` is a prefix's
  byte size, its `line` that prefix's line breaks, its `col` the characters behind the last break): 0 off.
* T2: no library lemma gives a grammar (surface) position for a token index; `exact?` closes nothing.
* T3: at a filled slot (`tokenIndex + 2 < tokens.size`, key possible) the slot's token is never a placeholder,
  and the two tokens in front of it always are; no scan prefix can be constructed otherwise.
* T4: at depth-0 property steps behind a property with the key possible, `simpleKeyAllowed` is false at all.
* T5: the slot run holds without a later-line landing at non-members only (a third property on the key's
  line, which the scanner refuses); at members never.
* T6: at most 150 non-blank lines.
-/

namespace Tests.AdversarialInstantiation.P983
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open Tests.AdversarialInstantiation.P961 Tests.AdversarialInstantiation.P975 Tests.AdversarialInstantiation.P976

def accOf (input : String) : String := match parseYaml input with | .ok _ => "acc" | .error _ => "ref"

def tallyOf (f : String → List String) (ins : List String) : List (String × Nat) :=
  let all := ins.flatMap f
  (all.eraseDups.mergeSort (· ≤ ·)).map fun k => (k, (all.filter (· == k)).length)

/-- Every state of the scan: the seed and what each step leaves. -/
def states (input : String) : List ScannerState := scanSeed input :: (steps input).map (·.2)

def kind (t : YamlToken) : String :=
  if isPh t then "ph" else if t.isNodeProperty then "prop" else match t with | .key => "key" | _ => "tok"

/-- (1) Is `p` a surface position of `input`: `offset` a prefix's byte size, `line` its `\n`s, `col` the
characters behind the last one (the population has no `\r`). -/
def surfB (input : String) (p : YamlPos) : Bool := Id.run do
  let mut off := 0
  let mut line := 0
  let mut col := 0
  for ch in input.toList do
    if off < p.offset then
      off := off + ch.utf8Size
      if ch == '\n' then line := line + 1; col := 0 else col := col + 1
  return off == p.offset && line == p.line && col == p.col

/-- (1), unfiltered: one row per token of the scan's LAST state (tokens are only appended or filled in place,
so earlier states' tokens are among them up to placeholders), by kind. -/
def posRows (input : String) : List String :=
  match (states input).getLast? with
  | some s => s.tokens.toList.map fun t =>
      s!"{accOf input} {kind t.val} {if surfB input t.pos then "at" else "OFF"}"
  | none => []

/-- (2), unfiltered: one row per state with the key possible: is the slot filled, and the kinds of the two
tokens in front of the slot's token and of that token. -/
def slotRows (input : String) : List String :=
  (states input).filterMap fun s =>
    if s.simpleKey.possible then
      let i := s.simpleKey.tokenIndex
      let k := fun j => match s.tokens.toList[j]? with | some t => kind t.val | none => "-"
      some s!"{accOf input} {k i} {k (i + 1)} | {k (i + 2)}"
    else none

/-- (3), unfiltered by the key's flags: one row per depth-0 content step at `&` / `!`: is the key possible, is
the last token a property, is `simpleKeyAllowed` set. -/
def allowRows (input : String) : List String :=
  (steps input).filterMap fun (sc, _) =>
    match scanNextToken_preprocess sc with
    | .ok (some (_, c)) =>
      if sc.flowLevel == 0 && (c == '&' || c == '!') then
        some s!"{accOf input} possible={sc.simpleKey.possible} last={lastProp sc == some true} allowed={sc.simpleKeyAllowed}"
      else none
    | _ => none

/-- The slot run on the key's own line: three openers, runs of two and three properties in both orders, a
tab, a flow key and a flow opener, with and without a key behind. -/
def popLine : List String :=
  ["", "- ", "a: ", "? ", "- - ", "[", "{"].flatMap fun o =>
    ["&a !t", "!t &a", "&a\t!t", "&a !t &b", "!t &a !u", "&a !t !u", "!t &a &b", "&a &b", "!t !u"].flatMap fun r =>
      [" x: y", " : b", " x", "", " [x]: y", " \"x\": y", " *z : y"].map fun k => o ++ r ++ k

/-- B′'s rows on `popLine`, class only. -/
def lineRows (input : String) : List String :=
  (rowsB' input).map fun r => match r.splitOn " | " with | [a, _, c] => a ++ " " ++ c | _ => r

/-- 976's B′ rows with the slot-run side dropped: a row that had only that side would turn `REFUTE?`. -/
def rowsC (input : String) : List String :=
  (lineRows input).map fun r =>
    if r.endsWith "residue R" then (r.dropEnd 9).toString ++ "REFUTE?" else r.replace "LR" "L"

def expectedPos : List (String × Nat) :=
  [("acc key at", 3396), ("acc ph at", 10988), ("acc prop at", 5848), ("acc tok at", 13929),
   ("ref key at", 2282), ("ref ph at", 17372), ("ref prop at", 8200), ("ref tok at", 15122)]
def expectedSlot : List (String × Nat) :=
  [("acc ph ph | prop", 7719), ("acc ph ph | tok", 3816), ("ref ph ph | prop", 9469), ("ref ph ph | tok", 3977)]
def expectedAllow : List (String × Nat) :=
  [("acc possible=false last=false allowed=true", 1698), ("acc possible=true last=false allowed=false", 256),
   ("acc possible=true last=false allowed=true", 220), ("acc possible=true last=true allowed=false", 3674),
   ("ref possible=false last=false allowed=true", 2331), ("ref possible=true last=false allowed=false", 512),
   ("ref possible=true last=false allowed=true", 674), ("ref possible=true last=true allowed=false", 4459)]
def expectedC : List (String × Nat) :=
  [("acc kept gain gram", 1092), ("acc kept gram", 974), ("acc residue L", 1212), ("acc residue LA", 280),
   ("acc residue LT", 116), ("ref kept gain gram", 972), ("ref kept gram", 1335), ("ref residue L", 1604),
   ("ref residue LA", 392), ("ref residue LT", 156)]

-- The flow openers of `popLine` are unclosed (all rejected); a closed flow key is at depth 1 and has no asked step.
#guard popLine.length == 441 && ["&a !t x: y", "!t &a : b", "- &a !t x: y", "&a !t [x]: y"].all popLine.contains
#guard ["[&a !t x: y]", "{&a !t x: y}", "[&a !t &b x: y]"].all fun i => rowsB' i == [] && !popLine.contains i
#guard rowsB' "&a !t x: y" == ["acc | 1 | kept gram"] && rowsB' "&a !t &b x: y" == ["ref | 1 | kept gram"]
#guard tallyOf lineRows popLine == [("acc kept gram", 78), ("ref kept gram", 167)]

open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover in
/-- **B′ of item 976 RESTATED without the slot-run side** (stated, not proved): the side is empty on a
population built for it; a search.  Rows: `rowsC` / `expectedC`, the same classes as 976's with `R` gone. -/
def KeyPropsC : Prop :=
  ∀ {input : String} {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char} {ks : List FrameLevel},
    ScanPrefix input sc → TKeyFramesOn true ks sp_start sc → sc.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c → c = '&' ∨ c = '!' →
    (∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e) →
    (TKeyFramesOn true ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨ sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨
      (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)


/-- **(1) stated once, not proved**: every token of a scan prefix stands at a surface position of the input.
Its rows are `posRows` (`surfB`: 0 off).  Searched by build and not found (`exact?` closed none of: this
offset part; `t.pos.offset ≤ sc.offset`; `∃ s, ScanPrefix input s ∧ s.currentPos = t.pos`; a `SurfPos` at the
saved key's `pos`).  Nearest library fact read: `ScanInv` (token offsets ascend and stay at or under the
cursor's), kept per step, not stated on `ScanPrefix`, and not a surface position. -/
def TokenSurf : Prop :=
  ∀ {input : String} {sc : ScannerState}, L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ScanPrefix input sc →
    ∀ t ∈ sc.tokens.toList, ∃ pre suf, input.toList = pre ++ suf ∧
      L4YAML.Proofs.CouplingBridge.listByteSize pre = t.pos.offset


public def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P976.collect
  let state ← IO.mkRef ({ category := "P983" } : Tests.TestCollector)
  let all := pop ++ popLine
  check state "P983 every token of 5,817 scans' last states at a surface position (0 off)" (tallyOf posRows all == expectedPos)
  check state "P983 the slot's token never a placeholder, the two in front always (24,981 states)" (tallyOf slotRows all == expectedSlot)
  check state "P983 `simpleKeyAllowed` false at every depth-0 property step behind a property" (tallyOf allowRows all == expectedAllow)
  check state "P983 B′ without the slot-run side: no decidable refutation" (tallyOf rowsC all == expectedC)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P983
