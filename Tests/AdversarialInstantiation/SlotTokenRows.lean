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

#eval tallyOf posRows (pop ++ popLine)
#eval tallyOf slotRows (pop ++ popLine)
#eval tallyOf allowRows (pop ++ popLine)
#eval tallyOf lineRows popLine
#eval (popLine.length, (popLine.filter (accOf · == "acc")).length)
#eval ["&a !t x: y", "!t &a : b", "- &a !t x: y", "&a !t &b x: y", "[&a !t x: y]"].map fun i => (i, accOf i, rowsB' i)

/-- **(1) stated once, not proved**: every token of a scan prefix stands at a surface position of the input.
Its rows are `posRows` (`surfB`: 0 off).  Searched by build and not found (`exact?` closed none of: this
offset part; `t.pos.offset ≤ sc.offset`; `∃ s, ScanPrefix input s ∧ s.currentPos = t.pos`; a `SurfPos` at the
saved key's `pos`).  Nearest library fact read: `ScanInv` (token offsets ascend and stay at or under the
cursor's), kept per step, not stated on `ScanPrefix`, and not a surface position. -/
def TokenSurf : Prop :=
  ∀ {input : String} {sc : ScannerState}, L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ScanPrefix input sc →
    ∀ t ∈ sc.tokens.toList, ∃ pre suf, input.toList = pre ++ suf ∧
      L4YAML.Proofs.CouplingBridge.listByteSize pre = t.pos.offset

end Tests.AdversarialInstantiation.P983
