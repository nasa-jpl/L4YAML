module

public import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.AheadRestNoColon

@[expose] public section

/-!
# Item 1017 — `SideAheadRest`: the search for an asked step without `NoColon`, on the library's constant

Predictions, written before any build or reading on the integration base 04d8e184 (item 1012 in the library).  A draft of the
proof exists over a test-tree `NoColon` of the same text (383 lines); these are predictions of its repeat on the constant.

* M1: the search, deciding `StreamBridge.NoColon` itself, repeats the earlier reading: 324,170 asked steps on the exhaustive
  sets, 173,070 of them with the key saved at the property, none without `NoColon`; none on the nested levels.  Read twice,
  byte-identical.
* M2: the draft builds over the library's `NoColon`, `prop_step`, `noColon_prop` and `aheadFree_of_noColon` with no change to its
  proof text beyond names: 383 lines, over the stop of 150.  How it lands is a ruling, not taken here.
* M3: `sideAheadRest : ∀ input, SideAheadRest input` with the statement as the library has it, no hypothesis; its axioms are
  `sideAheadSeq`'s, no `native_decide` written.
* M4: nothing feeds `TraceSides` from the test tree: 25 / 21 / 4 stays, no library file changes, no pin moves.

Read (`aheadrestrefused exhaust`, `wide` 0-5, `deep` 5-7, `props` 3-5, and `nested`; twice, byte-identical): 324,170 asked steps,
173,070 with the key saved, none without `NoColon`; 616 on the nested levels, none.  Every row and count is the earlier reading's.
Scored: M1, M2, M3 HELD (M2: 380 proof lines, 383 counted three comment lines).  M4 HELD while the draft stood in the test tree.

The landing, one item with the stop raised to 390.  Predictions, written once `ContentTransports` had built with the proof in it and
before any guard, census or test was built over it:

* N1: at most 390 proof lines in the library, 380 as drafted; one new import (`StepFacts`), no new module.
* N2: `TraceSidesCensus` 25 / 22 / 3, by a payer of type `SideAll SideAheadRest` with no premise.
* N3: the dead census: population +10 (thm +9, def +1), A-campaign +10, and A-orphan 138 → 137 (`noColon_prop` is called).
* N4: `scanNextToken_preprocess`'s holder pins move by at most the ten added declarations; no other directed pin moves.
* N5: `sideAheadRest`'s axioms are `sideAheadSeq`'s; `suiterunner` and `eventscore` unmoved.

What the rows evaluate: `NoColon` is `StreamBridge.NoColon`, by `decide`; the steps are `scanNextToken`'s.  Which steps are asked
(`P1012.owedSides`, `runOwed`, the clear run) are Boolean mirrors with no build-checked link as a whole.  A search, not a proof.
-/

namespace Tests.AdversarialInstantiation.P1017
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Tests.AdversarialInstantiation.P1012S

/-! ### The rows

Every base property's step of every input of a set, the premises read off their definitions: `KeyOwed`'s sides
(`P1012.owedSides`; `OpenFinished` by its necessary half, so more steps are read as owed than are), the two steps the paid
sides take, `PropRunOwed`, `PropStepClear` along the walk.  `Depth0`, `TFrames0` and `PropColonKey` are not read.  A search. -/

/-- `PropRunOwed`'s disjuncts that hold. -/
def runOwed (s p : ScannerState) (c : Char) : List String :=
  let back (f : YamlToken → Bool) := match s.tokens.back? with | some t => f t.val | none => false
  let full := match s.tokens.toList.reverse with | a :: b :: _ => a.val.isNodeProperty && b.val.isNodeProperty | _ => false
  (if s.line < p.line then ["later line"] else []) ++ (if s.col == 0 then ["column 0"] else []) ++
    (if p.offset == s.offset then ["right behind"] else []) ++ (if full then ["full"] else []) ++
    (if c == '&' && back (·.isAnchorProperty) || c == '!' && back fun v => v.isNodeProperty && !v.isAnchorProperty then
      ["same kind"] else [])

instance (s : ScannerState) : Decidable (StreamAccum.SeqTopKey s) := by
  unfold StreamAccum.SeqTopKey; exact inferInstance

/-- One label per base property's step: the key saved at it or not, asked or why not, `NoColon` behind it, the sides. -/
def steps (r : String) : List String := Id.run do
  let mut s := scanSeed r
  let mut clear := false
  let mut out : List String := []
  for _ in List.range ((r.utf8ByteSize + 1) * 4) do
    let .ok (some t) := scanNextToken s | break
    let mut clear' := false
    if let .ok (some (p, c)) := scanNextToken_preprocess s then
      if s.flowLevel == 0 && t.flowLevel == 0 && (c == '&' || c == '!') && P287.contentArmB s c then
        let sides := P1012.owedSides s p c ++ (if t.line != p.line then ["the step ends on a later line"] else [])
        let owed := !sides.any fun x => (x.splitOn "NONE").length > 1
        let run := runOwed s p c
        let paid := if !p.simpleKeyAllowed then "" else if p.implicitValueLine == some p.line then "`PropValueStep`"
          else if decide (StreamAccum.SeqTopKey p) then "`PropSeqStep`" else ""
        clear' := !owed || (clear && run.isEmpty)
        let ask := if paid != "" then paid else if !owed then "not owed" else if clear && run.isEmpty then "clear run"
          else if clear then "ASKED on " ++ " + ".intercalate run else "ASKED"
        out := s!"key {if p.simpleKeyAllowed then "saved" else "not saved"} | {ask} | NoColon {decide (NoColon t)} | behind {P957.parkKind s} | {if owed then " + ".intercalate sides else "-"}" :: out
    clear := clear'
    s := t
  return out

def wide : Array String :=
  #["a", ": ", "- ", "? ", "\n", " ", "\t", "&x ", "!t ", "|\n", "--- ", "...\n", "[b]", "\"q\"", "# c\n", "*x"]
def deep : Array String := #["a", ": ", "- ", "? ", "\n", " ", "\t"]
/-- Properties with nothing behind them, for the second property right behind the first. -/
def props : Array String := #["&x", "!t", "!", "&y", "!<u>", " ", "\n", "\t", "a: ", "- ", "? ", "--- "]

/-- The `i`-th string of `n` pieces. -/
def nth (al : Array String) (n i : Nat) : String :=
  ((List.range n).foldl (fun (s, i) _ => (al[i % al.size]! ++ s, i / al.size)) ("", i)).1

/-- Every string of `n` pieces, each before `&x` and before `&x !t`, by shard: label, count, first input. -/
def exhaust (al : Array String) (n shard shards : Nat) : List (String × Nat × String) := Id.run do
  let mut m : Std.HashMap String (Nat × String) := {}
  let mut i := shard
  while i < al.size ^ n do
    for tail in ["&x b: c", "&x !t b: c"] do
      let r := nth al n i ++ tail
      for l in steps r do
        m := m.insert l (match m[l]? with | some (k, w) => (k + 1, w) | none => (1, r))
    i := i + shards
  return m.toList.mergeSort fun a b => a.1 ≤ b.1

/-- Open levels at columns a landing can meet behind whites or tabs, each finished node on its line or closed by a break. -/
def nested : List String :=
  let levels := ["a: ", " a: ", "  a: ", " a:\n - ", " a:\n  - ", "a:\n- ", "- ", " - ", "- a: ", " - a: ", "- - ", " - - ",
    "- a:\n  - ", " ? ", " ? a\n : ", "? a\n: ", " ? - ", " - a:\n   - ", "a:\n b: ", " a:\n  b: ", "a:\n  - b: "]
  let nodes := ["b", "[b]", "\"q\"", "|\n   x\n", "|\n", "&z b", "&z", "!s", ""]
  let gaps := ["\n", " ", "\t", "\n ", "\n  ", "\n\t", "\n \t", "\n\t ", "\n  \t", "\n\t\t", "\n   ", "\n   \t", "\n# c\n\t", ""]
  levels.flatMap fun l => nodes.flatMap fun n => gaps.flatMap fun g => ["&x c: d", "&x !t c: d", "!t\n&x c: d"].map (l ++ n ++ g ++ ·)

/-- The `KeyOwed` sides at a property's landing the scanner refuses, with the refusal. -/
def refusals (r : String) : List String := Id.run do
  let mut s := scanSeed r
  for _ in List.range ((r.utf8ByteSize + 1) * 4) do
    match scanNextToken s with
    | .ok (some t) => s := t
    | .ok none => return []
    | .error e =>
      if s.flowLevel != 0 then return []
      match scanNextToken_preprocess s with
      | .ok (some (p, c)) =>
        if c != '&' && c != '!' then return []
        return (P1012.owedSides s p c).map fun k =>
          s!"key {if p.simpleKeyAllowed then "saved" else "not saved"} | behind {P957.parkKind s} | {k} | {P260.kind e}"
      | _ => return []
  return []

def tallyOf (f : String → List String) (rs : List String) : List (String × Nat × String) := Id.run do
  let mut m : Std.HashMap String (Nat × String) := {}
  for r in rs do for l in f r do
    m := m.insert l (match m[l]? with | some (k, w) => (k + 1, w) | none => (1, r))
  return m.toList.mergeSort fun a b => a.1 ≤ b.1


/-- Where the scan of a target stops, and why. -/
def stopOf (r : String) : String := Id.run do
  let mut s := scanSeed r
  for i in List.range ((r.utf8ByteSize + 1) * 4) do
    match scanNextToken s with
    | .ok (some t) => s := t
    | .ok none => return "no refusal"
    | .error e =>
      let at_ := match scanNextToken_preprocess s with
        | .ok (some (_, c)) => s!"at {repr c}"
        | .ok none => "at the end"
        | .error _ => "no landing"
      return s!"step {i}, {at_}: {P260.kind e}"
  return "no refusal"

/-- One target per side of `KeyOwed` no asked step shows, a property's key saved at it. -/
def targets : List String :=
  [" a: b\n\t&x c: d", " a: [b]\n\t&x c: d", " a: |\n   x\n\t&x c: d", " a: &z\n\t&x c: d", " ? a\n\t&x c: d", " ? a\n : b\n\t&x c: d",
    " a:\n - b\n\t&x c: d", " a:\n -\n\t&x c: d", " a:\n - &z\n\t&x c: d", " - b\n\t&x c: d",
    "a: [b] &x c: d", "a: \"q\" &x c: d", "[b] &x c: d", "[b]\n&x c: d", "a: |\n x\n &x c: d", "- |\n x\n &x c: d", "- b\n &x c: d",
    "- - b\n &x c: d", "a:\n  b: c\n &x c: d", "a: b\n  &x c: d"]

def askedBad (l : String) : Bool := (l.splitOn "ASKED").length > 1 && (l.splitOn "NoColon true").length == 1

/-- No asked step without `NoColon`, on the short strings of the wide set and on the nested levels. -/
def clean (t : List (String × Nat × String)) : Bool := !t.any fun x => askedBad x.1

#guard clean (exhaust wide 2 0 1) && clean (tallyOf steps nested)
#guard (tallyOf steps nested).any fun x => (x.1.splitOn "key saved | ASKED").length > 1

#guard targets.map stopOf ==
  ["step 3, no landing: tabInIndentation", "step 5, no landing: tabInIndentation", "step 2, at '|': tabInIndentation",
    "step 3, no landing: tabInIndentation", "step 2, no landing: tabInIndentation", "step 4, no landing: tabInIndentation",
    "step 4, no landing: tabInIndentation", "step 3, no landing: tabInIndentation", "step 4, no landing: tabInIndentation",
    "step 2, no landing: tabInIndentation", "step 4, at ']': trailingContent", "step 2, at '\\\"': trailingContent",
    "step 2, at ']': trailingContent", "step 3, at '&': invalidBareDocument", "no refusal", "no refusal",
    "step 2, at ':': invalidImplicitKey", "step 3, no landing: trailingContent", "step 5, no landing: trailingContent",
    "step 3, at ':': invalidImplicitKey"]
#guard targets.all fun r => (steps r).all fun l => !askedBad l && (l.splitOn "| ASKED").length == 1

end Tests.AdversarialInstantiation.P1017
