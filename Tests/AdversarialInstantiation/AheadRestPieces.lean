module

public import Tests.AdversarialInstantiation.AheadRestScan
public meta import Tests.AdversarialInstantiation.AheadRestScan

@[expose] public section

/-!
# `SideAheadRest` by route A: the predictions of its two items, and their pieces

The pieces: 1 `NoColon` gives `ColonKey` (`colonKey_of_noColon`, built); 2 `NoColon` rides the scalar's step; 3 it rides a
second property's step; 4 the side's premises give it at a property that saves its key; 5 at a second property; 6 the side.
Predictions, written before any instrument or build of this file.  No statement changes in either item.

First item (pieces 1-3, stop 150):

* P1: pieces 2 and 3 take at most 55 lines, one shared lemma for the step and one reading of each kind of content; with piece 1
  at most 105.
* P2: no premise beyond the scan's path: the indent check and the key flag are down behind a property
  (`park_kind_of_prefix`), so the landing keeps the stack and the key.
* P3: `NoColon` pays the two sides already paid: `sideAheadValue` and `sideAheadSeq`, 176 lines together, are at most 60
  over the pieces, and the library does not grow.
* P4: no side is closed and no pin of `TraceSidesCensus` moves (21 of 25); no `native_decide` site is added.

Second item (pieces 4-6, stop 150):

* Q1: piece 4 has no counterexample over an exhaustive set of short inputs, with `Depth0`, `TFrames0` and `PropColonKey`
  dropped from its premise (they are no Booleans): `NoColon` holds behind every property that saves its key on `KeyOwed`,
  off `PropValueStep` and `PropSeqStep`.
* Q2: of the sides of `KeyOwed` no row has shown at such a property, one is reached: a mapping level's column behind a tab
  (` a: b⏎⇥&x c: d`), paid by the tab.  `SeqTop` is reached only at `PropSeqStep`.  `OpenFinished`, the park at a line's
  start, the landing at or left of the level, a mapping level's column on the park's own line, and the later line are not.
* Q3: a second property on the first one's line has `NoColon` behind it wherever the side asks it, and the first one had it:
  no step has a clear run and `PropRunOwed` with it.
* Q4: pieces 4-6 take at most 140 lines, piece 4 at most 90 of them; the side is closed at every input by a term in
  `TraceSides`' field, 22 of 25, with no hypothesis and no caller's premise.

Read, provisional until repeated on the integration base.  First item: pieces 2 and 3 are 51 lines (`noColon_content`, `prop_step`,
`aheadFree_of_noColon`, `noColon_prop`), 97 with piece 1; `sideAheadValue` and `sideAheadSeq` over them 17.

Scored: P1 HELD.  P2 HELD for the callers, REFUTED on its lemma: the two flags are premises of the pieces, handed by the
property's own step (`prop_step`), not by `park_kind_of_prefix`.  P3 HELD in the draft (114 lines for 176).  P4: no site is new
to the tree, but `sideAheadValue` inherits 18 it did not have, all of `sideAheadSeq`'s; the pins are read when it lands.

Second item, `exhaust` (every string of up to 5 pieces of `wide`, of 5 to 7 of `deep`, of 3 to 5 of `props`, each before `&x` and
before `&x !t`; read twice, byte-identical) and `nested`: no asked step is without `NoColon`.  The unseen sides (`targets`): behind a tab at
an open level's column the scanner refuses the landing (`tabInIndentation`); behind a node on its line, the node's own step
or the landing (`trailingContent`); behind a finished node off every level, the step (`invalidBareDocument`).

Scored: Q1 HELD on these sets.  Q2 REFUTED on the one side it had reached: no landing stands on a mapping level's column behind a
tab; HELD on the rest.  Q3 HELD: no second property is asked on `PropRunOwed` behind a clear one.  Q4: a price, nothing built.

Item 1012 is the first item, item 1017 the second.  The sites `sideAheadValue` takes on with the pieces, all in `sideAheadSeq`'s
profile already (`L4YAML/Proofs/`, line, uses): `Production/ScalarProduction.lean` `isPlainSafe_not_newline` 886, 887;
`Scanner/ScannerPlainContent.lean` `noColonSpaceProp_space` 113, `noSpaceHashProp_space` 120, `noFlowIndicatorsProp_space` 127,
`getLast_append_space` 165, `head_space` 180; `Scanner/ScannerPlainScalar.lean` `canStart_not_whitespace` 191 (3),
`canStart_not_linebreak` 201 (3); `Scanner/ScannerProofs.lean` `isFlowIndicator_implies_isIndicator` 147 (5): 18.  Before, by
`#print axioms`: `sideAheadValue` the standard three and `consumeNewline_line_succ` 1715, 1718; `sideAheadSeq` those and the 18.

Item 1017's own predictions, off the definitions, before any build of pieces 4-6:

* T1: pieces 4-6 read the scan's path, the flow level and the step alone.  `Depth0`, `TFrames0`, `PropColonKey`, `¬ PropValueStep`
  and `¬ PropSeqStep` are not used: on the last two `NoColon` holds by its own disjuncts.
* T2: the induction is on the path.  A property that saves no key stands behind a property on its line (`park_kind_of_prefix`,
  `nodeRest_of_prefix`), and that one's step was itself asked, or cleared.
* T3: behind a cleared property `PropRunOwed` is refuted by the scanner's own checks at the second one: the run full, the kind
  twice, no character between (`propertyFollowerOk`).  No fact of the frames is needed.
* T4: at a saved key each side of `KeyOwed` is a tab, the `---`'s line, the value's line, the sequence's column, or refuted; none
  asks for a fifth disjunct of `NoColon`.
* T5: at most 150 lines, piece 4 at most 95 of them.  If it passes 150 the draft stops there and is reported, not split.
* T6: no `native_decide` is written; the profile is `sideAheadSeq`'s and what `nodeRest_of_prefix` already carries.
-/

namespace Tests.AdversarialInstantiation.P1012P
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Tests.AdversarialInstantiation.P1012S

/-- `NoColon` rides a content step on its line that keeps the key's position. -/
lemma noColon_content {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c)
    (h_ok : scanNextToken s = .ok (some t)) (hl : p.line = s.line) (hl' : t.line = p.line)
    (hk : t.simpleKey.pos = p.simpleKey.pos) (h : NoColon s) : NoColon t := by
  obtain ⟨hi, hs⟩ := preprocess_of_line_eq hp hl
  have hk : t.simpleKey.pos = s.simpleKey.pos := by rw [← hs ha]; exact hk
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  have e1 : t.implicitValueLine = s.implicitValueLine := by
    rw [ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2,
      ← StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp]; split <;> rfl
  have e2 : t.docStartLine = s.docStartLine := by
    rw [ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ hc.2.2,
      ← StreamAccum.preprocess_preserves_docStartLine _ _ _ hp]; split <;> rfl
  have e3 : t.indents = s.indents := by
    rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2,
      ← hi ((bundle_of_prefix path).cf.floor hn)]; split <;> rfl
  unfold NoColon at h ⊢
  rw [e1, e2, hl', hl, scanNextToken_input hcorr h_ok, hk]
  exact h.imp_right (·.imp_right (·.imp_left (·.of_eq e3 (by rw [hk]))))

/-- What a base property's step leaves: the key and the line of its landing, the indent check and the key flag down. -/
lemma prop_step {s p t : ScannerState} {c : Char} (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!') :
    t.simpleKey = p.simpleKey ∧ t.line = p.line ∧ t.needIndentCheck = false ∧ t.simpleKeyAllowed = false := by
  have hk := StreamAccum.preprocess_some_peek hp
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  obtain ⟨f1, f2⟩ := dispatchContent_prop_flags (by split <;> exact hk) hc.2.2 hcc
  have f3 := StreamAccum.preprocess_nic_false_of_noflow _ _ _ hp hf
  refine ⟨?_, ?_, by rw [f1]; split <;> exact f3, f2⟩ <;> rcases hcc with rfl | rfl
  · rw [(StreamAccum.dispatchContent_anchor_simpleKey hc.2.2).1, StreamAccum.allowDirectives_update_simpleKey]
  · rw [(StreamAccum.dispatchContent_tag_simpleKey hc.2.2).1, StreamAccum.allowDirectives_update_simpleKey]
  · rw [(PropsRunLineCoupling.dispatchContent_anchor_line_nic (by split <;> exact hk) hc.2.2).1]; split <;> rfl
  · rw [(PropsRunLineCoupling.dispatchContent_tag_line_nic (by split <;> exact hk) hc.2.2).1]; split <;> rfl

/-- Piece 2: `NoColon` behind a property's step gives `PropAheadFree`. -/
lemma aheadFree_of_noColon {input : String} {sp : SurfPos} {s : ScannerState} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false) (h : NoColon s) :
    PropAheadFree sp s := by
  intro p c t hp hc h_ok _ _ hno
  unfold PropOwed at hno
  simp only [not_or, ne_eq, Decidable.not_not, Nat.not_lt] at hno
  obtain ⟨h1, -, h3, h4, h5, hl1, hl2, -, -⟩ := hno
  have hl0 : p.line = s.line := Nat.le_antisymm hl2 (preprocess_line_ge hp)
  refine colonKey_of_noColon ((bundle_of_prefix path).step h_ok) ?_ (noColon_content path hn ha hp hc h_ok hl0 hl1 ?_ h)
  · rw [ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2, ← h0,
      ← StreamAccum.preprocess_preserves_flowLevel _ _ _ hp]; split <;> rfl
  · rw [(StreamAccum.dispatchContent_value_key_facts hc.2.2 h1 h3 h4 h5).1.2.2, StreamAccum.allowDirectives_update_simpleKey]

/-- Piece 3: `NoColon` rides a second property on the first one's line. -/
lemma noColon_prop {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!')
    (h_ok : scanNextToken s = .ok (some t)) (hln : p.line = s.line) (h : NoColon s) : NoColon t :=
  have hk := prop_step h0 hp hc hcc
  noColon_content path hn ha hp hc h_ok hln hk.2.1 (congrArg _ hk.1) h

/-- `sideAheadValue` over the pieces. -/
lemma sideAheadValue' (input : String) : SideAheadValue input := by
  intro sc s' B h0 ⟨p, c, hp, hc, hcc, hv, _⟩
  obtain ⟨-, hl, hn, ha⟩ := prop_step B.2.1 hp hc hcc
  refine aheadFree_of_noColon (B.2.2.1.step B.1) h0 hn ha (.inl ?_)
  rw [ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2, hl, ← hv]
  split <;> rfl

/-- `sideAheadSeq` over the pieces. -/
lemma sideAheadSeq' (input : String) : SideAheadSeq input := by
  intro sc s' B h0 ⟨p, c, hp, hc, hcc, hs, top, ht, hq, htc⟩
  obtain ⟨hk, -, hn, ha⟩ := prop_step B.2.1 hp hc hcc
  refine aheadFree_of_noColon (B.2.2.1.step B.1) h0 hn ha (.inr (.inr (.inl ?_)))
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, B.2.1]; rfl
  have hi : s'.indents = p.indents := by
    rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2]; split <;> rfl
  unfold StreamAccum.SeqTopKey
  rw [hi, ht, hk, (preprocess_saved_key_post hs hf hp).2.2]
  simp [hq, htc]

/-! ### The second item's statements, instantiated before their proof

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

end Tests.AdversarialInstantiation.P1012P
