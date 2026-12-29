module

public import Tests.AdversarialInstantiation.ContentRestClassesPrice
public meta import Tests.AdversarialInstantiation.ContentRestClassesPrice
public meta import Tests.AdversarialInstantiation.ContentTransportsPrice

@[expose] public section

/-!
# Item 947 — the lemmas of five classes and of the two `PropDup` transports, by their final text

Each lemma of `ContentTransports.lean` added by item 947 reads a state of the scan, its preprocess and
a base step; no step of the side.  The rows read that text at every state of every scan, the refusing
state and the flow collections included.  A search, not a proof.
-/

namespace Tests.AdversarialInstantiation.P947
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

structure Row where
  /-- A base step: depth 0, the scan's step passes.  A content step among them. -/
  base : Bool
  content : Bool
  flow : Bool
  right : Bool
  c : Char
  anchor : Bool
  tag : Bool
  stay : Bool
  dir : Bool
  dup : Bool
  opn : Bool
  lvl : Bool
  tab : Bool
  /-- The park is armed: the indent check up, off column 0, or no level open. -/
  armed : Bool

/-- One row per state of the scan whose preprocess reads a character, the refusing state included. -/
def rows (r : String) : List Row := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let nxt := scanNextToken s
    match scanNextToken_preprocess s with
    | .ok (some (q, c)) =>
      let base := (match nxt with | .ok (some _) => true | _ => false) && s.flowLevel == 0
      out := out ++ [{
        base := base, content := base && P287.contentArmB s c
        flow := s.flowLevel != 0, right := decide (q.currentIndent < (q.col : Int)), c := c
        anchor := P287.anchorLastB s, tag := P287.tagLastB s, stay := P917.stayPropB s
        dir := s.allowDirectives, dup := P287.propDupB s q c
        opn := P287.openPropB q && !s.allowDirectives
        lvl := q.indents.any fun e => e.column == (q.col : Int), tab := P935.tabB s q
        armed := s.needIndentCheck || s.col != 0 || decide (s.currentIndent < 0) }]
    | _ => pure ()
    match nxt with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- Reach then refuters, per lemma. -/
def preds : List (Row → Bool) :=
  [ -- 0–3 `propDup_of_last`: every state right of the level, `&` behind an anchor, `!` behind a tag
    fun x => x.right && x.c == '&' && x.anchor, fun x => x.right && x.c == '&' && x.anchor && !x.dup,
    fun x => x.right && x.c == '!' && x.tag, fun x => x.right && x.c == '!' && x.tag && !x.dup,
    -- 4–5 `propOpen_down_of_stayProp`: every base step behind `StayProp`, either side of the level
    fun x => x.base && x.stay, fun x => x.base && x.stay && !x.opn,
    -- 6–7 `right_of_directives`: every base step with the flag up
    fun x => x.base && x.dir, fun x => x.base && x.dir && !x.right,
    -- 8–9 `level_of_left`: every base step at or left of the level
    fun x => x.base && !x.right, fun x => x.base && !x.right && !x.lvl,
    -- 10–11 `ContentStep.ne_hash`: every content step
    fun x => x.content, fun x => x.content && x.c == '#',
    -- 12 `not_underRun_of_right`'s text, a content step right of the level under a floor: the lemma
    -- concludes `False`, so no row can reach it; 13–14 its premise, every depth-0 state is armed
    fun x => x.content && x.right && x.tab,
    fun x => !x.flow, fun x => !x.flow && !x.armed,
    -- 15–16 the two transports' text inside a flow collection
    fun x => x.flow && x.right && ((x.c == '&' && x.anchor) || (x.c == '!' && x.tag)),
    fun x => x.flow && x.right && ((x.c == '&' && x.anchor) || (x.c == '!' && x.tag)) && !x.dup ]

/-- (accepted, refused) rows per reading. -/
def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

/-! The pins, one tally per population, (accepted, refused) per reading of `preds`.  A search.

* 0–3, 15–16: no refuter of the two transports, inside a flow collection either (reached there on
  `P928.flowPop` alone, at refused inputs).  `P931.extra` and `P929.dedent` do not reach the text.
* 4–5: `PropOpen` with the flag down stands behind every base step behind `StayProp`.
* 6–7: the flag is up at one base step per input, the seed's, and its landing is right of the level.
* 8–9: a level stands at the column of every base step at or left of the level; `P929.dedent` and
  `P928.flowPop` hold no such step.
* 10–11: no content step is at a `#`.
* 12: (0, 0) in every population, by necessity: the lemma concludes `False`.  13–14: its premise,
  every depth-0 state is armed. -/

#guard tally P918.pop2 ==
  [(22, 944), (0, 0), (0, 944), (0, 0), (225, 340), (0, 0), (3307, 7445), (0, 0), (1773, 2835), (0, 0), (15147, 28416),
  (0, 0), (0, 0), (24945, 49638), (0, 0), (0, 0), (0, 0)]

#guard tally P926.pop ==
  [(320, 3940), (0, 0), (560, 3540), (0, 0), (6400, 4015), (0, 0), (13760, 25720), (0, 0), (7970, 9775), (0, 0),
  (76020, 100185), (0, 0), (0, 0), (121000, 178775), (0, 0), (0, 0), (0, 0)]

#guard tally (P918.pop 3) ==
  [(0, 553), (0, 0), (24, 1848), (0, 0), (24, 1135), (0, 0), (8597, 11401), (0, 0), (385, 3026), (0, 0), (26616, 32886),
  (0, 0), (0, 0), (36559, 50239), (0, 0), (0, 0), (0, 0)]

#guard tally P931.extra ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (9, 0), (0, 0), (28, 27), (0, 0), (5, 0), (0, 0), (112, 43), (0, 0), (0, 0), (179, 91),
  (0, 0), (0, 0), (0, 0)]

#guard tally P929.dedent ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (18, 19), (0, 0), (0, 0), (24, 31),
  (0, 0), (0, 0), (0, 0)]

#guard tally P928.flowPop ==
  [(0, 1740), (0, 0), (0, 2380), (0, 0), (0, 0), (0, 0), (1725, 15915), (0, 0), (0, 0), (0, 0), (250, 7310), (0, 0),
  (0, 0), (2745, 35055), (0, 0), (0, 4120), (0, 0)]

#guard tally P945.extra ==
  [(2, 9), (0, 0), (2, 3), (0, 0), (6, 12), (0, 0), (58, 47), (0, 0), (9, 14), (0, 0), (114, 118), (0, 0), (0, 0),
  (169, 185), (0, 0), (0, 0), (0, 0)]

/-! ## The skeleton, off the library lemmas: one goal left open

A reduction in the test tree.  Nothing is paid: `AboveLeft` (item 948) is a hypothesis, and the side
is claimed by no census row. -/

open L4YAML.Proofs.Serialization.TraceOf.ContentTransports in
/-- The side off item 947's seven lemmas and `P945.AboveLeft`, unproved. -/
lemma sides_of_aboveLeft {input : String} (hl : P945.AboveLeft input) : SideContentRest input :=
  P937.sides_of_rest
    { stayProp := fun _ _ _ _ A R h => R.2.2.2.1 (propOpen_down_of_stayProp A.1 A.2.2.1 h)
      underRun := fun _ _ _ _ A R hU => by
        obtain ⟨m, sp_scan, sp_prep, sp_mid, -, -, -, hfl, -, h₁, h₂, hssl, h0, hu⟩ := id hU
        exact not_underRun_of_right A.1.2.2.1 A.1.2.1 A.2.2.1 A.2.2.2.2.2.1 R.1 hfl h₁ h₂ hssl h0 hu
      anchor := fun _ _ _ A R h =>
        R.2.2.1 (propDup_of_last A.1.2.2.1 A.2.2.1 R.1 (.inl ⟨rfl, h⟩))
      tag := fun _ _ _ A R h =>
        R.2.2.1 (propDup_of_last A.1.2.2.1 A.2.2.1 R.1 (.inr ⟨rfl, h⟩))
      propUnderRun := fun _ _ _ _ A R _ _ hU => by
        obtain ⟨m, sp_scan, sp_prep, sp_mid, hfl, h₁, h₂, hssl, h0, hu⟩ := id hU
        exact not_underRun_of_right A.1.2.2.1 A.1.2.1 A.2.2.1 A.2.2.2.2.2.1 R.1 hfl h₁ h₂ hssl h0 hu
      directives := fun _ _ _ _ A h_left h_dir => by
        have := right_of_directives A.1 A.2.2.1 h_dir
        omega
      noRealPrev := fun _ _ _ _ A h_left h_nr h_na =>
        h_na (hl _ _ _ _ A h_left (P945.propLast_of_noRealPrev A h_nr) h_nr)
      noLevel := fun _ _ _ _ A h_left h_no => by
        rw [level_of_left A.1.2.2.1 A.1.2.1 A.2.2.1 h_left] at h_no
        cases h_no }

end Tests.AdversarialInstantiation.P947
