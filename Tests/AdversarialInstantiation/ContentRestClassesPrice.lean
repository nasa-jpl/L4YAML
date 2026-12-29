module

public import Tests.AdversarialInstantiation.ContentTransportsRows
public meta import Tests.AdversarialInstantiation.ContentTransportsPrice

@[expose] public section

/-!
# Item 945 — the eight classes left of `SideContentRest`, priced

Per class of `P935.Rest`: the reach of its text, the producer of `contentOwed_of_frames0` that stands
behind every step, and the premises of the lemma route that would close it.  A search over the
populations, not a proof; the skeleton at the end is a reduction, and nothing here is claimed paid.
-/

namespace Tests.AdversarialInstantiation.P945
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- Rows aimed at the four texts no population reaches, and at the edges of the four it does. -/
def extra : List String :=
  [ -- a tab under a floor, behind a park and behind a property
    "a:\n\tb", "a:\n \tb", "- a\n\tb", "a: &x\n\tb", "a: &x\n\t!t b", "a:\n  b:\n \tc", "a: &x\n \t*x",
    "- &x\n\t&y c", "a: &x\n\t\"b\"", "a:\n\t# c\n  b", "a: !t\n\t\tb", "a:\n  b: &x\n\tc", "- - &x\n \t!t b",
    "a:\t&x\n\tb", "? &x\n\tb", "a: &x\n\t&y b: c", "a:\n\t- b", "a: &x\n  \tb", "a: &x\n\t",
    -- content behind a directive, a marker, the seed
    "%YAML 1.2\n---\na", "a\n...\nb", "a: b\n...\nc: d", "...\na", "%YAML 1.2\n--- &x\na", "a: &x\n...\n!t b",
    "--- &x\n...\nb", "&x\n...\n&y", "a\n...\n  b", "\uFEFFa", "# c\n&x a", "a: b\n... \n&x c", "- a\n...\n- b",
    "%TAG ! tag:x,2000:\n---\n!a b", "a: &x\n---\nb", "...\n...\n&x a", "a:\n  b\n...\n  c", "&x", "!t", "*x",
    -- a landing at or left of the level with no level at its column
    "a: b\n c", "a:\n    b: c\n  d: e", "- a\n b", "a:\n  - b\n c", "a:\n    &x b\n  &y c", "a: &x\n !t b",
    "  a: &x\n b", "a:\n   b: &x\n  c", "- - a\n b", "a:\n  b:\n    c: &x\n   d", "  a\nb", "  &x a\n !t b",
    -- a property on the landing's line
    "&x a", "&x &y a", "a: &x b", "- &x !t b", "? &x a", "&x\n&y a", "a:\n  &x b: c\n  !t d: e", "- &x\n- !t\n",
    "a: &x\nb: !t\nc", "&x a: &y b", "- &x a: !t b", "a: b\n&x c: &y d", "&x\ta", "- &x - a",
    -- a landing behind a dangling property
    "a: b\n&x\n  !t c", "a: b\n&x\n  c", "a: b\n&x !t\n  c: d", "a: b\n&x c", "a: b\n&x !t c", "a: b\n&x *y",
    "a: b\n&x &y c", "a: b\n&x # c\n  d", "a: b\n&x !t &y c", "- a\n&x b", "a: b\n!t\n  &x c", "a: b\n&x\tc",
    -- a second property of the kind
    "!t !u a", "a: &x\n  &y b", "a: !t\n  !u b: c", "&x\n  &y a", "- &x &y", "&x\t&y a", "a: &x\n  &y", "!\n! :",
    "&a\n&b c: d", "a: &x !t\n  &y", "a: !t\n  !u", "- !t\n  !u b", "? &x\n  &y b", "a: &x\n\n  &y b: c" ]

structure Row where
  /-- A content step of the side: depth 0 on both ends, behind no node, the scan's step passes. -/
  step : Bool
  flow : Bool
  right : Bool
  c : Char
  /-- The landing is on the park's line; the preprocess kept the levels; the park is armed. -/
  sameLine : Bool
  kept : Bool
  armed : Bool
  /-- The park: directives flag, `StayProp`, `AnchorLast`, `TagLast`, `PropLast`. -/
  dir : Bool
  stay : Bool
  anchor : Bool
  tag : Bool
  last : Bool
  /-- The decider's under-run conjunct fails (item 857). -/
  tab : Bool
  /-- The five producers right of the level, in the fold's order. -/
  body : Bool
  dup : Bool
  opn : Bool
  ex : Bool
  al : Bool
  /-- Behind the preprocess: `RealPrev`, `PropAbove`, no real token, a level at the column, the indent
  check still armed, the level right of the column, more than the sentinel. -/
  realPrev : Bool
  above : Bool
  noReal : Bool
  lvl : Bool
  nic : Bool
  over : Bool
  deep : Bool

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
      out := out ++ [{
        step := (match nxt with | .ok (some t) => t.flowLevel == 0 | _ => false) && s.flowLevel == 0 &&
          P287.contentArmB s c && !P269.nodeLastB s
        flow := s.flowLevel != 0, right := decide (q.currentIndent < (q.col : Int)), c := c
        sameLine := q.line == s.line, kept := q.indents.size == s.indents.size
        armed := s.col != 0 || decide (s.currentIndent < 0)
        dir := s.allowDirectives, stay := P917.stayPropB s, anchor := P287.anchorLastB s
        tag := P287.tagLastB s, last := P281.propLastB s, tab := P935.tabB s q
        body := P287.stayRunB q && c != '&' && c != '!' && !s.allowDirectives
        dup := P287.propDupB s q c, opn := P287.openPropB q && !s.allowDirectives
        ex := P287.propExcessB s q c, al := P287.aliasOnPropB s q c
        realPrev := P287.realPrevB q, above := P287.propAboveB q
        noReal := (prevRealIdx? q.tokens q.tokens.size).isNone
        lvl := q.indents.any fun e => e.column == (q.col : Int)
        nic := q.needIndentCheck, over := decide ((q.col : Int) < q.currentIndent)
        deep := q.indents.size > 1 }]
    | _ => pure ()
    match nxt with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- The readings, in the order of the pins. -/
def preds : List (Row → Bool) :=
  let R := fun (x : Row) => x.step && x.right
  let L := fun (x : Row) => x.step && !x.right
  let prop := fun (x : Row) => x.c == '&' || x.c == '!'
  let none := fun (x : Row) => !x.body && !x.dup && !x.opn && !x.ex && !x.al
  [ -- 0–3 `anchor`: reach; `PropDup` fails; then the same at every state right of the level (no step asked)
    fun x => R x && x.c == '&' && x.anchor, fun x => R x && x.c == '&' && x.anchor && !x.dup,
    fun x => x.right && x.c == '&' && x.anchor, fun x => x.right && x.c == '&' && x.anchor && !x.dup,
    -- 4–7 `tag`, the same
    fun x => R x && x.c == '!' && x.tag, fun x => R x && x.c == '!' && x.tag && !x.dup,
    fun x => x.right && x.c == '!' && x.tag, fun x => x.right && x.c == '!' && x.tag && !x.dup,
    -- 8–14 `stayProp`: reach; the landing crossed a line; `PropOpen ∧ ¬ directives` fails; `StayBody`
    -- holds; at a property's character; `PropDup` holds; the reach at every state (no step asked)
    fun x => R x && x.stay, fun x => R x && x.stay && !x.sameLine, fun x => R x && x.stay && !x.opn,
    fun x => R x && x.stay && x.body, fun x => R x && x.stay && prop x, fun x => R x && x.stay && x.dup,
    fun x => x.right && !x.flow && x.stay,
    -- 15–20 `noRealPrev`: reach; `PropAbove` fails; no real token; the park's last token is no
    -- property; the landing is on the park's line; the preprocess popped a level
    fun x => L x && !x.realPrev, fun x => L x && !x.realPrev && !x.above, fun x => L x && x.noReal,
    fun x => L x && !x.realPrev && !x.last, fun x => L x && !x.realPrev && x.sameLine,
    fun x => L x && !x.realPrev && !x.kept,
    -- 21–24 the four never-met texts: `underRun`, `propUnderRun`, `directives`, `noLevel`
    fun x => R x && x.tab, fun x => R x && (prop x || x.c == '*') && x.last && x.tab,
    fun x => L x && x.dir, fun x => L x && !x.lvl,
    -- 25–30 the premises of their lemma routes, at a step: the park is not armed (column 0, a level
    -- open); the indent check is still armed behind the preprocess; the level is right of the landing;
    -- directives allowed with a level open; the character is `#`; a step at or left of the level at all
    fun x => x.step && !x.armed, fun x => x.step && x.nic, fun x => x.step && x.over,
    fun x => x.step && x.dir && x.deep, fun x => x.step && x.c == '#', fun x => L x,
    -- 31 a step in a reached right-of-level text (`stayProp`, `anchor`, `tag`) behind none of the five producers
    fun x => R x && (x.stay || (x.c == '&' && x.anchor) || (x.c == '!' && x.tag)) && none x ]

/-- (accepted, refused) rows per reading. -/
def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

/-! The pins, one tally per population, (accepted, refused) per reading of `preds`.  A search.

* 0–7: `PropDup` stands behind every second anchor and every second tag right of the level, at a step
  of the side and at every state (the refusing state and the flow collections included).
* 8–14: the landing behind `StayProp` is on the park's line and `PropOpen` with the flag down stands
  behind every step; `StayBody` stands behind a part of them, `PropDup` behind none.
* 15–20: at or left of the level with no `RealPrev`, `PropAbove` holds; a real token is there, the
  park's last token is a property, the landing crossed a line and the preprocess popped no level.
* 21–24: the four texts no step reaches, the new rows included: vacuous by search.
* 25–29: the premises their lemma routes read never fail at a step.  30: the steps at or left of
  the level.  31: no step of a reached right-of-level text is behind none of the five producers. -/

#guard extra.length ==
  91

#guard (extra.filter (P869.cls · == 0)).length ==
  43

#guard tally P918.pop2 ==
  [(22, 812), (0, 0), (22, 944), (0, 0), (0, 922), (0, 0), (0, 944), (0, 0), (225, 340), (0, 0), (0, 0), (63, 117),
  (0, 0), (0, 0), (225, 1550), (405, 1134), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1071, 2394), (0, 0)]

#guard tally P926.pop ==
  [(320, 2980), (0, 0), (320, 3940), (0, 0), (560, 3380), (0, 0), (560, 3540), (0, 0), (6400, 4015), (0, 0), (0, 0),
  (1800, 1755), (1620, 495), (0, 0), (6400, 8815), (3150, 3600), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6300, 8370), (0, 0)]

#guard tally (P918.pop 3) ==
  [(0, 273), (0, 0), (0, 553), (0, 0), (24, 1617), (0, 0), (24, 1848), (0, 0), (0, 1135), (0, 0), (0, 0), (0, 0),
  (0, 1111), (0, 0), (24, 3208), (44, 690), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (44, 780), (0, 0)]

#guard tally P931.extra ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (9, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0)]

#guard tally P929.dedent ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (4, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0)]

#guard tally P928.flowPop ==
  [(0, 0), (0, 0), (0, 1740), (0, 0), (0, 0), (0, 0), (0, 2380), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0)]

#guard tally extra ==
  [(2, 5), (0, 0), (2, 9), (0, 0), (2, 2), (0, 0), (2, 3), (0, 0), (5, 12), (0, 0), (0, 0), (2, 4), (0, 3), (0, 0),
  (6, 20), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 2), (0, 0)]

-- The walk of the side stops at no step of the new rows either.
#guard (P914.hist extra).map (fun e => (e.1, e.2.1)) ==
  []

/-! ## The skeleton: what the side owes with the eight classes read off the tree

Five classes close off lemmas already on the tree, with glue only (`stayProp`, `underRun`,
`propUnderRun`, `directives`, `noLevel`); `anchor`, `tag` and `noRealPrev` are named open goals.  A
reduction in the test tree: no library line, nothing claimed paid. -/

open L4YAML.Proofs.Serialization.TraceOf.ContentTransports L4YAML.Proofs.CouplingBridge

/-- OPEN.  A second anchor right of the level is `PropDup`: `AnchorLast` carried across the preprocess. -/
def DupAnchor (input : String) : Prop :=
  ∀ sc s' p, P918.At input sc s' p '&' → p.currentIndent < (p.col : Int) → AnchorLast sc → PropDup sc p '&'

/-- OPEN.  The same for a second tag. -/
def DupTag (input : String) : Prop :=
  ∀ sc s' p, P918.At input sc s' p '!' → p.currentIndent < (p.col : Int) → TagLast sc → PropDup sc p '!'

/-- OPEN.  At or left of the level behind a park that ends in a property, the property is on an earlier
line. -/
def AboveLeft (input : String) : Prop :=
  ∀ sc s' p c, P918.At input sc s' p c → (p.col : Int) ≤ p.currentIndent → PropLast sc → ¬ RealPrev p →
    PropAbove p

/-- `stayProp`: item 810's landing lemma and item 937's flag lemma.  Route compiles, not a payment. -/
lemma stayProp_closed {input : String} {sc s' p : ScannerState} {c : Char}
    (A : P918.At input sc s' p c) (R : P918.Right sc p c) (h : StayProp sc) : False := by
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, _, _, _, h_ls⟩ := id A.1.2.2.2.2.1
  exact R.2.2.2.1 ⟨propOpen_of_stayProp A.1.1 A.1.2.1 A.2.2.1 h_corr h_ls h,
    allow_false_of_propLast A.1.2.2.1 h.1⟩

/-- A content step's character is no `#`.  Route compiles, not a payment. -/
lemma noHash {p s' : ScannerState} {c : Char} (h_c : ContentStep p s' c) : c ≠ '#' := by
  rintro rfl
  have h := h_c.2.2
  unfold scanNextToken_dispatchContent at h
  simp [CharPredicates.canStartPlainScalarBool, CharPredicates.isIndicatorBool] at h

/-- The two under-run classes: the park is armed, so the landing is left of the floor, which right of
the level it is not.  Route compiles, not a payment. -/
lemma underRun_closed {input : String} {sc s' p : ScannerState} {c : Char} {m : Nat}
    {sp_scan sp_prep sp_mid : SurfPos} (A : P918.At input sc s' p c) (R : P918.Right sc p c)
    (hfl : L4YAML.Proofs.PreprocessIndentStable.IndentFloor sc m) (h₁ : ScannerSurfCorr sc sp_scan)
    (h₂ : ScannerSurfCorr p sp_prep) (hssl : SSLComments sp_scan sp_mid) (h0 : sp_mid.col = 0)
    (hu : L4YAML.Proofs.FlowIndexLift.WhiteRunUnderRun m sp_mid sp_prep) : False := by
  obtain ⟨B, -, h_pre, -, -, h_c, -⟩ := A
  have h_arm : 0 < sc.col ∨ sc.currentIndent < 0 := by
    rcases armed_of_prefix B.2.2.1 B.2.1 with h | h | h
    · rw [hfl.1] at h; cases h
    · exact .inl h
    · exact .inr h
  have h_lt := underRun_col hfl h₁ h₂ hssl h0 hu h_pre (noHash h_c) h_arm
  have h_right := R.1
  rcases L4YAML.Proofs.StreamAccum.preprocess_indents_or_underIndent h_pre
      (fun ⟨h, hb⟩ => by rw [h_c.not_boundary h] at hb; cases hb) with h | h
  · have := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq h
    unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf at h_lt
    omega
  · omega

/-- `directives`: the flag up, no level is open, so no landing is at or left of the level.  Route
compiles, not a payment. -/
lemma directives_closed {input : String} {sc s' p : ScannerState} {c : Char}
    (A : P918.At input sc s' p c) (h_left : (p.col : Int) ≤ p.currentIndent)
    (h_dir : sc.allowDirectives = true) : False := by
  obtain ⟨_, _, sp, _, _, _, _, _, h_corr, _, h_e, h_base, h_mono, _⟩ := id A.1.2.2.2.2.1
  have h_pre := A.2.2.1
  have h_nil := levelsOf_eq_nil_iff.mp (h_e h_dir)
  have h_sz : sc.indents.size ≤ 1 := by
    have := congrArg List.length h_nil
    simp only [List.length_drop, Array.length_toList, List.length_nil] at this
    omega
  have h_ind := L4YAML.Proofs.StreamAccum.preprocess_indents_of_size_le_one h_sz h_pre
  have := (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base).currentIndent_of_size_le_one
    (by rw [h_ind]; exact h_sz)
  omega

/-- `noLevel`: behind the preprocess the level is at or left of the landing, so at the landing.  Route
compiles, not a payment. -/
lemma noLevel_closed {input : String} {sc s' p : ScannerState} {c : Char}
    (A : P918.At input sc s' p c) (h_left : (p.col : Int) ≤ p.currentIndent)
    (h_no : (p.indents.any fun e => e.column == (p.col : Int)) = false) : False := by
  obtain ⟨B, -, h_pre, -⟩ := A
  have b := bundle_of_prefix B.2.2.1
  have h_nic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
    (by unfold ScannerState.inFlow; rw [B.2.1]; rfl) h_pre
  have h_le := (L4YAML.Proofs.ColFloor.preprocess_colfloor h_pre b.cf b.base).floor h_nic
  have h_eq : p.currentIndent = (p.col : Int) := by omega
  have h_pos : 0 < p.indents.size := by
    rcases Nat.eq_zero_or_pos p.indents.size with h | h
    · have : p.currentIndent = -1 := by
        unfold ScannerState.currentIndent; rw [Array.eq_empty_of_size_eq_zero h]; rfl
      omega
    · exact h
  rw [L4YAML.Proofs.IndentStackMono.currentIndent_eq_last h_pos] at h_eq
  have := Array.any_eq_false.mp h_no (p.indents.size - 1) (by omega)
  simp [h_eq] at this

/-- `noRealPrev`'s park ends in a property: a real last token that is none rides the preprocess.  Route
compiles, not a payment. -/
lemma propLast_of_noRealPrev {input : String} {sc s' p : ScannerState} {c : Char}
    (A : P918.At input sc s' p c) (h_nr : ¬ RealPrev p) : PropLast sc := by
  obtain ⟨B, -, h_pre, -, -, h_c, -⟩ := A
  obtain ⟨h_sz, h_ph⟩ := lastReal_of_prefix B.2.2.1
    ((L4YAML.Proofs.ScanStrictCoupling.preprocess_some_directivesPresent h_pre).symm.trans h_c.1)
  have hb : sc.tokens.back? = some sc.tokens[sc.tokens.size - 1]! := by
    rw [Array.back?_eq_getElem?, getElem!_pos _ _ (by omega), Array.getElem?_eq_getElem (by omega)]
  refine ⟨_, hb, ?_⟩
  cases h : sc.tokens[sc.tokens.size - 1]!.val.isNodeProperty with
  | true => rfl
  | false => exact absurd (preprocess_realPrev (RealLast.prev ⟨_, hb, h_ph, h⟩) h_pre) h_nr

/-- The side off three open goals: a reduction, the three hypotheses unproved. -/
lemma sides_of_goals {input : String} (ha : DupAnchor input) (ht : DupTag input) (hl : AboveLeft input) :
    SideContentRest input :=
  P937.sides_of_rest
    { stayProp := fun _ _ _ _ A R h => stayProp_closed A R h
      underRun := fun _ _ _ _ A R hU => by
        obtain ⟨m, sp_scan, sp_prep, sp_mid, -, -, -, hfl, -, h₁, h₂, hssl, h0, hu⟩ := id hU
        exact underRun_closed A R hfl h₁ h₂ hssl h0 hu
      anchor := fun _ _ _ A R h => R.2.2.1 (ha _ _ _ A R.1 h)
      tag := fun _ _ _ A R h => R.2.2.1 (ht _ _ _ A R.1 h)
      propUnderRun := fun _ _ _ _ A R _ _ hU => by
        obtain ⟨m, sp_scan, sp_prep, sp_mid, hfl, h₁, h₂, hssl, h0, hu⟩ := id hU
        exact underRun_closed A R hfl h₁ h₂ hssl h0 hu
      directives := fun _ _ _ _ A h_left h_dir => directives_closed A h_left h_dir
      noRealPrev := fun _ _ _ _ A h_left h_nr h_na =>
        h_na (hl _ _ _ _ A h_left (propLast_of_noRealPrev A h_nr) h_nr)
      noLevel := fun _ _ _ _ A h_left h_no => noLevel_closed A h_left h_no }

end Tests.AdversarialInstantiation.P945
