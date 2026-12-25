module

public import Tests.AdversarialInstantiation.ContentAliasPrice
public import Tests.AdversarialInstantiation.ContentPropExcess
public meta import Tests.AdversarialInstantiation.ContentAliasPrice
public meta import Tests.AdversarialInstantiation.ContentPropExcess

@[expose] public section

/-!
# Item 935 — the two transports into the right-of-level producers, priced

`PropFull sc → PropExcess sc s_prep c` (at `&`, `!`) and `PropLast sc → AliasOnProp sc s_prep '*'`: the
premise is read before the preprocess, the conclusion behind it.  Rows by the exact text of each, on the
scan's own states and with placeholders appended; and the skeleton of what `SideContentRest` owes with
both.  A search, not a proof; nothing here is claimed paid.
-/

namespace Tests.AdversarialInstantiation.P935
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

def isPh (t : Positioned YamlToken) : Bool := t.val == .placeholder

/-- `PropFull sc`, its text: the last token and the real token before it are properties. -/
def fullB (sc : ScannerState) : Bool :=
  match sc.tokens.toList.reverse with
  | t₂ :: rest => t₂.val.isNodeProperty &&
    (match rest.dropWhile isPh with | t₁ :: _ => t₁.val.isNodeProperty | [] => false)
  | [] => false

/-- `PropLast sc`, its text. -/
def lastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isNodeProperty | none => false

/-- `AliasOnProp sc p c`, its text. -/
def aliasB (sc p : ScannerState) (c : Char) : Bool := !sc.allowDirectives && c == '*' && P931.nearB p

/-- The placeholders at the end of an array. -/
def trail (a : Array (Positioned YamlToken)) : Nat := (a.toList.reverse.takeWhile isPh).length

/-- The placeholders between the last token and the real token before it (`PropFull`'s `mid`). -/
def mid (a : Array (Positioned YamlToken)) : Nat := trail a.pop

/-- The longest run of placeholders in an array. -/
def longest (a : Array (Positioned YamlToken)) : Nat :=
  (a.foldl (fun (m, k) t => if isPh t then (max m (k + 1), k + 1) else (m, 0)) (0, 0)).1

/-- `n` placeholders put in front of a state's last token. -/
def wedge (s : ScannerState) (n : Nat) : ScannerState :=
  match s.tokens.back? with
  | some t => { s with tokens := (s.tokens.pop ++ Array.replicate n { t with val := YamlToken.placeholder }).push t }
  | none => s

/-! ## The eight classes left, each by its own reach

Per class two readings at the side's steps: the class's own text on its side of the level, then the
same behind none of `P918.Right`'s five producers (the right-of-level classes; left of the level a
class has no producer but `noRealPrev`'s `PropAbove`).  The two under-run classes are read by the
decider's tab conjunct, the others by their text. -/

/-- `P918.Right`'s producers, none holding. -/
def bareB (s q : ScannerState) (c : Char) : Bool :=
  !(P287.stayRunB q && c != '&' && c != '!' && !s.allowDirectives) && !P287.propDupB s q c &&
    !(P287.openPropB q && !s.allowDirectives) && !P287.propExcessB s q c && !P287.aliasOnPropB s q c

/-- The decider's under-run conjunct, failing (item 857). -/
def tabB (s q : ScannerState) : Bool :=
  !((((s.col != 0 || decide (s.currentIndent < 0)) && q.peek? != some '#')) || P278.noTabB q)

def classNames : List String :=
  ["stayProp", "underRun", "anchor", "tag", "propUnderRun", "directives", "noRealPrev", "noLevel"]

/-- (the class's text, the class) per class of `classNames`, at one state. -/
def classesB (s q : ScannerState) (c : Char) : List (Bool × Bool) :=
  let r := decide (q.currentIndent < (q.col : Int))
  let prop := c == '&' || c == '!' || c == '*'
  let lvl := q.indents.any fun e => e.column == (q.col : Int)
  let R := fun (b : Bool) => (r && b, r && b && bareB s q c)
  let L := fun (b d : Bool) => (!r && b, !r && d)
  [R (P917.stayPropB s), R (tabB s q), R (c == '&' && P287.anchorLastB s), R (c == '!' && P287.tagLastB s),
   R (prop && P281.propLastB s && tabB s q), L s.allowDirectives s.allowDirectives,
   L (!P287.realPrevB q) (!P287.realPrevB q && !P287.propAboveB q), L (!lvl) (!lvl)]

structure Row where
  /-- A content step of the side: depth 0 on both ends, behind no node, the scan's step passes. -/
  step : Bool
  flow : Bool
  right : Bool
  c : Char
  /-- The premises, at their characters. -/
  full : Bool
  last : Bool
  /-- The conclusions with 0 to 3 placeholders appended behind the preprocess. -/
  ex : List Bool
  al : List Bool
  /-- `PropExcess` behind the preprocess of the state with 1 to 3 placeholders wedged into the run. -/
  wd : List Bool
  /-- The premises with 1 to 3 placeholders appended before the preprocess. -/
  pre : Bool
  trail : Nat
  mid : Nat
  longest : Nat
  dir : Bool
  kept : Bool
  /-- The eight classes left (`classesB`). -/
  cls : List (Bool × Bool)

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
      let prop := c == '&' || c == '!'
      out := out ++ [{
        step := (match nxt with | .ok (some t) => t.flowLevel == 0 | _ => false) && s.flowLevel == 0 &&
          P287.contentArmB s c && !P269.nodeLastB s
        flow := s.flowLevel != 0, right := decide (q.currentIndent < (q.col : Int)), c := c
        full := prop && fullB s, last := c == '*' && lastB s
        ex := [0, 1, 2, 3].map fun n => P929.excessB s (P929.pad q n) c
        al := [0, 1, 2, 3].map fun n => aliasB s (P929.pad q n) c
        wd := [1, 2, 3].map fun n => match scanNextToken_preprocess (wedge s n) with
          | .ok (some (q', c')) => c' == c && fullB (wedge s n) && P929.excessB s q' c
          | _ => false
        pre := [1, 2, 3].any fun n => fullB (P929.pad s n) || lastB (P929.pad s n)
        trail := trail q.tokens, mid := mid s.tokens, longest := longest q.tokens
        dir := s.allowDirectives, kept := q.indents.size == s.indents.size, cls := classesB s q c }]
    | _ => pure ()
    match nxt with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- The readings, in the order of the pins. -/
def preds : List (Row → Bool) :=
  let S := fun (x : Row) => x.step && x.right
  let B := fun (x : Row) => !x.flow
  let e := fun (x : Row) n => x.ex.getD n false
  let a := fun (x : Row) n => x.al.getD n false
  let w := fun (x : Row) n => x.wd.getD n false
  [ -- 0–5: at the side's steps right of the level: reach, counterexamples, converse; full then alias
    fun x => S x && x.full, fun x => S x && x.full && !e x 0, fun x => S x && e x 0 && !x.full,
    fun x => S x && x.last, fun x => S x && x.last && !a x 0, fun x => S x && a x 0 && !x.last,
    -- 6–11: counterexamples with 1, 2, 3 placeholders appended behind the preprocess
    fun x => S x && x.full && !e x 1, fun x => S x && x.full && !e x 2, fun x => S x && x.full && !e x 3,
    fun x => S x && x.last && !a x 1, fun x => S x && x.last && !a x 2, fun x => S x && x.last && !a x 3,
    -- 12–14: counterexamples of the full transport with 1, 2, 3 placeholders wedged into the run
    fun x => S x && x.full && !w x 0, fun x => S x && x.full && !w x 1, fun x => S x && x.full && !w x 2,
    -- 15: a premise survives placeholders appended before the preprocess
    fun x => x.pre,
    -- 16–17: at a premise the directives flag is up; the preprocess popped a level
    fun x => S x && (x.full || x.last) && x.dir, fun x => S x && (x.full || x.last) && !x.kept,
    -- 18–23: placeholders the preprocess left behind the run: 0, 2, another count; full then alias
    fun x => S x && x.full && x.trail == 0, fun x => S x && x.full && x.trail == 2,
    fun x => S x && x.full && x.trail != 0 && x.trail != 2,
    fun x => S x && x.last && x.trail == 0, fun x => S x && x.last && x.trail == 2,
    fun x => S x && x.last && x.trail != 0 && x.trail != 2,
    -- 24–26: placeholders inside the run before the preprocess: 0, 2, another count
    fun x => S x && x.full && x.mid == 0, fun x => S x && x.full && x.mid == 2,
    fun x => S x && x.full && x.mid != 0 && x.mid != 2,
    -- 27: a state of the scan with more than two placeholders in a row, anywhere
    fun x => x.longest > 2,
    -- 28–31: the bare text right of the level at depth 0 (no step asked): reach, counterexamples
    fun x => B x && x.right && x.full, fun x => B x && x.right && x.full && !e x 0,
    fun x => B x && x.right && x.last, fun x => B x && x.right && x.last && !a x 0,
    -- 32–35: at or left of the level
    fun x => B x && !x.right && x.full, fun x => B x && !x.right && x.full && !e x 0,
    fun x => B x && !x.right && x.last, fun x => B x && !x.right && x.last && !a x 0,
    -- 36–39: in a flow collection
    fun x => x.flow && x.full, fun x => x.flow && x.full && !e x 0,
    fun x => x.flow && x.last, fun x => x.flow && x.last && !a x 0 ]

/-- (accepted, refused) rows per reading. -/
def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

/-! The pins, one tally per population, (accepted, refused) per reading of `preds`.

* 0–5: no counterexample and no converse failure at a step of the side.  The alias transport has no
  refused reach at a step but in the extra rows, and no reach in `P918.pop 3`.
* 6–8, 12–14: `PropExcess` (unbounded) keeps every row with 1 to 3 placeholders appended, or wedged
  into the run (`PropFull`'s `mid` of 1 to 5).
* 9–11: `AliasOnProp` (two placeholders at most) loses every row it reached with 1 to 3 appended: the
  conclusion is false at each such state, none of which is a state of the scan.
* 15: placeholders appended before the preprocess: neither premise holds, 0 reach, vacuous.
* 16–17: the directives flag is up at no premise row; the preprocess popped a level at none.
* 18–26: the preprocess leaves none or two placeholders behind the run (two behind every alias row);
  the run holds none or two inside; no other count.
* 27: no state of any scan holds more than two placeholders in a row.
* 28–31: the bare text right of the level, the refusing state included: no counterexample.
* 32–35: at or left of the level both transports are false, at accepted inputs too (the unwind's
  closes stand behind the run).
* 36–39: in a flow collection: refused inputs only, no counterexample. -/

#guard tally P918.pop2 ==
  [(88, 2656), (0, 0), (0, 0), (99, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (99, 0), (99, 0), (99, 0), (0,
  0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 768), (88, 1888), (0, 0), (0, 0), (99, 0), (0, 0), (11, 812),
  (77, 1844), (0, 0), (0, 0), (88, 2931), (0, 0), (99, 209), (0, 0), (112, 1451), (56, 738), (126, 462), (63,
  217), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally P926.pop ==
  [(3090, 9965), (0, 0), (0, 0), (720, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (720, 0), (720, 0), (720, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1170, 3045), (1920, 6920), (0, 0), (0, 0), (720, 0), (0, 0),
  (240, 2980), (2850, 6985), (0, 0), (0, 0), (3090, 11965), (0, 0), (720, 1520), (0, 0), (2400, 7675), (1200,
  4000), (900, 3440), (450, 1790), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally (P918.pop 3) ==
  [(22, 2508), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 2508), (0, 0), (0, 0), (0, 0), (0, 0), (16, 1820), (6,
  688), (0, 0), (0, 0), (22, 3446), (0, 0), (0, 2425), (0, 0), (0, 276), (0, 0), (0, 222), (0, 0), (0, 0), (0,
  0), (0, 0), (0, 0)]
#guard tally P931.extra ==
  [(9, 0), (0, 0), (0, 0), (20, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 4), (20, 4), (20, 4), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (8, 0), (0, 0), (0, 0), (20, 4), (0, 0), (8, 0), (1, 0), (0,
  0), (0, 0), (9, 0), (0, 0), (20, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (0, 0), (0, 6), (0, 0)]
#guard tally P929.dedent ==
  [(4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
  0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (3, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 0), (1, 0), (0, 0), (0,
  0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
#guard tally P928.flowPop ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
  0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
  0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 7980), (0, 0), (0, 1890), (0, 0)]

-- `a: &x⏎  *x`, refused at the alias: the premise and the conclusion hold at the refusing state, which
-- is no step of the side; one more placeholder and the conclusion is false.
#guard (rows "a: &x\n  *x").map (fun x => (x.c, x.step, x.last, x.al, x.trail)) ==
  [('a', true, false, [false, false, false, false], 2), (':', false, false, [false, false, false, false], 0),
   ('&', true, false, [false, false, false, false], 2), ('*', false, true, [true, false, false, false], 2)]

/-- Per class: (name, text (accepted, refused), class (accepted, refused)), at the side's steps. -/
def reach (rs : List String) : List (String × (Nat × Nat) × (Nat × Nat)) :=
  let z := classNames.map fun _ => ((0, 0), (0, 0))
  classNames.zip <| rs.foldl (fun acc r =>
    let ok := P869.cls r == 0
    (rows r).foldl (fun acc x => if !x.step then acc else
      (acc.zip x.cls).map fun ((t, k), (bt, bk)) =>
        let up := fun (p : Nat × Nat) (b : Bool) => if !b then p else if ok then (p.1 + 1, p.2) else (p.1, p.2 + 1)
        (up t bt, up k bk)) acc) z

-- `underRun`, `propUnderRun`, `directives`, `noLevel`: no step of any population reaches the text, on either
-- side: vacuous by search (so the under-run reading itself is exercised by no row).  `stayProp`, `anchor`,
-- `tag`, `noRealPrev`: the text is reached and a producer stands behind every step, so the class is at none.
#guard reach P918.pop2 ==
  [("stayProp", (225, 340), (0, 0)), ("underRun", (0, 0), (0, 0)), ("anchor", (22, 812), (0, 0)), ("tag", (0,
  922), (0, 0)), ("propUnderRun", (0, 0), (0, 0)), ("directives", (0, 0), (0, 0)), ("noRealPrev", (405, 1134),
  (0, 0)), ("noLevel", (0, 0), (0, 0))]
#guard reach P926.pop ==
  [("stayProp", (6400, 4015), (0, 0)), ("underRun", (0, 0), (0, 0)), ("anchor", (320, 2980), (0, 0)), ("tag",
  (560, 3380), (0, 0)), ("propUnderRun", (0, 0), (0, 0)), ("directives", (0, 0), (0, 0)), ("noRealPrev", (3150,
  3600), (0, 0)), ("noLevel", (0, 0), (0, 0))]
#guard reach (P918.pop 3) ==
  [("stayProp", (0, 1135), (0, 0)), ("underRun", (0, 0), (0, 0)), ("anchor", (0, 273), (0, 0)), ("tag", (24,
  1617), (0, 0)), ("propUnderRun", (0, 0), (0, 0)), ("directives", (0, 0), (0, 0)), ("noRealPrev", (44, 690), (0,
  0)), ("noLevel", (0, 0), (0, 0))]
#guard reach P931.extra ==
  [("stayProp", (9, 0), (0, 0)), ("underRun", (0, 0), (0, 0)), ("anchor", (0, 0), (0, 0)), ("tag", (0, 0), (0,
  0)), ("propUnderRun", (0, 0), (0, 0)), ("directives", (0, 0), (0, 0)), ("noRealPrev", (0, 0), (0, 0)),
  ("noLevel", (0, 0), (0, 0))]
#guard reach P929.dedent ==
  [("stayProp", (4, 0), (0, 0)), ("underRun", (0, 0), (0, 0)), ("anchor", (0, 0), (0, 0)), ("tag", (0, 0), (0,
  0)), ("propUnderRun", (0, 0), (0, 0)), ("directives", (0, 0), (0, 0)), ("noRealPrev", (0, 0), (0, 0)),
  ("noLevel", (0, 0), (0, 0))]

/-! ## The skeleton: what the side owes with both transports -/

/-- The transport into `PropExcess`, at a step of the side right of the level.  Not proved. -/
def TFull (input : String) : Prop :=
  ∀ sc s' p c, P918.At input sc s' p c → p.currentIndent < (p.col : Int) → (c = '&' ∨ c = '!') →
    PropFull sc → PropExcess sc p c

/-- The transport into `AliasOnProp`, at a step of the side right of the level.  Not proved. -/
def TAlias (input : String) : Prop :=
  ∀ sc s' p, P918.At input sc s' p '*' → p.currentIndent < (p.col : Int) → PropLast sc →
    AliasOnProp sc p '*'

/-- What a proof of the transports reads besides the arrays: the preprocess popped no level right of
the level, and the directives flag is down behind a property.  Not proved, and not used below. -/
def Kept (input : String) : Prop :=
  ∀ sc s' p c, P918.At input sc s' p c → p.currentIndent < (p.col : Int) → p.indents = sc.indents
def DirDown (input : String) : Prop :=
  ∀ sc s' p c, P918.At input sc s' p c → PropLast sc → sc.allowDirectives = false

/-- The eight classes left of `P918.Classes`' ten: its fields less `alias` and `full`. -/
structure Rest (input : String) : Prop where
  stayProp : ∀ sc s' p c, P918.At input sc s' p c → P918.Right sc p c → StayProp sc → False
  underRun : ∀ sc s' p c, P918.At input sc s' p c → P918.Right sc p c →
    OpenUnderRun ⟨input.toList, 0⟩ sc p c → False
  anchor : ∀ sc s' p, P918.At input sc s' p '&' → P918.Right sc p '&' → AnchorLast sc → False
  tag : ∀ sc s' p, P918.At input sc s' p '!' → P918.Right sc p '!' → TagLast sc → False
  propUnderRun : ∀ sc s' p c, P918.At input sc s' p c → P918.Right sc p c → (c = '&' ∨ c = '!' ∨ c = '*') →
    PropLast sc → PropUnderRun sc p → False
  directives : ∀ sc s' p c, P918.At input sc s' p c → (p.col : Int) ≤ p.currentIndent →
    sc.allowDirectives = true → False
  noRealPrev : ∀ sc s' p c, P918.At input sc s' p c → (p.col : Int) ≤ p.currentIndent →
    ¬ RealPrev p → ¬ PropAbove p → False
  noLevel : ∀ sc s' p c, P918.At input sc s' p c → (p.col : Int) ≤ p.currentIndent →
    (p.indents.any fun e => e.column == (p.col : Int)) = false → False

/-- With both transports the side is the eight classes: a reduction, every hypothesis unproved. -/
lemma sides_of_transports {input : String} (hf : TFull input) (ha : TAlias input) (K : Rest input) :
    SideContentRest input :=
  P918.sides_of_classes
    { stayProp := K.stayProp, underRun := K.underRun, anchor := K.anchor, tag := K.tag,
      propUnderRun := K.propUnderRun, directives := K.directives, noRealPrev := K.noRealPrev,
      noLevel := K.noLevel
      alias := fun _ _ _ A R h => R.2.2.2.2.2 (ha _ _ _ A R.1 h)
      full := fun _ _ _ _ A R hc h => R.2.2.2.2.1 (hf _ _ _ _ A R.1 hc h) }

-- The walk stops at none of the eight classes on these populations, accepted or refused: each field of `Rest`
-- is true at every step read, by search.  `TFull`, `TAlias`, `Kept`, `DirDown`: true at every row above.
#guard (P914.hist (P918.pop2 ++ P926.pop ++ P918.pop 3 ++ P931.extra ++ P929.dedent)).isEmpty

end Tests.AdversarialInstantiation.P935
